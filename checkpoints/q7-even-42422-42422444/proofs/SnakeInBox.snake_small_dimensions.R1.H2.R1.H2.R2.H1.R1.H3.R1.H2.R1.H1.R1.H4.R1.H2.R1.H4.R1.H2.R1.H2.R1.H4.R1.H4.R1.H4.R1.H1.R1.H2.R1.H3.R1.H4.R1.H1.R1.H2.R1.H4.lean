import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s28787 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 720662262378037388) (lf 819754091852234792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341815) (lf 7305577262904345001996) (lf 4228341815) (lf 4228341815)) (lf 123710025162959)) (node (node (lf 352267) (lf 85768752300043) (lf 352267) (lf 352267)) (node (lf 99517413499043) (lf 7822239236948668891180) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027366537) (lf 7674755338759085572108) (lf 14027366537) (lf 14027366537)) (lf 1071986469458690218)) (node (node (lf 14026940553) (lf 1008918473160097803) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 918834387058524214) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 7969741122048971030554) (lf 14966972615) (lf 14966972615)) (lf 210014640652382)) (node (node (lf 1253401) (lf 954846690732048408) (lf 1253401) (lf 1253401)) (node (lf 4094074917) (lf 5460866824533992112136) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571222) (lf 8191246172719034187814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391789))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 10805829787) (lf 100062403674152) (lf 10805829787) (lf 10805829787)) (node (lf 1441185969645944864) (lf 6272586616372495335436) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 12986944728738600517664)) (node (node (lf 112710479093893) (lf 9060515880) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617059360931) (lf 8634085127377715462188) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893198019) (lf 7674566191972782178324) (lf 13893198019) (lf 13893198019)) (lf 131407344681134)) (node (node (lf 14161240211) (lf 117656804786262) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 100063075139638) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8191210137324945391642) (lf 5839167571) (lf 5839167571)) (lf 3260681)) (node (node (lf 48930482233353) (lf 1053928081825529884) (lf 48930482233353) (lf 48930482233353)) (node (lf 100617327796375) (lf 7305586267904576503816) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 7969903260431649685546) (lf 14564384921) (lf 14564384921)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 88521357631641) (lf 112157702848552) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613893) (lf 7453223273088327909388) (lf 1613893) (lf 1613893)) (lf 1859683)) (node (node (lf 81605370723245044590002182) (lf 94564845453323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 918833286875807796) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 7969714098252183502870) (lf 114912724082829) (lf 114912724082829)) (lf 13651122103079349665842)) (node (node (lf 99516339658901) (lf 8264843990133075312664) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 1008922871609426004) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 7674638256163890004000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3211543)) (node (node (lf 972865490711134344) (lf 6863008536317934354460) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1531963) (lf 7305658325498614562824) (lf 1531963) (lf 1531963)) (node (lf 122060556353738) (lf 8781623053369664536624) (lf 122060556353738) (lf 122060556353738)) (lf 3375437))) (node (node (node (lf 581639) (lf 819738698689216523) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 6845923368) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 7453277316283856453644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13208400242012121219110)) (node (node (lf 1187857) (lf 963870381587218443) (lf 1187857) (lf 1187857)) (node (lf 8633913990596238000266) (lf 98962892423220) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 7305766419586253045782) (lf 5436465223) (lf 5436465223)) (lf 7986798647)) (node (node (lf 84022336846697872777953286) (lf 774702705636900888) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 1053965465221365856) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 7969786163542802956324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522845)) (node (node (lf 18143888236565) (lf 963856089681149980) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 7969885227341442498568) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101305045) (lf 3342681)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 990879889489035404) (lf 963869282075574312) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015844192430) (lf 8191020978444014092300) (lf 105015844192430) (lf 105015844192430)) (lf 1843297)) (node (node (lf 1400971) (lf 98965106622504) (lf 1400971) (lf 1400971)) (node (lf 94569074278532) (lf 819749697026965548) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712265) (lf 8191291194421656813580) (lf 1712265) (lf 1712265)) (lf 15906726093)) (node (node (lf 7674638256168252833928) (lf 112157702848523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130303739125925) (lf 8634031089679745056822) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192783) (lf 7305676349792728727578) (lf 62128917192783) (lf 62128917192783)) (lf 2105569)) (node (node (lf 18143619768329) (lf 83570400739352) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 7231754255613330292744) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 8781587019075087368230) (lf 1777753) (lf 1777753)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 10671579287) (lf 954865381221548072) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 7305604284502109274124) (lf 5033746499) (lf 5033746499)) (lf 123710025179345)) (node (node (lf 7526974222789667537028) (lf 9328967720) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100067236438150) (lf 7896026217641687826484) (lf 100067236438150) (lf 100067236438150)) (node (lf 1679437) (lf 7969786154746709934100) (lf 1679437) (lf 1679437)) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 1053965467167572064) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 7896125300132025040954) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 7674755346455666966554) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 84122774184073) (lf 7822194192156302082076) (lf 84122774184073) (lf 84122774184073)) (node (lf 855784546461073558) (lf 6272586614173472079880) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622493337) (lf 7453340386469849055280) (lf 123709622493337) (lf 123709622493337)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938201) (lf 116555078336552) (lf 123705863938201) (lf 123705863938201)) (node (lf 13758931139) (lf 7231871351402665394188) (lf 13758931139) (lf 13758931139)) (lf 15772442819)) (node (node (lf 1433745) (lf 954862082686615563) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 954862083894837300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 7305658333195195957270) (lf 114912724033677) (lf 114912724033677)) (lf 1859795)) (node (node (lf 117110136316053) (lf 837753097467265048) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 116555749556308) (lf 1450033) (lf 1450033)) (node (lf 990910679573217428) (lf 7674701306558673305632) (lf 990910679573217428) (lf 990910679573217428)) (lf 3326231)) (node (node (lf 10404098780955983101962) (lf 819740900799725596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 32439015923739) (lf 7231889363602151653384) (lf 32439015923739) (lf 32439015923739)) (node (lf 122059885199514) (lf 8191246185913173721150) (lf 122059885199514) (lf 122059885199514)) (lf 3178833))) (node (node (node (lf 1630343) (lf 954846689523597323) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 7517028392) (lf 11476983971) (lf 11476983971)) (node (lf 963883583311200390) (lf 7453340366678639755276) (lf 963883583311200390) (lf 963883583311200390)) (lf 1630363545429098570)) (node (node (lf 2214731785) (lf 1053942375476805643) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350187) (lf 98963563528244) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 8191237156723686408214) (lf 6375989323) (lf 6375989323)) (lf 2105591)) (node (node (lf 84023517546408279781031942) (lf 8264952076524132401176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 1053965465624068192) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 7969876235535350530084) (lf 122610110881943) (lf 122610110881943)) (lf 3309861)) (node (node (lf 85835946946058649289785356) (lf 1008892085954936860) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 8191327221019652587528) (lf 4094124061) (lf 4094124061)) (lf 14832803997) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 4228128799) (lf 1053941275965161512) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 6272568601973985820684) (lf 860289795624386718) (lf 860289795624386718)) (lf 53332690018385)) (node (node (lf 80999653353768227677749252) (lf 100059182333963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628003282983) (lf 954857685714108460) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175202411205714526218) (lf 5903633724897170210836) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1957999)) (node (node (lf 10134659219) (lf 116555078336523) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 8634040096878999814198) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771728) (lf 8191120065332397817882) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3252619)) (node (node (lf 48929945346057) (lf 819740897712603164) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148048020) (lf 5534689829625983565832) (lf 12148048020) (lf 12148048020)) (node (lf 12691792317210438565912) (lf 7453340383171314171946) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 14966579351) (lf 102261426962472) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8191048000041778364428) (lf 14161584323) (lf 14161584323)) (lf 123709890896033)) (node (node (lf 647185) (lf 810742494416699403) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 8633895980591412068404) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 8191327227616722354196) (lf 51132727140421) (lf 51132727140421)) (lf 202317723467824)) (node (node (lf 83418980840614172431630340) (lf 128649974808587) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7449600047) (lf 963882477960216652) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 8191291202118238208026) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 119307280507017) (lf 8633850931400998748188) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220062870) (lf 7674566185375712411656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843417) (lf 7969876242132420296752) (lf 1843417) (lf 1843417)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 9060024331) (lf 13221601413) (lf 13221601413)) (node (lf 1008894837821505688) (lf 117654455762984) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 13758931077) (lf 8781397853597086302220) (lf 13758931077) (lf 13758931077)) (lf 1603345245797105700)) (node (node (lf 1695883) (lf 98965375451188) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 963869283015376948) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132676) (lf 7231889371298733047830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 958565)) (node (node (lf 117110136283269) (lf 1008889885857480728) (lf 117110136283269) (lf 117110136283269)) (node (lf 7583703081) (lf 1008923970986836054) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 7969885240535582031904) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 10671595675) (lf 8633995046589074866204) (lf 10671595675) (lf 10671595675)) (node (lf 11584825526706189451290) (lf 7305703361494888349704) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321693) (lf 8191291221909447508030) (lf 6510321693) (lf 6510321693)) (lf 3375445))) (node (node (node (lf 9740061023700435124228) (lf 83569729011723) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15235113123) (lf 7822230229749414133804) (lf 15235113123) (lf 15235113123)) (node (lf 14564335815) (lf 8781505939988143390732) (lf 14564335815) (lf 14564335815)) (lf 131407546245347)) (node (node (lf 5436088337) (lf 918836583665713163) (lf 5436088337) (lf 5436088337)) (node (lf 33538393350181) (lf 8264979114614571089974) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 8781587010278994346006) (lf 7449862223) (lf 7449862223)) (lf 761917)) (node (node (lf 118209782161559) (lf 810731503327019032) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550856883) (lf 1071933684980760588) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631447) (lf 8781442903887011250214) (lf 122609976631447) (lf 122609976631447)) (lf 3260711)) (node (node (lf 85837127663781805736230924) (lf 819749693805658152) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094074925) (lf 5682263784414951669772) (lf 4094074925) (lf 4094074925)) (lf 6510338127) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 6375596059) (lf 954863182198259752) (lf 6375596059) (lf 6375596059)) (node (lf 4228259873) (lf 7453160222693544607756) (lf 4228259873) (lf 4228259873)) (lf 53332555800609)) (node (node (lf 112709673787525) (lf 116553870016523) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811084653856798556166) (lf 963864884968865836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 6272586620770541846548) (lf 13893214411) (lf 13893214411)) (lf 7584211023)) (node (node (lf 10403111059) (lf 117654455762955) (lf 10403111059) (lf 10403111059)) (node (lf 1062944631225090188) (lf 8634085132875273601078) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 7305766421785276301338) (lf 14027432081) (lf 14027432081)) (lf 3383707)) (node (node (lf 1677893641) (lf 963856087935942684) (lf 1677893641) (lf 1677893641)) (node (lf 4228309015) (lf 7969660047360073564168) (lf 4228309015) (lf 4228309015)) (node (lf 14564384981) (lf 8781505956480817807402) (lf 14564384981) (lf 14564384981)) (lf 3473723))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777241) (lf 963882476215304232) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235342531) (lf 7010483400919983849484) (lf 15235342531) (lf 15235342531)) (lf 9445746397716005191840)) (node (node (lf 385031) (lf 954857684640038923) (lf 385031) (lf 385031)) (node (lf 3288670245) (lf 8633913994989921583156) (lf 3288670245) (lf 3288670245)) (node (lf 12249052438445024641036) (lf 8191048005539336503318) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 974931)) (node (node (lf 99516339626131) (lf 128650377510923) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 1008918474234003532) (lf 16040468655) (lf 16040468655)) (node (lf 51132995625029) (lf 7969741125347505913888) (lf 51132995625029) (lf 51132995625029)) (lf 3195157)) (node (node (lf 720660063086346376) (lf 810733701544968220) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 434217) (lf 7969732104954111623176) (lf 434217) (lf 434217)) (node (lf 14967005387) (lf 8781541988576371720240) (lf 14967005387) (lf 14967005387)) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 83572212170776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1335331) (lf 123152013983784) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7453250294686092181516) (lf 1630279) (lf 1630279)) (lf 56631493189671)) (node (node (lf 1433759) (lf 837769590141796363) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 1008905279289163828) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 7969786155846221561878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974951)) (node (node (lf 7822230220957683957892) (lf 83570400231448) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318457409680) (lf 117655261184086) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641470535) (lf 6494001601647080685604) (lf 52232641470535) (lf 52232641470535)) (lf 3391773)) (node (node (lf 12550660251) (lf 954848890426392604) (lf 12550660251) (lf 12550660251)) (node (lf 104466155454634) (lf 7674701293364533772296) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843421) (lf 8781650087062056714310) (lf 1843421) (lf 1843421)) (lf 3490133))) (node (node (node (lf 684626317392527492) (lf 837755296490422283) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528357437477) (lf 810742497772208172) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564253833) (lf 7674737324360576057356) (lf 14564253833) (lf 14564253833)) (lf 131407411962027)) (node (node (lf 11879456909) (lf 1053944574500093963) (lf 11879456909) (lf 11879456909)) (node (lf 11068262641749675245580) (lf 7822338321638029361206) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 6051252716781923729434) (lf 16040730831) (lf 16040730831)) (lf 1941725)) (node (node (lf 7895918115861830975622) (lf 819738702581776408) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 1071941381562155034) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 7305793449980110340134) (lf 135804653068439) (lf 135804653068439)) (lf 3195179)) (node (node (lf 86322065875085) (lf 1008900880973791272) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 6272559594774731063308) (lf 4228341815) (lf 4228341815)) (lf 12913153249393488019486) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 990879889489084564) (lf 837768490630152232) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309487) (lf 7453151215494289850380) (lf 105015911309487) (lf 105015911309487)) (lf 14967038159)) (node (node (lf 614411) (lf 1053928081825431563) (lf 614411) (lf 614411)) (node (lf 99517413499013) (lf 7896026213243641315372) (lf 99517413499013) (lf 99517413499013)) (node (lf 1777861) (lf 7969903243938975268876) (lf 1777861) (lf 1777861)) (lf 1071986469458493610)) (node (node (lf 11879587985) (lf 112156897542155) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 8265096208204882935862) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 8191102050933888303130) (lf 16040714439) (lf 16040714439)) (lf 210014640652350)) (node (node (lf 18143619768341) (lf 8634031073187070640152) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074901) (lf 5682227753418909384712) (lf 4094074901) (lf 4094074901)) (node (lf 9076770979996205891734) (lf 8781541983078813581350) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440941))) (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 10805829783) (lf 1053942375476805672) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 6493947545257412608012) (lf 1597507) (lf 1597507)) (lf 12986944728738600452128)) (node (node (lf 112711552835717) (lf 9328951336) (lf 112711552835717) (lf 112711552835717)) (node (lf 819750800901554310) (lf 1053936877919060012) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772278987) (lf 7969714097152671875092) (lf 15772278987) (lf 15772278987)) (lf 131407344681134)) (node (node (lf 7748434236364146507923) (lf 117655261069323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 1053942375477198902) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 8781505947684724785178) (lf 14430150867) (lf 14430150867)) (lf 3293449)) (node (node (lf 5972959257) (lf 85769423487004) (lf 5972959257) (lf 5972959257)) (node (lf 105015642742935) (lf 7969669054559328321544) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 8781559999676346351658) (lf 14564384921) (lf 14564384921)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954589) (lf 963886874261880872) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 7969732107153134878732) (lf 55531042086981) (lf 55531042086981)) (lf 6913040483)) (node (node (lf 1187979) (lf 1053936877918584843) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 8633995059783214399540) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 8191075027137100775446) (lf 130305886871749) (lf 130305886871749)) (lf 2023651)) (node (node (lf 117108525703317) (lf 774702701744554008) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 8634085149367948017748) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 7969786161343779700768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227927)) (node (node (lf 972865490711117960) (lf 7527091322972686172188) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 33539064422427) (lf 7969741112153366380552) (lf 33539064422427) (lf 33539064422427)) (node (lf 122060556353690) (lf 7969876249829001691198) (lf 122060556353690) (lf 122060556353690)) (lf 3391821))) (node (node (node (lf 1122439) (lf 837753097467133963) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 128649974808616) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511622) (lf 7969786150348663422988) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1925227)) (node (node (lf 1140957193) (lf 1008906378532012043) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695749628042) (lf 1053941275965554740) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 7969849206241004863510) (lf 6376005711) (lf 6376005711)) (lf 2023639)) (node (node (lf 84023517438318590189256710) (lf 8633850929201975492632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 123152819322976) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 8191147092427720228900) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244321)) (node (node (lf 18143888236557) (lf 1008892085149630492) (lf 18143888236557) (lf 18143888236557)) (node (lf 499771) (lf 8191246156226359771144) (lf 499771) (lf 499771)) (lf 15101305037) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 1302559) (lf 1008905279020367912) (lf 1302559) (lf 1302559)) (node (lf 105015844192414) (lf 8781316788803793485836) (lf 105015844192414) (lf 105015844192414)) (lf 53332690051161)) (node (node (lf 1663115) (lf 98959536488459) (lf 1663115) (lf 1663115)) (node (lf 98967120789636) (lf 819749697698054188) (lf 98967120789636) (lf 98967120789636)) (node (lf 1777801) (lf 8781587004781436207116) (lf 1777801) (lf 1777801)) (lf 15906726061)) (node (node (lf 1204243) (lf 963886874261880843) (lf 1204243) (lf 1204243)) (node (lf 130303739125901) (lf 954863184077553718) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 7453250302382673575962) (lf 62128917192781) (lf 62128917192781)) (lf 3187075)) (node (node (lf 2214797335) (lf 1053925883205468184) (lf 2214797335) (lf 2214797335)) (node (lf 12148162724) (lf 7453115184498247565320) (lf 12148162724) (lf 12148162724)) (node (lf 53332287348821) (lf 8191327237512327004198) (lf 53332287348821) (lf 53332287348821)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 12819095707) (lf 963872580610506792) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 7453178237092054122508) (lf 5570617411) (lf 5570617411)) (lf 123710025179297)) (node (node (lf 7527046280383705464964) (lf 128649974317067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 819750800901554310) (lf 8264961099116549947444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 7969849205141493235732) (lf 44535388921925) (lf 44535388921925)) (lf 202317723713616)) (node (node (lf 46732801187861) (lf 1053965465221333003) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 954875278034370636) (lf 7449468971) (lf 7449468971)) (node (lf 1761491) (lf 7969903251635556663322) (lf 1761491) (lf 1761491)) (lf 3244301)) (node (node (lf 119307280507029) (lf 8264916049926136627228) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107989974220161190) (lf 7453178234893030866952) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777877) (lf 7969849220534656024624) (lf 1777877) (lf 1777877)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938193) (lf 1053958868151468072) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295802051) (lf 7453232280287582666764) (lf 14295802051) (lf 14295802051)) (lf 15772442787)) (node (node (lf 1695889) (lf 963869282075574283) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 8634031088580233429044) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301325) (lf 7969741119849947774998) (lf 121510062301325) (lf 121510062301325)) (lf 1859763)) (node (node (lf 99516339626117) (lf 918817891967893528) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288703017) (lf 1053958868151615572) (lf 3288703017) (lf 3288703017)) (node (lf 972894631594852500) (lf 7969849211738563002400) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162395)) (node (node (lf 10404224882845128286218) (lf 819740900933943324) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11584834534455804051498) (lf 7453250292487068925960) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1810525) (lf 8781541996272953114686) (lf 1810525) (lf 1810525)) (lf 3211601))) (node (node (node (lf 1122313) (lf 1008889888475185176) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 128650377510952) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 7674701295563557027852) (lf 14564253893) (lf 14564253893)) (lf 1630363545429098538)) (node (node (lf 3288473609) (lf 100064618741814) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 1053941276368257076) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 8781559988681230073878) (lf 7449731147) (lf 7449731147)) (lf 2105561)) (node (node (lf 118207768879251) (lf 810731502521712664) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550840499) (lf 128650377511012) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 7010555472807673069606) (lf 135804250415303) (lf 135804250415303)) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 85768752889884) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499765) (lf 8781623031379431981064) (lf 499765) (lf 499765)) (lf 14832738461) (lf 3375457)))) (node (node (node (node (lf 548899) (lf 3506539) (lf 548899) (lf 548899)) (node (lf 6375612447) (lf 98963563118632) (lf 6375612447) (lf 6375612447)) (node (lf 516157) (lf 7010438364923710062604) (lf 516157) (lf 516157)) (lf 53332690018337)) (node (node (lf 81000833945388945089052676) (lf 102258474024971) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56628540153895) (lf 954857685848326188) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 7010438369321756573716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856929895)) (node (node (lf 10403094675) (lf 1053958868151468043) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 963870383332311094) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448525) (lf 8781415875692177211418) (lf 14027448525) (lf 14027448525)) (lf 3318163)) (node (node (lf 5972893719) (lf 837755296490520604) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 5682263782215928414216) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977304) (lf 7674701312056231444522) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966841503) (lf 1053944574500093992) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 8781343810401557757964) (lf 15235326147) (lf 15235326147)) (lf 141302345375905)) (node (node (lf 253963) (lf 819749693805658123) (lf 253963) (lf 253963)) (node (lf 3288670247) (lf 819754095744565300) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 8781623037976501747732) (lf 44535388872717) (lf 44535388872717)) (lf 974965)) (node (node (lf 83418980840616371656237060) (lf 7517011979) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702699) (lf 1008918473428697164) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 8781650062872800903194) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 88520954912905) (lf 774704905331245084) (lf 88520954912905) (lf 88520954912905)) (node (lf 450613) (lf 7969714090555602108424) (lf 450613) (lf 450613)) (node (lf 15101272217) (lf 8191237171017337569328) (lf 15101272217) (lf 15101272217)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 9060532235) (lf 11074183301) (lf 11074183301)) (node (lf 1008894837821505680) (lf 117654589980712) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295801989) (lf 7010528436916257636364) (lf 14295801989) (lf 14295801989)) (lf 13134604253569890156580)) (node (node (lf 1302663) (lf 98962892029963) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 963869283149594676) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 7305676347593705472022) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958549)) (node (node (lf 6641530511650192507012) (lf 83569594925080) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494582086001678942224) (lf 8634085150467459645526) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 7969930276531855818784) (lf 52232775721031) (lf 52232775721031)) (lf 3293467)) (node (node (lf 102814874558611) (lf 954848889621086236) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 7969786148149640167432) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 8191327250706466537534) (lf 6241820749) (lf 6241820749)) (lf 3391829))) (node (node (node (lf 9740061028098481635332) (lf 83570400100363) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8338730055520019054755) (lf 7896017206044386557996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712327) (lf 7453367388276404027404) (lf 1712327) (lf 1712327)) (lf 131407546245323)) (node (node (lf 5436219409) (lf 963872580610506763) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 837769592960401462) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8191327228716233981974) (lf 14027448523) (lf 14027448523)) (lf 208914994659388)) (node (node (lf 118209782145171) (lf 6863008534118911098904) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 855766400424722454) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 7969849215037097885734) (lf 118211661586583) (lf 118211661586583)) (lf 3309863)) (node (node (lf 88521223397525) (lf 837764092583575592) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074909) (lf 5903624713299868942348) (lf 4094074909) (lf 4094074909)) (lf 6510338079) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 4228112407) (lf 963870381587218472) (lf 4228112407) (lf 4228112407)) (node (lf 499761) (lf 8781325796003048243212) (lf 499761) (lf 499761)) (lf 53332555735073)) (node (node (lf 95118293082253) (lf 117656804573224) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120682653817520134) (lf 963864885103083564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 7453178241490100633620) (lf 13758980291) (lf 13758980291)) (lf 7449960551)) (node (node (lf 12013723795) (lf 117656804704342) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693858444) (lf 1008906379606097974) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206673) (lf 7453340374375221149722) (lf 15101206673) (lf 15101206673)) (lf 3178761)) (node (node (lf 48929945329673) (lf 1008892084880736284) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691307031) (lf 5903633718300100444168) (lf 3691307031) (lf 3691307031)) (node (lf 119311441764505) (lf 7305793452179133595690) (lf 119311441764505) (lf 119311441764505)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 6509830173) (lf 1008918473160097832) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 7453205258689818394636) (lf 14161633475) (lf 14161633475)) (lf 9445746397716005126304)) (node (node (lf 385055) (lf 963864884028997643) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 837768494254080052) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 6493974572352735019030) (lf 114912724082885) (lf 114912724082885)) (lf 974899)) (node (node (lf 117108525670547) (lf 702645107438092312) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 963886875201421396) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076821) (lf 7010528447911373914144) (lf 51133264076821) (lf 51133264076821)) (lf 3227925)) (node (node (lf 7969714099905612644488) (lf 810733701679185948) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434201) (lf 6494001586253917896712) (lf 434201) (lf 434201)) (node (lf 14967005339) (lf 8781560002974881234992) (lf 14967005339) (lf 14967005339)) (lf 3195211))) (node (node (node (lf 73735) (lf 774702701744422923) (lf 73735) (lf 73735)) (node (lf 2617548835) (lf 123152148201512) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 7969759128750899150860) (lf 56630687883331) (lf 56630687883331)) (lf 61029808136231)) (node (node (lf 1695903) (lf 918834384642424843) (lf 1695903) (lf 1695903)) (node (lf 6862972516324592599178) (lf 1008905279423381556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 8191147084731138834454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 974935)) (node (node (lf 1237015) (lf 6641602569237720039448) (lf 1237015) (lf 1237015)) (node (lf 97318457409680) (lf 117655261200470) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 7969741127546529169444) (lf 47834326425623) (lf 47834326425623)) (lf 3440925)) (node (node (lf 12550627475) (lf 8265105201110486532124) (lf 12550627475) (lf 12550627475)) (node (lf 104466155454618) (lf 7969849198544423469064) (lf 104466155454618) (lf 104466155454618)) (node (lf 1810645) (lf 8781623070961850581072) (lf 1810645) (lf 1810645)) (lf 3424599))) (node (node (node (lf 1138699) (lf 918820090991050763) (lf 1138699) (lf 1138699)) (node (lf 55528894308389) (lf 8633886968994110799916) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630345) (lf 7969885229540465754124) (lf 1630345) (lf 1630345)) (lf 131407411765419)) (node (node (lf 14026940557) (lf 102262098051083) (lf 14026940557) (lf 14026940557)) (node (lf 11068316686594672508940) (lf 8265060179407863906358) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13893198023) (lf 6272613645666841002010) (lf 13893198023) (lf 13893198023)) (lf 17181802716)) (node (node (lf 7896026202252887867526) (lf 918817893713018904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6863008549520194945170) (lf 936845487368699952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 8191237165519779430438) (lf 135804116066455) (lf 135804116066455)) (lf 3244331)) (node (node (lf 121506572230797) (lf 94564711235624) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 6493920523659648335884) (lf 516155) (lf 516155)) (lf 15101321431) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 990879889489084556) (lf 918833285130780712) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911309471) (lf 7674512144379207122956) (lf 105015911309471) (lf 105015911309471)) (lf 14967038111)) (node (node (lf 1155211) (lf 85769423388683) (lf 1155211) (lf 1155211)) (node (lf 810742502000967812) (lf 8264961094718503436332) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613961) (lf 8191264172823892541452) (lf 1613961) (lf 1613961)) (lf 1062978719843958954)) (node (node (lf 14027071633) (lf 112157031759883) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577771) (lf 954863183272247350) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 6494019610548032061466) (lf 16040845519) (lf 16040845519)) (lf 210014640521278)) (node (node (lf 1677910037) (lf 8634040080386325397528) (lf 1677910037) (lf 1677910037)) (node (lf 3557072917) (lf 5903588682303826657288) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061472918) (lf 8781559997477323096102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457325))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 12819112095) (lf 100063074762792) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 7010456379322219577356) (lf 4765294659) (lf 4765294659)) (lf 12986944727638820388896)) (node (node (lf 112711552966797) (lf 9060532264) (lf 112711552966797) (lf 112711552966797)) (node (lf 95668720124038) (lf 94565517017132) (lf 95668720124038) (lf 95668720124038)) (node (lf 15772246211) (lf 7010528441314304147476) (lf 15772246211) (lf 15772246211)) (lf 16040706222)) (node (node (lf 1220629) (lf 123152013983755) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 100063075156022) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 7453367395972985421850) (lf 1745107) (lf 1745107)) (lf 3326217)) (node (node (lf 5972893705) (lf 6641602571436743295004) (lf 5972893705) (lf 5972893705)) (node (lf 135802505322663) (lf 8191029983444245594120) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 8781587021274110623786) (lf 15101272277) (lf 15101272277)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954585) (lf 1008922871206674472) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940561512599404548) (lf 6272640659568023879692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7181475939)) (node (node (lf 1187975) (lf 94565516541963) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 918833287546896436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 7010510428015306260502) (lf 112713566560397) (lf 112713566560397)) (lf 2023635)) (node (node (lf 99516071190661) (lf 810731499300388888) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 1008922872280514644) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 8191147090228696973344) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3277079)) (node (node (lf 1269787) (lf 7822239228152575868956) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 8191102041038283653128) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060556288154) (lf 8781532989073698357310) (lf 122060556288154) (lf 122060556288154)) (lf 3457357))) (node (node (node (lf 1237127) (lf 918817891967762443) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 7517012008) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 8191147079233580695564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076604459)) (node (node (lf 2214731789) (lf 100062269456395) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 98963563511860) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8191210135125922136086) (lf 7449747535) (lf 7449747535)) (lf 2023607)) (node (node (lf 84023517546404981246148614) (lf 6715425574329711493144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 1053965465221382240) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 8781442902787499622436) (lf 119311441748167) (lf 119311441748167)) (lf 3277089)) (node (node (lf 15944730714125) (lf 1008892085283848220) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 7969930263337716285448) (lf 4094124085) (lf 4094124085)) (lf 15101304989) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 2214846491) (lf 98962757812264) (lf 2214846491) (lf 2214846491)) (node (lf 105015844126878) (lf 5682272791614206427148) (lf 105015844126878) (lf 105015844126878)) (lf 53332690051153)) (node (node (lf 1155085) (lf 98965375057960) (lf 1155085) (lf 1155085)) (node (lf 98967590576260) (lf 7896161321232462676012) (lf 98967590576260) (lf 98967590576260)) (node (lf 972891882010476680) (lf 8781623033578455236620) (lf 972891882010476680) (lf 972891882010476680)) (lf 15906480301)) (node (node (lf 1543675923) (lf 1008922871206674443) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 963870382527004726) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 7674611231267590848538) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3195139)) (node (node (lf 48930482233367) (lf 774704900767809564) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148162708) (lf 7969624018563054534664) (lf 12148162708) (lf 12148162708)) (node (lf 53332287348761) (lf 8781623047872106397734) (lf 53332287348761) (lf 53332287348761)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 14966579355) (lf 1008908577555300392) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 7674539165976971395084) (lf 13356277955) (lf 13356277955)) (lf 141302345490641)) (node (node (lf 139275) (lf 9060614184) (lf 139275) (lf 139275)) (node (lf 26940786663461) (lf 819754094939258932) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 7674755343157132083220) (lf 44535388921869) (lf 44535388921869)) (lf 202317723713584)) (node (node (lf 83417800140907063963435012) (lf 123152819290123) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 954875278705459276) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 8781559990880253329434) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 88520954929289) (lf 774704904525938716) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220161174) (lf 7969687068957837836296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 8191210149419573297200) (lf 14564368537) (lf 14564368537)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 123705863905425) (lf 116555749425192) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 7969741114352389636108) (lf 117111747289283) (lf 117111747289283)) (lf 128658095751330)) (node (node (lf 1302667) (lf 1008905279020367883) (lf 1302667) (lf 1302667)) (node (lf 129204361732267) (lf 954862084565925940) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 8191102048734865047574) (lf 130306155323533) (lf 130306155323533)) (lf 1728691)) (node (node (lf 117108525670533) (lf 954846689523728408) (lf 117108525670533) (lf 117108525670533)) (node (lf 62125695672361) (lf 116555749572692) (lf 62125695672361) (lf 62125695672361)) (node (lf 990909030104334484) (lf 8191210140623480274976) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195163)) (node (node (lf 10404224882845061103626) (lf 819740901605031964) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11584834534455804051482) (lf 8191120055436793167880) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510321749) (lf 8781560010671462629438) (lf 6510321749) (lf 6510321749)) (lf 3244369))) (node (node (node (lf 79790579942186610048679940) (lf 83569594793995) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15235080355) (lf 6715425585324827770924) (lf 15235080355) (lf 15235080355)) (node (lf 1630405) (lf 7969849200743446724620) (lf 1630405) (lf 1630405)) (lf 1630363545428901930)) (node (node (lf 5435957257) (lf 100063074762763) (lf 5435957257) (lf 5435957257)) (node (lf 33538124898341) (lf 7822257256844736544822) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 7969930271034297679894) (lf 6375989319) (lf 6375989319)) (lf 17181884632)) (node (node (lf 100615985504407) (lf 810731502655930392) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170915) (lf 666609718516678668) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 7969786164642314584102) (lf 119311441649815) (lf 119311441649815)) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 1053928082228723740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499757) (lf 8781650052977196253192) (lf 499757) (lf 499757)) (lf 1826911) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 837769590141796392) (lf 2080595991) (lf 2080595991)) (node (lf 516145) (lf 7231799293808627335180) (lf 516145) (lf 516145)) (lf 53332689952801)) (node (node (lf 81000834017446539126980612) (lf 112159246352424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 56628540203047) (lf 8634031084182186917932) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094859710474) (lf 7969669061156398088212) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7584211051)) (node (node (lf 12013707411) (lf 116555749425163) (lf 12013707411) (lf 12013707411)) (node (lf 1062946280693907620) (lf 1008906378800791606) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206735) (lf 7674638252865355120666) (lf 15101206735) (lf 15101206735)) (lf 3449251)) (node (node (lf 2214797333) (lf 918820090991149084) (lf 2214797333) (lf 2214797333)) (node (lf 3691405351) (lf 5903624711100845686792) (lf 3691405351) (lf 3691405351)) (node (lf 1549291054346960920) (lf 7969849217236121141290) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 102262098051112) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 6051252709085342334988) (lf 13624729795) (lf 13624729795)) (lf 9445746397716005191888)) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 26940786663433) (lf 837768493448773684) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094493458500) (lf 6272586621870053474326) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 958563)) (node (node (lf 99516071190675) (lf 128649974824971) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 1008918473562914892) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 6493992592248802672672) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 119307817394325) (lf 7527082315773431414812) (lf 119307817394325) (lf 119307817394325)) (node (lf 450601) (lf 6125057697579801018376) (lf 450601) (lf 450601)) (node (lf 15101272217) (lf 7969885249331675054128) (lf 15101272217) (lf 15101272217)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 83571943735320) (lf 13221666949) (lf 13221666949)) (node (lf 1008894837821472912) (lf 1053959967663112232) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289221) (lf 7231889365801174908940) (lf 117111747289221) (lf 117111747289221)) (lf 1603345245796859940)) (node (node (lf 1433735) (lf 1053941275965161483) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 8634040095779488186420) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707800064226900869260) (lf 7010555464011580047382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958517)) (node (node (lf 7822122132367603810436) (lf 83569729142808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318457409680) (lf 1008923971792142422) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 8781587015776552484896) (lf 52232775720983) (lf 52232775720983)) (lf 3326235)) (node (node (lf 10537361555) (lf 954848889755303964) (lf 10537361555) (lf 10537361555)) (node (lf 105015911211163) (lf 8191147077034557440008) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 8781623061066245931070) (lf 6241820701) (lf 6241820701)) (lf 3424597))) (node (node (node (lf 9740061028098951421958) (lf 85764591550475) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 14027382921) (lf 8191237151226128269324) (lf 14027382921) (lf 14027382921)) (lf 130307900137643)) (node (node (lf 9731940489) (lf 102261292744715) (lf 9731940489) (lf 9731940489)) (node (lf 90671650296583557193433100) (lf 837769593094619190) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448519) (lf 8781623039076013375510) (lf 14027448519) (lf 14027448519)) (lf 2105581)) (node (node (lf 118209782210711) (lf 819738701776470040) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 909811794976522266) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 8191210143922015158310) (lf 135804653068487) (lf 135804653068487)) (lf 3326247)) (node (node (lf 88521223397517) (lf 954857684640038952) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094009373) (lf 6051198665889813790732) (lf 4094009373) (lf 4094009373)) (lf 6376054863) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 6375596055) (lf 1008906378532012072) (lf 6375596055) (lf 6375596055)) (node (lf 499745) (lf 6051225687487578062860) (lf 499745) (lf 499745)) (lf 53332287299617)) (node (node (lf 112710479126669) (lf 123154362794024) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811120685952419553286) (lf 1008900881242652716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 6051252713483388846100) (lf 129206375243971) (lf 129206375243971)) (lf 16040935630)) (node (node (lf 14161207443) (lf 117654589980683) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 100062404050998) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 7674701303260138422298) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211529)) (node (node (lf 5972893717) (lf 85768618180636) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 7010438362724686807048) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272279) (lf 7453367404769078444074) (lf 15101272279) (lf 15101272279)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 6509830169) (lf 112156897542184) (lf 6509830169) (lf 6509830169)) (node (lf 15235375299) (lf 7969714092754625363980) (lf 15235375299) (lf 15235375299)) (lf 9445746397715736690848)) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 2751766537) (lf 8265060178308352278580) (lf 2751766537) (lf 2751766537)) (node (lf 121510062301387) (lf 7010483406417541988374) (lf 121510062301387) (lf 121510062301387)) (lf 811091)) (node (node (lf 117110136283283) (lf 6641530511643681980440) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 8634040113371674230868) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 7453250305681208459296) (lf 48933972254741) (lf 48933972254741)) (lf 3326229)) (node (node (lf 972865490711134356) (lf 8633886960198017777692) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 335897) (lf 7010510420318724866056) (lf 335897) (lf 335897)) (node (lf 14966939803) (lf 7969930285327948841008) (lf 14966939803) (lf 14966939803)) (lf 3244363))) (node (node (node (lf 188423) (lf 810731504870522904) (lf 188423) (lf 188423)) (node (lf 2885984291) (lf 1053965465221333032) (lf 2885984291) (lf 2885984291)) (node (lf 12027664488512300269574) (lf 8191120057635816423436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 65427854647335)) (node (node (lf 1695919) (lf 954863182198259723) (lf 1695919) (lf 1695919)) (node (lf 8633859947400709554314) (lf 8634085131775761973300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 8781442895090918227990) (lf 1695823) (lf 1695823)) (lf 974903)) (node (node (lf 30238650343447) (lf 6715389545532692463640) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879694480) (lf 1053959968065929302) (lf 11879694480) (lf 11879694480)) (node (lf 65427317907527) (lf 7969759141945038684196) (lf 65427317907527) (lf 65427317907527)) (lf 3473693)) (node (node (lf 6862900449933387776138) (lf 963856089010061340) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155389082) (lf 8781505937789120135176) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810637) (lf 8781650096957661364312) (lf 1810637) (lf 1810637)) (lf 3490135))) (node (node (node (lf 106507) (lf 963856087935844363) (lf 106507) (lf 106507)) (node (lf 55528894341157) (lf 810742498443296812) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335813) (lf 8191246158425383026700) (lf 14564335813) (lf 14564335813)) (lf 129207851638955)) (node (node (lf 10805715081) (lf 954875276826345483) (lf 10805715081) (lf 10805715081)) (node (lf 11068316684945203691532) (lf 918834386253217846) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966972619) (lf 7674566195271317061658) (lf 14966972619) (lf 14966972619)) (lf 7986864191)) (node (node (lf 7896026205551489900678) (lf 8633995044390051610648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 972874284387729456) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 8781532975879558823974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309867)) (node (node (lf 88521223348365) (lf 94564845453352) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 7010429357724455305228) (lf 516151) (lf 516151)) (lf 15101321423) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 990878240020267148) (lf 954862082686615592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 860289795624386718) (lf 7969660049559096819724) (lf 860289795624386718) (lf 860289795624386718)) (lf 1008928926440472734)) (node (node (lf 1269899) (lf 94560953106443) (lf 1269899) (lf 1269899)) (node (lf 98967590576290) (lf 819749696892747820) (lf 98967590576290) (lf 98967590576290)) (node (lf 1777873) (lf 8781559983183671934988) (lf 1777873) (lf 1777873)) (lf 1071985919098699946)) (node (node (lf 14027202705) (lf 1053954470104891403) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 954863183406465078) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 7231889373497756303386) (lf 1712209) (lf 1712209)) (lf 210014103650366)) (node (node (lf 48929945346069) (lf 1008889886260592664) (lf 48929945346069) (lf 48929945346069)) (node (lf 93091568025196665124454420) (lf 6272523563778688778248) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 7969930279830390702118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506477))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 14966595743) (lf 918836583665713192) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 7231817308207136849932) (lf 5033730115) (lf 5033730115)) (lf 123710025212113)) (node (node (lf 6346382602072256233604) (lf 6845431819) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100066766635142) (lf 7527091336166825705524) (lf 100066766635142) (lf 100066766635142)) (node (lf 8634004080183119200394) (lf 7453250299084138692628) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407344681134)) (node (node (lf 29139004497941) (lf 123152148201483) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 1053942375879884854) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 8191246166121964421146) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 88520954929301) (lf 6715389547731715719196) (lf 88520954929301) (lf 88520954929301)) (node (lf 135801968320663) (lf 5903651732698609958920) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 8781623050071129653290) (lf 15101272277) (lf 15101272277)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 88521223381137) (lf 116554944118824) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953940565910645915652) (lf 7010510422517748121612) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7181492323)) (node (node (lf 1302673) (lf 918833285130780683) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 954862083760619572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 7231871356900223533078) (lf 130305886871693) (lf 130305886871693)) (lf 2023603)) (node (node (lf 117108257235077) (lf 819738698689347608) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 1053958868151599188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990910679573217476) (lf 7453340377673756033056) (lf 990910679573217476) (lf 990910679573217476)) (lf 3293463)) (node (node (lf 85231410240267290920763402) (lf 8264961085922410414108) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8781397851398063046664) (lf 34638576050203) (lf 34638576050203)) (node (lf 120960373571738) (lf 7969885257028256448574) (lf 120960373571738) (lf 120960373571738)) (lf 3490125))) (node (node (node (lf 1368199) (lf 954846692946640920) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 128649974825000) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 7305766414088694906892) (lf 14430036163) (lf 14430036163)) (lf 58830516477995)) (node (node (lf 5435957261) (lf 100064618659894) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 1053941275965571124) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8781505945485701529622) (lf 5302214727) (lf 5302214727)) (lf 16577650871)) (node (node (lf 84023517546408279848181766) (lf 7822230218754297856024) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 123152819339360) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 7969849213937586257956) (lf 122610110881991) (lf 122610110881991)) (lf 3195173)) (node (node (lf 18143888187405) (lf 8634085118581622439964) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 8191291192222633558024) (lf 4094124077) (lf 4094124077)) (lf 14832804045) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 2214846487) (lf 98962892029992) (lf 2214846487) (lf 2214846487)) (node (lf 105015575691422) (lf 6124994649384040972300) (lf 105015575691422) (lf 105015575691422)) (lf 53332690051105)) (node (node (lf 42334217805837) (lf 100064618266664) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8781650055176219508748) (lf 1663051) (lf 1663051)) (lf 130307833036972)) (node (node (lf 1812127763) (lf 116554944118795) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577765) (lf 963870382661222454) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716465226540220432) (lf 7969759136447480545306) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3227907)) (node (node (lf 1677910025) (lf 810733698323644444) (lf 1677910025) (lf 1677910025)) (node (lf 99517749035156) (lf 8781280757807751200776) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287332377) (lf 7969786166841337839658) (lf 53332287332377) (lf 53332287332377)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 12819095703) (lf 102261292744744) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 7969687071156861091852) (lf 13624713411) (lf 13624713411)) (lf 123710025113761)) (node (node (lf 253969) (lf 9329049640) (lf 253969) (lf 253969)) (node (lf 2751782949) (lf 819754095073476660) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 7969930269934786052116) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792661942320)) (node (node (lf 83418980732527781374738436) (lf 6845923339) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 963882477289128012) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 7969930273233320935450) (lf 14430134419) (lf 14430134419)) (lf 3211535)) (node (node (lf 119307817394327) (lf 774704904660156444) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107986125593821334) (lf 7010483398720960593928) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368537) (lf 8781505959779352690736) (lf 14564368537) (lf 14564368537)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 725166411895472272) (lf 1008923970718318632) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14295867589) (lf 8191102043237306908684) (lf 14295867589) (lf 14295867589)) (lf 1603345245797105732)) (node (node (lf 1433739) (lf 98962757812235) (lf 1433739) (lf 1433739)) (node (lf 102815948431523) (lf 8265105214304626065460) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 8781397859094644441110) (lf 130305886822541) (lf 130305886822541)) (lf 135255098540210)) (node (node (lf 117110136348821) (lf 963853888912687128) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703085) (lf 1053958868554301524) (lf 7583703085) (lf 7583703085)) (node (lf 990910679573102740) (lf 8781505950983259668512) (lf 990910679573102740) (lf 990910679573102740)) (lf 3244315)) (node (node (lf 102815008792731) (lf 918820092602056732) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455803985946) (lf 7010555456314998652936) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510321741) (lf 7969930293024530235454) (lf 6510321741) (lf 6510321741)) (lf 3342673))) (node (node (node (lf 9739988966106397196292) (lf 83572212662296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013887651) (lf 6862999537914772619308) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 8191210129628363997196) (lf 13356277897) (lf 13356277897)) (lf 1630361895557480490)) (node (node (lf 3288604689) (lf 100064887177270) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 7896044233139708969014) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8191291199919214952470) (lf 7449731143) (lf 7449731143)) (lf 958557)) (node (node (lf 118208171548823) (lf 8633886957998994522136) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 693631316280950796) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 8191147093527231856678) (lf 122609976631495) (lf 122609976631495)) (lf 3227943)) (node (node (lf 85837127663780156267462668) (lf 810742494416699432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 5534689831825006821388) (lf 499741) (lf 499741)) (lf 6510338135) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 4228112411) (lf 918834384642424872) (lf 4228112411) (lf 4228112411)) (node (lf 516129) (lf 7305586270103599759372) (lf 516129) (lf 516129)) (lf 53332555800657)) (node (node (lf 95117487743109) (lf 116557292929064) (lf 95117487743109) (lf 95117487743109)) (node (lf 88858040197222780681601030) (lf 954857686519414828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328513094792527882) (lf 6051225691885624573972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7584211047)) (node (node (lf 14161191059) (lf 1008923970718318603) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907596) (lf 1008906378935009334) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206733) (lf 8191147086930162090010) (lf 15101206733) (lf 15101206733)) (lf 3482023)) (node (node (lf 48930482233365) (lf 954848888546983964) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228309031) (lf 7010429355525432049672) (lf 4228309031) (lf 4228309031)) (node (lf 14564384981) (lf 8191210146121038413866) (lf 14564384981) (lf 14564384981)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 2214830105) (lf 954875276826345512) (lf 2214830105) (lf 2214830105)) (node (lf 14161600707) (lf 6493974566855176880140) (lf 14161600707) (lf 14161600707)) (lf 8302034753247350751392)) (node (node (lf 647179) (lf 918828887084204043) (lf 647179) (lf 647179)) (node (lf 2751782921) (lf 837768493582991412) (lf 2751782921) (lf 2751782921)) (node (lf 12249052440094493458444) (lf 7010456384819777716246) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 974947)) (node (node (lf 117108257235091) (lf 7517028363) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 8634085144969901506636) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369477) (lf 7010510433512864399392) (lf 48933972369477) (lf 48933972369477)) (lf 3326223)) (node (node (lf 119307817394313) (lf 8264952078723155656732) (lf 119307817394313) (lf 119307817394313)) (node (lf 450585) (lf 6493992579054663139336) (lf 450585) (lf 450585)) (node (lf 1777817) (lf 8191246178216592326704) (lf 1777817) (lf 1777817)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 83565568262155) (lf 13221798021) (lf 13221798021)) (node (lf 1008894837687255184) (lf 117655261069352) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 954875284410613892) (lf 7305676342096147333132) (lf 954875284410613892) (lf 954875284410613892)) (lf 61029808365607)) (node (node (lf 1695879) (lf 98963563118603) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 963869283820683316) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132620) (lf 7305703369191469744150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023543)) (node (node (lf 7822230218758660702340) (lf 1053925882802274328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879694508) (lf 117654590095446) (lf 11879694508) (lf 11879694508)) (node (lf 48934106488855) (lf 8781623044573571514400) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 12550643867) (lf 8634031075386093895708) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 8781442887394336833544) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 8191327255104513048646) (lf 6241755165) (lf 6241755165)) (lf 3473749))) (node (node (node (lf 10268844169) (lf 819740897712504843) (lf 10268844169) (lf 10268844169)) (node (lf 29140078370853) (lf 810742497637990444) (lf 29140078370853) (lf 29140078370853)) (node (lf 1777863) (lf 7453376395475658784780) (lf 1777863) (lf 1777863)) (lf 131407411962059)) (node (node (lf 10805715085) (lf 102261426962443) (lf 10805715085) (lf 10805715085)) (node (lf 11068316686594672508964) (lf 837769593765707830) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966989007) (lf 8781650060673777647638) (lf 14966989007) (lf 14966989007)) (lf 2105565)) (node (node (lf 6715326495144419672198) (lf 819738701910687768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824099) (lf 936833392740794394) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 8781505954281794551846) (lf 122609976533143) (lf 122609976533143)) (lf 3162411)) (node (node (lf 121506840682651) (lf 963864884028997672) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 6124985642184786214924) (lf 1564735) (lf 1564735)) (lf 6376054815) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 6375858207) (lf 100062269456424) (lf 6375858207) (lf 6375858207)) (node (lf 401441) (lf 6125012663782550487052) (lf 401441) (lf 401441)) (lf 12986944728738600517712)) (node (node (lf 95118293049477) (lf 123151745089547) (lf 95118293049477) (lf 95118293049477)) (node (lf 88859811120685952352403462) (lf 1008900881376870444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 7010483405318030360596) (lf 15772262603) (lf 15772262603)) (lf 16040935598)) (node (node (lf 12013756563) (lf 1053959967663112203) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 1053942375477182518) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7969849208440028119066) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 2214797321) (lf 85768752398364) (lf 2214797321) (lf 2214797321)) (node (lf 105015642841255) (lf 7231799291609604079624) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777879) (lf 8191237167718802685994) (lf 1777879) (lf 1777879)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 87046200935750735069642768) (lf 112157031759912) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 8781370831999322030092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9445746396616225063072)) (node (node (lf 647215) (lf 94564711235595) (lf 647215) (lf 647215)) (node (lf 3288670217) (lf 918833286741590068) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323595) (lf 7674566193072293806102) (lf 130306155323595) (lf 130306155323595)) (lf 811059)) (node (node (lf 86321931657349) (lf 7822122132363240767512) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452267) (lf 1008922871475208276) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 7010555469509138186272) (lf 51132995510293) (lf 51132995510293)) (lf 3162391)) (node (node (lf 972861642219094152) (lf 810733702350274588) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1405152774043533336) (lf 7231871349203642138632) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 14161633435) (lf 8781587024572645507120) (lf 14161633435) (lf 14161633435)) (lf 3342667))) (node (node (node (lf 319495) (lf 819738704125280280) (lf 319495) (lf 319495)) (node (lf 2886000675) (lf 123152819290152) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 8781415867995595816972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13208400242012121219142)) (node (node (lf 7600842271574581133446) (lf 963870384875814966) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913991695816810634) (lf 1008905280094470196) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 7231979443291280621590) (lf 5436465227) (lf 5436465227)) (lf 7986798679)) (node (node (lf 47832447000599) (lf 774702705502683160) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879678096) (lf 123152148234336) (lf 11879678096) (lf 11879678096)) (node (lf 52232641372183) (lf 7674638258362913259556) (lf 52232641372183) (lf 52232641372183)) (lf 3490077)) (node (node (lf 1286173) (lf 8634040082585348653084) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 7969876220142187741192) (lf 102816283967642) (lf 102816283967642)) (lf 1810589) (lf 3277145))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 221195) (lf 221195)) (node (lf 88253503491431971867082756) (lf 6863008545114027376684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712325) (lf 8781541968785162420236) (lf 1712325) (lf 1712325)) (lf 1071986469458690250)) (node (node (lf 11879456905) (lf 963882476215304203) (lf 11879456905) (lf 11879456905)) (node (lf 11068316686594672459788) (lf 918834386387435574) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040714443) (lf 7010510430214329516058) (lf 16040714443) (lf 16040714443)) (lf 7449862207)) (node (node (lf 7896026205551422750854) (lf 8265096191712208519192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187621) (lf 972881980969123902) (lf 3557187621) (lf 3557187621)) (node (lf 8191327264458147414166) (lf 7969885243834116915238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375405)) (node (node (lf 121506840682637) (lf 94565516541992) (lf 121506840682637) (lf 121506840682637)) (node (lf 516127) (lf 7231790286609372577804) (lf 516127) (lf 516127)) (lf 15101321375) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p28787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8604482e082ef01940bb417d80ca05f20bfc06502fd02a604280a8814f0214053417b80ca05ea0bcc06502f1077604381dc9bc3019c6f04f29834208fa737c22300ca069c7374f278c9200ca3c2c8210f093c96266862c9e4703dc1274f2180ca088c0d681769e3f1a3418a4f1d8d1a134278dc62b04a111a603484689d9f0ad47674f198c0e3c5e29585c69d9f03ac7674f15842a3c4e1cd87728f7f1e7c3df4e138092384a03cc04700f11d2e418874a9e2304340c181609e1f021c1168f009e1b019c1a182a89e17088c06f4f0984c20a22776c33506b91de63bc82c89bef02246fb47b19dda0952399c05f0f61030639980c09e0f16cc31f4f0587f62bd2781c10709ea037a780c1071dff13dc06f4079835201e277ec33906b93bee354850e93e70fec4f94ef98f5a1c6a77bc4291db13a1e74380c09cbb0c9c72e4ef58bae2092779c1071d193bc63d787bb90661eea746c0890666037a3d8c397053d1cb615b805b01821cb4418871b00e20014768473181823a340b1406f81821cb43988831105a1c6c3d8806f000e1172535ca690d3629aa777c067066a037a774c21700fe3ba2776c6090a213bae1ce87729dd3043c773c39d1d593b9628c80de9dc7032c1ae4ee18726104276fc03701293a7626f805b1d39399e73380c09dbb016c003806e8e6f1cdc0604edb80b606240b14ed98cca125a76bc71f0f993b5639680c080eb016c03a4ed381821cb4418871b00e13b4672f82989d9f063c3b948279072209c3604a1587f62852577c3fd15dd3b3602d82b1007601b2765ce5b00e93b260c480e9056a0c843b94ec780b601ba74cc05b007a01ba736c6150a211dce02d8e990fce1dcc14b800f000a39b274cc05b0e461d1c74c4e879d0e0a72762c2e506a91df63f3877c9cf3022473c4ec380ca08c42b481789d83098c18b47b78f3e1eda397c72f018104b639c812c9d7f031c1aa472b8e3e1caa162c3c705890a8e03382a29d7b02041624ebb908e1e5e41c87969ce308ac7384e9f8a2a18fa186c08501f20c3474f4e97818e034c74b42a3866a0a8a39ac73501811f763ee87f310991f4e41c87d29d731b6c2f787049d6f08ac2084eb586ce10041e64e5981ee396239cc73910661c72759c0fd035a01e273ac4f901bd1c4e07a87128ef3030473a87788eef20c43bb4eb184be196c14f476f905a1dba757c7630e3f20b438f4ead80ba030474681688f2b21143ca4df981b61042394c8330e51209636086f31bf22092755c7190e093aa66f487f69d3f013c0534e8b90661de2743ce8b0edd1dae02f8e9e8e27021402280a68e171dac3b9870b0e261c6c3da8e869d4f1cc40604e879d0e01c2752c0c108be1cc4751c82d0f613a863b987e70f693a7e12f82989d3b10a422f4e9b8852157c232498993121a6c4c54743831e3a12388c05d01d60afc0c780c10e5a1cc438587110e361d0c74cc06d0006058274bc04700f13a560458e9389e6037a744ce8901813a4641687429d1f1a544ac4e8d8e863a2e41687309d131ccc70781608f1b1c4c3c64e87800e117a72cc08503fa396239fc8310e7d3a160368e5b8182396c38d4751902e1d42741c22b08193a0619e840c9cd339a43b54e7f842a058273ec8310ed539ee03180788e9b20cc3a6440b818e102a73cc26305c51eb641887ac9cef03043a68e7590661cba739c3370819399e73387349ce30d042064e6f822205da3a2c745102e1dc2736c16100da39ae39f8e6990621c6a146c0890519399e14b8e658e261dca731c341075d3986423880d9072203272fc77301821c4c39a428d867a0b7a143c287003a0a3272ec25f052d396e418872c9cb301340534e57818e03242084e5580ce0d04151c2610545394e033834104c20a92728c84b103f1ab438bc717103d102e064840c8813102c06c84089c9f113c2f385469c9b16643764e4b84d609b43674e498ba208e43104e4782e20eba722c09d09b51e3e41c878e9c870504720c369071938be37986231c5e20da421c6e50dd920d61dc8a768e33210c38c87d5906a1bca38ac7d50e2a20ee41d86f29c7f0d443564e3d9c0a00ca71dc04f051138d629185991c6938e636e87049c6f05047184e35829e1522719c0dd0c0d38c61b5838c9c5f20e43f64e2d8a46166c715c5e902861522714c36b02920e32414c8290d811d6e3ad8e27905e1f52712c3db07ba0ddc16e4791905e1e42326c02d005e1932711c5eb013a092c1024e21867a0b6a70fc33b05b9387638086ab1c37210c42288189c33099413183de9c2f0f6c1ef808904c60cf416e4e158aee15bc0914e1380c603fc03c4e118f66383e40b87449c1b0dac1c54e0b81a2035c0194e098da21954703c6f30ff620bc41d4e0584ca099c3674e038a0a037a700c5e309ad0e260178431086605641c486ce8fc720c43f14dff8222055212bc0c501a6094a128c257018e09426fec35d0c6703641294631826a0a04019458586721a922bfc5850d8a15fa316c6330c621bea313c62d0c4e1bea6fdc5eb0df537e642288349bef0cfc16f4df584d20b6a3fcc8390ff137ce17b8df18de61e14410883c9bdf1a342f186fa9bdb045c09082029bd7145428d80de9bd3211442149b387da26ca6f3c5270a5200ca6f2c34f0d610fe61b383f91bc70f8c1e54de184d20cec15544b58b9e12d26efc34f05ed) (q (ReplayFast.packedGroup 6 0x14727d8cfb107c60fac47b8fe711a51f0e40687c3010602047f18fb31fc1406632790178ff6203a80ac07d010209f417e87830f221fec1c386bf0ca5404e38787170d61404607d80aaa01f1a347da88c1101240367ff870ea0171b8c37650098bb614942a450078bde3ae420b8620a00b0dac1ef50038a4a1532800c6f11f8d3ffe1f883e711a638c447b4ffd9f4a22027fdc5dd014a3fe60eb82069fef1f543f4866c9feb0da47f44ff38dce0eb27eacfd51fc53fc638788090cdd3fbe29185489fdb1fa43bf4feb8b4a151a7f4c6e702e20eb27f3c36b1fcb0b4c1ef4fe38d2a19b27f0c905093e24d27efc07f01023f761fd83ce9fb70fdc1ed4fd98bba127c2e04fd78bbe3f4a7eac7e90f813f4e0eb85c29fa31d843794fcf9c4e150a7e6c14d0a993e962e88fa49f971fa43ea4fc98a4a17027e3c07d01023f027e2c24b0486037a7e1c8c11f830d3c17d412b825607ba7dfc5a50c693ef6169868087a30fbc44043658faa0d943ca83d09f770b4c1ec4fb986ca0f427dbc26305b93ed634489351f5e24ba7d9c08300fa3e9a7d8c3ed11813ebe04180811f453eb61f6870e9f57020c03e80810de2173c2e885cd120a2204488868d0d12230449a892f0c8a19bc40a878905fa09d413e88d31f53053c1c84fa78a1612da7d2c07f00fa0fbc11d81ec9f4719143374eb7867a0f5475b4fa18f8a1d727cfc05f0f6a3a8c7328ea700160a627cec08501ee037a7cdc5dd0b8d3e6633088030d81348602880a8997332e410a8f98997332e465b821d1a4132e610d8217043e32e27ccc219042e339277cc45f1df201c27cbc227020a3bfa419c05d0abe20cc70881689f2b17941044f93807a117c7c8cef91d8d3e3e643865b18ed3e3608c8f209f17180c29585c09f1308a408c81dc9f0f1a3426c4f858732058231ec5b30c6f18f437b86369f07047c1b581dc9f03086c1ce81609eff176c2a44f7d8a5617642fd85c09ef705dc0bf856903853de6089822103e607727bbc28705120db41c6412183ba04842e04e6780fe017c19682171ccd3a867508e5c9e4f192c7934437887210dc3674f758f6e11727b9c38b02ad1de60408329078e1de27b8c2b71cb93b360ab85e9040939a612d8ecd1cd20a5a7b7c36907153db6083835c85930c9c1644f6b8a0211a27b4c065045e037a7b3c7250f9e14427b2c23102ed3d8e34486849ec3006c73d4f5f891606f27aec3971cb93c2e0328f0a9eb70f1c10b81c69eb30dc41ef4f57866e08cc7804e038466380a7aac5970a46393a7a9c61d0a193d46212845c9e9f04440bf4f4d8026117a7a5c5051e75380e1a28e029d433a842314f499dae14327a3c4f70c0d3d161cd8e7e86230c4437d4f438f2a1f5279fc7b90e6e1c6c3db8f3e9e8338141444f3f80e2001c22e4f3d8abe05a279dc3450d493ce629e812e9e4b10b423442c984be39f43bb82971e4a0b2279bc55108d13cd6732872300e93b46768877a9e671a2c18a4f31845e3cbe08881769e5b0e6c72e87451cfd3c961c98f238782101a264c0fb099202aa788c0f701523c941294f03886610c43674ef7809e0c4426780aa9dd301b47358e7e9dbf0d142074edb8a62171a76cc0fd0366011c73d4ed58f8e20da768c76f1cb93b260c48e7e9d6307f47914e9b830201d21d8c1790dce0eaa1d4c3a90d8e0ec2743cea108bd39b638f80709bfb017c7684ddf80be3a1a1c4c05507111c2e030870a8c63051431842c581020b124d9c0ed0a1921162718e6c9083020c76c483f81063bda41ec32d1dd120e60308eb0906713a474d4831820637f2417c20f1e2120b60348f029057083c76d4829841e3b22410c07d1dbd01c602d807080db016c036407380b601ca329c6d10ca5071e03f81c6852f017c14b409580fa0252163c081058d072603f81c8839b01fc0e6446180c2118222fc06108bd024603e80908927020c249445d80c21172232c06108c9118e0308462839701fc0e5429b80be0a6a14fc05f053d0a6602f8298853b017c14e416980ba05a20b1c05d02c5059602e816482cf01740b3416180ba0582248c083092112560418494812701f404944b58a1612d21c3c6d5070d151636985448a871b4c2a142c981020b2224bc083092d15063698540902f0fbc4d9481187da377a32ac6d10ca9193e368864e8ca31b44328407980ca01e2405c82f1051201e41788068fb720bc3ed47fb905e1fea3f9c83910551f0e41c87c28f0320e43c0475990721d6200ac82d00291cee416873a8f7320c476a47a790621ee23d2c7a70f491e763d3879c8f131e9c3c447618f4e1d823f8c7f30fe11f663f987d88f8f1fcc3e3475f8fe61d7a404c8211021200e41088088f8b20843e247fd90421ff23f4c84510151f9e42288028f3f1e7c3f447e18f3e1f823e7c79f0f9d1eae3cf87aa8ed31f9c3b447e5902e1f923efc8170fbd1d9640b87648e1b20cc38647a990661ea23b3c8330ecd1bce42086f2906f20fc379482b906e1bca387c83d0de51b0641586c0802b1c3c00a470d8e1a005272ec05f1cb939fe087805d1cfd3cae07a80451cf53ace0318eb29c6b17a471a4e4d8dc6393270fc0891c3d38860448e208157021405544a78116129a155c06705550a9e03382a6854b019c15242a980ce0aa2171c08905c50b6e04482da85bb022416e42df81120b7a6fac0891be9) (ReplayFast.packedGroup 6 0x431610d810d030a3e12861c52d218310f436750bf818a030c2178055006542f60d38178a1770c9c14f50b980ce0a9401480dea16f148c85ac6e70d9d42ce2d58e4ea1631914327463b8bca18ea857c225202942b673087009223173448850ab8df20814101804d0155136624f84d8a1531b9c2be50198d2a191480c86689dab19143fb87e90cd112d62e78ed50969429e34986470cd1429634680a5062d1d6e0f8875b0a89428e2d49008a1431fec40e509f8b5e1bb2667cce7072e333a412c6430da2209284ec08b010e177c2e24d7599ca0e6c6ba509ba036188284cc59f2015425e2d886eca12b167480550938a2e18fa848cde90e05423e35e8391024a1512846c5eb09ad422e2d68548a1131a443815087824a081a842cc9d03c62fd2841c6450ca1420604580870bb641fa766c085004e00640438ecd040141fe29285c6a0fb00dc036507b8e1e1c5c355507990121e6283bc81f0e1d41d62d1900aa0e71c3c3fe864ea0e31c64381506f99560794636412d81c604b4036506d9a3e352c0f18c6ca0d7022c0438f16a0d3202c42450678e2e1c3a7e7cfcf10751c5638a8540a0cb009c066817702fe022c06880870dc6168c37686f70e12418e78c85c4a0c30cec82fc269054941767358160a0b70cd4827505980a202aa82bc1710a46151c236858284e309bc13886cea0ab0ddc829c6cf04e20f7a828c081063e1cd2827c26105493bc6273842908ca3bc424b504d8c56181a825c65b08c5412625385dd10e1411e04184e90f714116196821f1d4d410e158825b04fd41060a28390a07f08ac1ea81dca07b1b64381503b8206089406f5039820640de11380dea06b0ccc180826305b540ce07e9031809239ea21cc52d0aea10e4367502f88ce00ca812c065204940b62958fd28ca71914329502ba02a037c04383dea05312b42558bfe9f233e4422e5027980e06445f7502580d215fa811c10501ee3012810c65b182d407e0298156a03b1cac048501b8fe220da79cc0411e714056044833d01bd403e3448680825f14f40978ec68e7304340878bf0825f1ce4097473180ba1cc2806c2eb04be3af2800c05700653ffe06580c90d453ff618f825d05ce0b1a7efc229023205fa710c3d51c413f0e335835f87ee0b041ec435786be03241ab4fb58bd602941044fb1866e104249ac41d12693eb66f487009c3b1a5c70e4edb8732332a5bcc6430ca12dbe290858b0a8524de33087e70fed24462908910926b1bc42c5892f8bde3ae4493c621123b1fc442649118b163ae42a18e27109124162da85e50c7123de1fe8e3891a716c431c48a782820e32440c5e10a8d21c629585c290a7044c0ee47c38d2a1c0a1e8c8a707a21f0c38488d3124d1f0e45387c70ebe214c3e1888100fe020c03e81ed046a21c446989270bb218fc2838517096e2412469c75f11a521c642988a70ebe01f43e1888100fe07bc4388fa5124d21c63e188810b4e16d4488812910e1234e3e18ffc914f214c1e88fad106d214e3e188810baa175c2e88911120a249c2d38faa87a30f443e1c07f010601f42ef88a7126e214c37d8709124e24bc36889350b122dbc47b81d711a624442e68b79040a30ac11a87c30fda18842cf85ef1239234e4538143029e21c41dd88d296df01fc04083e307f60f3c3ce884f0de63ae42e6891d0b32244249ac92f0da2177c42986fb0e12249c03f80811f6224d447b83e307f61bcc3ce83ce926b177c42986fb0e12249c7d88937125e1b4403e808103ae3b6c46983eb0e1e24d43c28fc2926b177c42986fb0e12249c4538b7900fe01f40eb8b6f12693ec62e785cd120a24447d5c5251c9d24d60eb85df10a61bec3848927126e229c03f808300fa02045bc8c2105a61c3c49a88091fc53b6e2ef88530df61c2449388a700fe01f40a78141122221c42e6858f16f230ba696c33d081d214e49789370bbe01fc041808110a61a2c3468935120a3f8c34a881510261e743e38edb0de23eac2e9892712223f7c2d3852511ee151c0eb844b1a5a170c2fe84a69db7020c03e8fb30972249c2208443122216c4460c5250a8d214e45385df10a601ec4608fb107e20f9c46988f70272052c0eb836b1c1a0f7c1318e170cea3b6c0194fb191821b4445381250bbe3ec47da89051ffe1e243798fab0ba6249c48885a70a4a053c2a388d3088240527ffc8c11f8e24da7d8c6d1126e2054404878920021c3a5bbc5992011229e4538b77124e173448885ab20112dde45385df0e123f9c37d89110ba624143468fb5126e230440a87892001229e49b85df00fe02047d886fb16ee081c10481d7046a23dc1f183fb079e1e5c3d0842106a2229a7d8cfb11ffe249c7d9892f120a1b448074fff9f62020c03e8fe712221b4c80789050972110c4974fe78b6240227d8c08301021f043e287e91fc624d4497868b0da240344604b778bbe01fc04180810e12249c7d888c1014a24147d987c10f2a1fa47f1893516ee075c47b8fdd87c63f727d8c07d01023ffc1a782fb0f121bcc7d6c6d1125d2de62ef807f010602040fc8b77126a24dc7f18695102620243e38fb3120a02944608d2d09321a745bc8fac9a5b342c696833f0d3d2dde03f808301022ddc24f86890b8e171468586c90cfe0cfc28286a496ef24dc304807f010601f4482850b096e1f1c7d8883716ee2dd42798fe181f6))) (q (q (ReplayFast.packedGroup 6 0x245429285ab0a8d22e645c82f89197142c30f48b9919a0fac1c086d5010601f445c868b11aa1c3c3e28fb30972232c22084430b62447448948b9919a0fac1c086d5010601f48938fc7121a1c3c3e28fb30972232c2208443224222e2893c3eb224b1b546f84ff78daa1c3a7e5c27d05f9243645f88d58d1624c2465c3810df2020c03e808112561a2c45e892507e209f417e87870f8e12e42208443121a14944658546919b0fac46648cf83ae43ba466c08301023f8c36a8fca919716c449284430b5624321c0c3810daa01f404089030d1a22fc49983f1118737c47e043818daa232c461868b0d1a0e0448348cb8daa01f4040827d07e237c417e48c38daa22dc34488c307033ebc322880f10121fec1c048c986e20eaa440c27b0ca10e0638783810ca112de2d386ec85f3235c17c9125096e1a2c34688cf11aa231c7d786450ba6173c40788c9119a1fec2d285250c9e110444044b785f2233c36884b7118e1a3434488b111aa3ebc322880f0fd21fec32882f10fa912de46588cf11ae0be4041807d096e1f043f491269197233c46b808300fa3fdc463850b119a232c3e284b90882110c89088c89fef0be446b86a90da2020c040868d0d1222c446a8faf0c8a3fdc40782f10ff61942465c84b05f2235c35485070df21bd446591298b6218d2465c5ed0bf6232c36d8700a24f3ebc46a868b224b0d3c45851238b2e151a890c5a52239447e36887d485f30be446b47839036448217cc88b223e235434582f91162233c3c182790ff62de41e8511fa23e0f42890c6950d59447e88f880d10361a4c356511f8106429c1e842f980fa020417c511d8a4a220217cc68b1162233c13c82f8a23709e45bc5119866a0aa288bc02d00360a2a037c06f000200347c8489d84c20a9a14dc89d05354456075870aa213109401e82b70736442438d87ad1cfa117c05f829ca22739ac76351118d9a0eba887c36b07b544360be8f4f0385442e27f833f0cf61a82385c89d0e1544260c78072a20f096c1578296a177097c85d506f80a605625f3d06f1a3d2e665f38ba3030a2e62882c5e10a91440e5f38193172306745c8510181fe0d7287fc3df0602385a80ec037203943f632a90fba1421ab287cc61d0a2143de12d832d052d43d6023811103520552879c30121e3098c14450ef8a4a170a876c22d10a53f1621384ab092118061248fc50c0205e270fc2691c3d43ae19683971bbd4076071901d00d943a60cf80e900d9439e3448649093a19fa872d0e521ce269413d89aca1cf09dc13c89b8a1cb26344ce827d131d0e9e081835c8743022c03283a70742392c367843d0065438e00f842f21860da486550e1845e103a34fc26105551a7634e80dd0d3d24de3218b790d2e24da86fc335054932565cc818f1929433632d90cca1b7179c2a650d783ea02a26b7c25b1add406e80d8624a1ab083c0778730a0a33af43be9050a1a70e4c75b50d1843a415e2af8162a04b177426b470d8102097c3864f93873a20a277cc2c307f139a634b865e9bbb1a5c1fe903c9bb3097c6fe476b864e1daa6ebc2b11cd1362e37390569b0300442324d6f855a434a679c1d721a132463d98ea31c1e3a9c004816297d31b243618582974f1eec3b64b958c86193a5c9c32d1dd52e1601b8e8490bf127c33f485d8d1a029426d41e390ba2e545c081e31725217642e8b8503ca2e9a42ec1e703c22e0a2adc27d0ca9005e2ad801710ba217c44ac5b7076a215242ec55b1ade16dc42e40178ab6034c0628023002e060412a889517d235bc2d5815697d30edc1de888e97ab1f4c3f688a18b9a188244ec013000a3be244bc2350371217e2db885e912b01940318c908ab7156c86b90248ab7435c2ad48678a4215022adcbd510ce01a4033806500c62fa46798d8b1bae0adc283806900c6227444d855b091a110445688a1114a142c32188950c9e113c3ff88970fb217342a04bd590ce141c034806500c62f5444e90d70afe226c2c58897091a113c456850b112935be37290d497ab0354062806700c6435c5ea8bc5057e35ba5eac0d5018a018c15b82b306ba2f526b7c35d1add2f462128f9292371b8c48d4ba586a223aa490c0d701a601a40328cef0c0d246e03480650a46160a433c86701aa034c034806700ca018c86b857f12362fa45d28bc517c60e6c2ab90db11bd246e032886700d2435c2bf80d701aa0314033835d0d4a246c4908bd1114a0adc15f8d6e97a301a40338dd91b022f4434b88ac9bb3019c032865b19ef362c2ab8ccc924301a40328ddd1bb2155c67b491b9236248486ec6d91c39435e06b80d300d2019430386e319df14ac2c14b9b83262e6a648cbe7192206540c58b90992301945f38063173606145ca4be7833e06640c78c9090d70a7c3a2816890cf219c06980d70b3e181c0328063090e33bc0c78be690cf16dc86e885f10d6162406b80d501a6019c032840f07fa35d471c8607109a16643f890d710cd437606a80d300ce019486dc3a90dca0ebc1b8840ca1b30c041aa50d78b9a187a86ac06700ca0da41d7485d90ba0ef41dd888890bb21741dc885497af0adc5eb4bd180d2018c15982b717a13b7639087b31dba1172869c3211bf93c4e0c78f128e171c2c14c50d186e20f6a867c25b219b0cbc14c50cb82ae054c2f48546a1931434736ce6d0f99431e07b81f5014d) (ReplayFast.packedGroup 6 0x35225eac6151b792d3e6a58dcf0c2a374a59ec37706f200ca599c087010a081a588c25504092a56101820701ee09524f6c33305b9277e21784a693a31bac6ab49cf8bde1b6c70e49878bd2261a4d8c5232245262e06c82331c49261e2d789ce92fb0eec4c349638d2a19a4467c6b70e050e1e36a883b0e1e1e443c2838705fa02348434239919e17ac4b1823912fa075c8168fb9236212642e186cd07b6476c1fb833d003a00948c490af2056080c2028125162126163668fdb1d7125f654a8b4704fa177c54a8b4f03ae40b47dc85c3167a0b0436683db07ee3ae442387811021258e5b088cf154209f42f58b6903ae40b42e18b5316ca1b3436d869716f20f6c3fb83f72121233e2ef88b91f7123262c58bd48feb0dc437288c8896b0d3c3564239919e26c42ed85250b86071436a848f0fea08e4220844f130a274425a89ec84731fd446789b10bb614942e181c50daa123c2a68547024a47a411c47f5919e26c42ed85250b8607145994239a3d61fd441b875f0f8e1fc44c581eb047225f48e9896292fb16bc4be498ba3d616244e8850b0b32187c2f789de8feb16244f691ed0b3216bc3b08b5d13161fd4724c5ef1c9147b64f685af03d608e44c54b338daa123c8598b32a3d717442e789d09f5b1f5436c86970bde3eb284dc4171d552cde02680a6939f050c2a749638b5e258a4c2c5d10daa20dc3af913b139e174436a88370ebe08ec89d909b024a049c2f7900916ee16bc4c249b187e60fc44d84b33966e279c5998aa0a277174489d51e98a4a42ca8f3c3fd1d71479613e827b13f1478e35f8386919323241ec51e1881e38928efc04d01f2029a8eec3ed14f1476e1ef83db067a0b728d0c0dd2341476613d89fca3af1b2c1ec4b338bae2cca8e9c3f523a547561678318966720dc047875f0f8e2cca8e9c08f166712e40f78441024a153255ec37108060f624e7c589157926de4db85cf0ba2273a55ec125201126de59985d713c526d64da8abd0bae26da4dac5cf0ba226d2893c69b224e398481e51d186e21b9436751cfa24e398489549a587de0fb44d24e458bd639128e6c3f104fa3822895c69b0db21c023ebd12b0fae15028e5c6e30d9d47263fd8b78a38f1c3c41d87fd0f2247161c386bf0ca1470e2f78700a3831b941d551bf8ba61c3a4e3c5cd138d45462f79150a37b036412747158da61c528c4c09d040a462410351bb8dce05c42c051b989b602340f8514b877227ea1afc35f0e05232670f88c88133026489c512b8ffa42c27dcc5df1f71430621d90c0a24f191c34d8668a17b19148394fd38886193a45cd127225622e470f808b1fa6075c816820501ba036c2508e0b0b86081c712826f0d8a42f48a55127805a00bc89351b7809e02a28dac349062d46ce07d80a8a36314cc0ed85c2a35f13cc2534b5f96be162c5ab4bd58bde2f545b751ad8bde426a8d5c43509f6129a8d4c645234f381c32851a5890e151a8d1c6eb0df5468606d840ea27f0fac89f4fcd8bce11547e6519f867a3a0a8cec02f003e055a8cdc01f0515466637486cea32f1c2437d5191a32218828cac52d0065464e11a82048a8718842a19191846a463e0928fb4a31b1b741fe8702a317090406f5189848e055a8c3c6350a0e1aaa2cec59d0dc615f28c2c2af0cc1460e2a291818fb21ffa4ddc3ef137545fe1fe8ab0a2fb13fc351517b8a2e18d28bccfd103e145de3219072a2eb20348b9c81b0d5545c636c86970e0145be5bc86ad055a19825a5cb4b169d45b6371859f0af92d2e34b8b4aa2d70ee41d98a24a2d30cb478951678d2a1a6c5b351658d2a1a6c5a651638d2a1a6c574516180660de48afc52f0d9d120e2418634a2bb04441d7515b9bd223da8acc3b914c90d9636a8364a2af44340e051558772292a8a9c0d904a9454675c891d1141453e28b9128a29b17bc36d8eaa96232444588514b875e103a4dfc3ef137d45267f18695228f2024425870296230ecc58851458d2e40f280bd0170ca1450e1dc8a46a2831b4489b513f87de26f289ec26906760b8a89dc23b03d544e628c8cb188a2136a657c4011d6a328e75d870287cb328c657861519610d961f28364a26f19147f851358442094a3adc5d50eb5432607690c89ef708c47bd4779842e1de278ac2b71e2939a636c8e689dbb03b476e4f13856e3c4a822c05f20893ca60748f289b17166c6c54833843a20ca767c3211d9d1c3602f870ca26708640e644d98bba1362482c2491209410e01d9042a09713bc825503b866e40ea826c227209944c608383589f0b086c7c242c586520b12422c0f1108921062758840907f139c41f4839865620e27f5c5e11fd53f1e2ef8fc6919f176c46750f380ae43ca7e2c4df1f8921762f5885ca17b088c85e512f86860aaa896c2331dbd2dbe2e68b6ea05b177c816482f80ba20ba410c0e310413ebe1f28faea24b0dac1ec491b8b32246a84ac709212937d619d8df4921b19d4263830b1173243489580aa87030e0445c893305f21a2c462827d00fa020446283f1224a0bf27e9c4a7006210ec7e982e0a257007400f912785ba037425351218c8e19ba88ec65b0e153f1e0eb85c49f73075c2e186cd07bd3ebe03f80811f71243606480cb05ba00c425348d58a0a0cfc06f48cd883230ea1c0c2f9117224e41c086f9010601f44998faf10261f1c25c84410886)) (q (ReplayFast.packedGroup 6 0x1dfc58c8de9080a1c1481585ed248108e600b8238917303043f285f8870f0d441bcd0fb21050d6e0168e1c85bb211c3fc90828483090400bd02d0bda005c29581d70dc60e1c1bc837106d6180c2ef86051e3241ac8f080c906b622e40bb82dd123635921add02d0c0614ac0eb86e3070e177c83585a306b646ac2538583003e481405581a704090d6e2ef81d70936493459e42dd84aa48da120cacf06b60df42ef81d700420b7411c86c90d9a14cc90791f707b60f7c8ed8e17249a0fdc1608e1f2312090416a84991f8e17b48b38b6a8483075c16e86cd07be0b041ed83f723ee177c1ad837d241e00841f58241131608142e2808d091e3e8c40a87891f96449c54f4acf8a4a0b721adc1d700420b7436683db07be0fdc160835b1c6e2b3c56f86db0d2a1f5a1adc1d706b60b726b2c6e32356129c2c1801f0b32486a493c9270e092dae2ad8e610e0d2d1e1f68a769677142c80d42e98c8a1ab417482f1202e156a48dc6e30bd6148c4d8891b029a49241c3498587d647ba490c6950ab5230e0a1908a9173080c54a80d9044a38923ebd1470ab51c561dd83b30772251a2adc6450cd50e1e82991da86b71b348ed801d1c2e14cc29285df1c1a440a010c5df03ae008411c86e3205a14ac2cf86030b8e46ac2538583005e007c861842f240a0dac86581a9034e123480882048473177c0eb82dd0d8a1b34292853123ee476c1ef83db047200740128e1f067a16dc902845706b6480491a8d2d0c0e14041d781a909190d6e2ef81d71172171216ec5df03ae3f5c2e3920123f508e62ef81d71c2e383490840218bbe075c16e85b7249a0084371906b205a14ac4908f9b09362cf48298fda80430d6c0eb924f0d9a0f6c1fb80210daa0b74921823915222a641f585cd229908e61ad81d7249e1b341ed83f705ba008492183f1047217345a48b4716760d3c34a8eb90bde3f0c42786af0f4a186c210423980420fc416e85b7249e1f5c1ad81d70d9a0f6c1fb83df067a0b048ed80250bbe49349218e370a6646248fb851f0daa156c11c90151dca12647e384d709a217b40468441070e230c5b543878fe61c54423912b16bd08e61f881d7249e1b341ef82c123ee1b5471b85df1316171424782391fe21afc323838704ee29823ebc6c50dea1bb22add14d16750d6e0eb924f0d9a0f6c1ef833d05ba16dc36285df249a490c71b853323120d6c1fb82c123b6009470b91f700421f5c80a8ee509321bb47e386f50bda14148ff84d7088202342ad89850b9a2a5c4fa915522ca09ec1a88d64930b1b541f590bd15461b64755455b87e209f42ad82fd10031e2440047d783ae493c36683df058247dc16e80210daa490c71b85df1316171424782391f46203c3fd908304fa09ec1f589f50b9a44da010c1d70bbe0b7492692431c6e1f5c5718a77158e0fb436985cd0fe61f5442387e9130a14ac7cd8ae5091e126c4b183f7004126160eb8ad1130a493a3ebc1d70bbe0b7492692430b6e38dc89c83710dca47dc8ed83df07b61bb4012802d20aa0b0419e84050dea462428f852b1dca037c24c84d709a20234220925121fa2bac56687d715ad494653d8a7114e61f5e2e687d6a1fb49442e68acb069e281c8b190fca4a31b4446147d78b161f5a89cc1d70bbe0b7492685b722721b8c835902d0a5618144908f9b1a5a126c59e524d827e0284103513985ba38dc2ef86d12486075c92786cd23ee0f7c1ed8d2d05820fdc120898b040608142e28125011a123c89c85cd249a0fb4461914115d549364888a7291870fb446151399596449c56442dd83ae0b741b886e523b60f7c70b82711c1a483a16ec5df03ae493437a921d1d9a483c8598f9b1fae493c908849b24021b8c2cf86cb06f22a5416e9237009a44e412a524d8bbe1bec9269099249e483e292920ea49f075c7cd8fd709324804303524d8bbe075c1b5910f23ee34b44c582250b8a131c102524b84f22512924c44d1679491e85086b0a48b0a4c3305243889e261a920c4990b89484690891daa47f053c10450fd84f243f2772c5131dc948f62a29181216141fe2f481d720fd47b60eb91eca47710dc23452398da246a291bc203040a01340ab5235a0223e5c10252338196181a90ec1d724391e8e38b87a2a4630edc50e522f820a0954916c0db0a3948ae1a783ed20ed48a640e86aca44f14b4233843ea44b0d3c357881b07da1fca911c34d0d59488629686cea43f123c22084d0a43b0dac70b8e0ca437055c90252198bde45c2411c7f11045483e0eb85df241d485e902921580a2081a909c695231934b61ef8d2d07b5484600e802d2205483e366853323b60074881520d8ba62ce27e1c81b103220346f487010e0e1adc7e1520b8fe6211c38052098a561b3a903c4fd094d27b613189eca40b080c10380f70155480e1bb83d885bb1b3c4908b3c80430f6c1ee802106ee0b72881c15723d92e668818b98a40303344c551ff89ee47f624c84d0a3f713f43034021810e008489151f9967a0f6216ac02504e60b5406f42dd85ba3f6a8fbc0870052476a8fac6470d2619aa8f9c3ed14f547c61f689ee85bb035416e51ef87da29f28f6ca9507b647ae1128202a3a70ccc8d8c0f906b1448e1ed83dd01122cf2843c08701120f72766c0c3019a09547664fdb967a00cc70ec1d323b5374670e8dd10c3a353270ec6130c22) (ReplayFast.packedGroup 6 0x161295ec42f240d1a6624f8f9a8be31a642f88700a57704440bd52b9845e05f295bc17103814ad626f850ea56744dc01981350719483e1b4920f23e54ac60a78e40a55f1b242e185c7087a481a834d0690e094ab60a79008a5571a545509082a5531a5c87d8b78a54f24dc1cb8ea8a54b379c2a352a387ee0a3c1d548039006212a950c4a50b813aa68a28ea916f149f632287fd101249f43285175a2ea19a294fc05718853f862608fe0a22b0c8488a42d785ae0b2c00b4e938442021c0828e92a53b08840ee529b83fe1bea94cc68d06ad3bee0798efa9da7016c76952979c960a9a7b8c39b1ee14a562768f50a5271384948c5571ea13bfe080806304663bfa947c0890676037a946c4e708521172097c039025d3cf610e8f3c9c5f142c71750ef8bb643ba945c0eb00e14a263908ec6a50f173c3f951ed8bbe47b2942c4ef04b63e42465c5cf11954a0e2d69008a50301a4033806519ce331432d8ce0999b0e641cb8ccca4ff019c03286cb0d860eba93ec55b04ea0b0418a527b8fa6219a8b7c643108e212442587f9100e1c5c8b752799f7a0b4c8eb4fbd8d163ef293bce41051544ee1f7913aa29f178c8a749378db224da76ec4e11db93b3e1cd8ecea483177c9205053814a414a6b2c5e31ac918ee2ef863a918717a446149a587d6269226cc68909b1241638489049f67173c7d94ff18bbe3fc2460c5db1181438e3728b6a9d1310ec871460180ca1802648c05d1d11135602e8c9089a7135437c84d29f23196c74390cc9057062476e8e0f105600440018f90a4eb012471e491d8c3e247438252738da21fca938c36f071949be0828e74a4db09d432a526b87da0d3c2105039867240e2934c23b0ba21882933c0d901b61a8a588c087010a2c42932c0870116171a5f4c17317d1498e0b983aea4c3405c8aa51bb82e246ec3668ff2a4bf03d40554dad9b5a36ac20f8d4aa4bb0fec75552598bbe49624b9c3fb12e5496e119840ca4b341442e38f8b045a037a92bce81044a08ac1025255822e081a8a9c0c922a5494e01981d3224505ae0b58122a4a30dc439352218dce4882927c1f3249b443c924c2251a59483e130872686c30d841c642f785860bda6c7c3e314dd35760a190a29623030c0668b109887022c90742f384660f6a177c1d30272081a175c2eb1b1e318c1778d6085d70bac17382f318b50bae62182eb1ab929fe1fe83fb14fd0f361fd83cca16b405c85a4f179e2e3d1c2e25241827207541034ff183aa3fc285ac52b21690d5606e8354a46f0ccc19c8680a46b0ccc16d521d845205e25eacbd51a853afe06c8ebe86ab032c1aa521b84c60b8264acc95033206145d15211845204640bb520f885e00ca900c665058d47fe366838ca3ef0ebc1d5822f02f147ce0b887271fe647be1a082a4a3c347ec2e346a7868a1a9a1d8ce4306d20ec28edc49b09a146a61e389489e2b063c78a43b187620ea28c9c5df0a6607548c992070b8d464e2ef90510b86129c0ea8e0aa31707442e151898fd219aa50ac3fd142906e67bd81b8a2e736ac6b382e71b29457e1d7811d0d9d4556373915ea29b04e4019513786da0dbc019501786e644da264c06701aa405a028c0510991451e11881c0a27314ac828513786ea00ca895c1f91e31449e1a182a4a20707d40fc81c2879f0fec1f187051d760f3a87ec5e91bce00cc09d8548a197029484650c382e20ea284bc1410721378e36683aa99470fec1f18ca3079d2bbe1fd8aee9b5b105420b8d429a9b0fec6f14d459a8a105420f8d4c9a8b36b420b8d4480df018403750938e2a28041db8944a12317948cb508b8196036c12a506b844e181a82ac2472315414e2f58f86a0a3177c2e0502b84aa080280dc3fb22892dee5bd9012a02f0194069840d07513fc629985c29fb70f8c8094fc3876a2aca7d1cfd71f8e3dce29884a68f071fe43c144bf897e1bea7b2c5831eca15f2723c2c11c8d18ee0eb85c686b70d6c00b87091c46005c384835b108618ea347c709108518ee00b87090bca465c34781d70c7539861f591f286b70d6c2d280169c8f123c3374e3b8192031c207463b802e17946969201048618ea712c2490c7d388e36386ec9c2f19143344acf866e103a31dc63b04090d6e567835a8c77179437d84cd0c752b3e00b86c716a52a863fc917286b70d6c55048018db61f74380463d90020bfa1adc35b002e17940eb8e1707b6476c1ef801d067a2b3c2ff82431f8e080c10284c10c7a3dca70ec7bb0f95359638485b121252dae38485b50dd92d863728b538e12425a5a8c3fd0e324512567d1f7002e075c8ed8e23004a037c24c85fd1f8d2a8600b85e50d1e465a4c5c2631c7524a60eb83da923711342a6480b8db6057c47b87dd8fba158a3fac1250882153a3d2c5971fdd0d8e1b186dd10151c9e3738e4685db1e9c39342e98da20ba43f987d52352206c3f486ad05ce156a174c2e910361fe4406908305da156a11cc31f20a1005e00b823884830ee452c4021a122206200bc02104822a742f58b63069e0fb45b081d7002e2d4448d83710fea0f7c1fb86950db60b043818847109e1e043d282fb084202348c9491b8482008458a921d07662b62120c2390042090400b8b530bbe075c550921d15ba09f41f8892916d20d3c92786db0d9a1494299920f07be0f6c92682c1067a0fdc8c482f70766)))) (q (q (q (ReplayFast.packedGroup 6 0x2ff45f78bf1010e3f7c1c983a317ee196c1598e5d18162fe470183d50815417e82380610106137c07887b90f92122c07884df180e4ad47a95047863a0c7c1908bf920be2fda079c2ad04b60c84270806101e6141427f8c091806020c8238bf325cf084c30a87b90f92138428692b5890a40a2823c08309c2018499b87b51d4639947538297043a08641c98bef1f1a2fc2791c06117f603cc15d803b00e21c6c3d68e7d1e462fdc190825b25a60a5c60583930a0a13fc6048c03208e4a3410e82190aa22fbc7ef8bf09e472fec07982bb007601c4391878d0e361eb426e8eff1816141427f8c091806020c94685510abe154c5f78c07035e4bec90e83a317e22ff410b92b49dff2fec15d80f3064a1aa4830835305ce2fe277dc17f17dd3af65f9841f17f53956276932d18112a5620a8bfc8f6314445fb848b090a301c5ff832103260acc1cd8489180a4a4c3d987b51c1e39940b2800f052d1dc63db8f508a230d242598c0b01fa018c22c834320c20a94154904f09162fe400e802906e62fd41898c071cf63acc1738bef0572155c4fb857f1c063fa2259d3350d221ec45f78a9517f614440c0877117ee0c9427780fd090a2ffc7a887af0f663a8c7458e0f0f9a12cc1c983991bc22ff45fc8225068239541558bf504b236061738f231d7912ce031816502ce1ce4105821b043a021c5fe8c0906823bfc06f8c0509fa12cc77d4771864a13bc750865b07360a743b887751c1e1edc6c08164952b4cd4277848517fe3d443d987b51c1e39949738181152a2fdc197865b07360a7c0078164a5cf121407e8e131cf62fd400e90df08b22fdc15792e68a2303f473d80fd090a2ffc99a84ef00c6007c0248bf5264a2fdc2458c0709123d4460287af1d461aa40798e8b0f9a143c28884a9195a1844604822709fa481c94793398cc63ff45fc5325855a4c9432d87b51cca433a3d8c789181603f40d68485044611643d88bfb1c263acc5fa8019267203741d3533980c63bbc7468bf725ce31e45fc47b1981613bc99a80fd035a12145ff842508ba3a8c3e682230d5203cc3d85337a51a4cd62a8933717de088c99a53378aae4cc299ac0fd035a3d840bc53338aa64cc62458c06a65f03b4038446f8852109c600846f17fd37660408dd8a07f046481f4ea1855a0ad45fa8b810f1717cc3c4c489180917ce15986a901e609d4197865b09de2db4961932f0f161f341a98efb0a220fb41ff85f30b9e1bcc75587890db61b7475082fca65f196c2778ea30ede117c00990cca5a703cc19782b50e3112ee25d92d2a65b139c2708c03180a022c77f532b9d9e2fba994c07517013bae5f790271dd54c9e20c8bfc9d0f107c5f94c79890a2ffc23d8489180231e432d84251d0e0ed441c53258cb6109427784649e0b139407682bf0d523d9c03a4cc381360822660c05302a915ae1fe8f048acb15ac2b286ce8adf15bc2ba8e4a997f32fc3088cc297372e6c5d9818f19812e6e0d28b9aa647405c7f945818dce16028c5c5df231532b62598cad095e3012259c4b30956300a95ac3231da539b60768e6d25694c86107855702cd43e627090f8a63f015c22b531d89564ad4332931b8f961eec24952b589564ad276bc0ed0a223b5c7634d758e621354008845c999b33346ba531987be08ac1ec5311a6264c4298bc3fb07fa2bc298ac5cd0ba2265a989c23d046e266a988c951047624ea987ccf901bd46260a785e9166542160a08b329677173c59d46258a161892831c8370ebe07aa67cc0d1019a022c0439062993b1a346fd42f785ee0b0c8c4877e992f421464b4c35986a33e40f28c9c9eb302240438f58a61b0334207530b8c0e17642e353099d46117a802c089010e40127cdc02f0a623e6c968d2d10b81274e2e885cd13a5406626d84d70882123c80c5307a60e0b3c8fc53078066076c891444d889a126c7c35305863203e40544df19c1a38c4029924485ff37c417f51e5888642c2410c3030e251cae3958820953b282c56c827914e909de8f28a9d04ee2962981d1c910754c0622c857ca5ff040c18d52fd8c86193c3fb8de922e14bee0bb802d05550fa636e840107d241c216ec2dd0f85491616982d905111b863709244a4fb0d2493e515f87560ebc117915f216e05e217bc3e705ed4be616783dea5ef0db41c55261a4c200ca81cc5052071491e92386549f8f127c7e342f3845a0bca97ac05b25e92a5e4fa8351152d4bd602e806117414bce29186e702e2160a3eec5210db63ae42f7858b0fb94bc637c8316a54b17a4952525f808a497a977c04f20214bb602a8546a23b10041b383ca8a9b17a42a64de381120cfc93749638d8a378a38cc4ef22391ace19f82e28cd31acc404866912c61ad438c46b390961c3c3598702a5d7179c2a752e98da617543f952e589de4b92973cbff17ee3004277825b25cb10947c852e3884a097c970c4ef1f214b5e01d92d6a5bf00ec76352dd8316067c0d18ba2a5b70f5417152d984e20b6a090c22b07aa048296bc2bb00d94b5608e817ea5a713cc4ef52d1845a0772967c08100fe308263cc4e509de31e2966c5571ba94b2e34590909ba31c2431f4b4f9ba22d3a790cf2100363aca964c1111d2e05da54ac0ff1dd9080e54a82230405487608c921ca58f03f412a52c589f610d423452c39f3e117c960c00d002637f295fc3391dc6) (ReplayFast.packedGroup 6 0xb8a8d4ceeb17f945e61ce8bfc81df03bc075905797e606b45c04f5f841608bc115823317de1ce482b8c089dd303ac96b4ec9844608845f78e7f17e128ae112822f04562fcc7648bee804b4dc4012447d9c1e1c8403a4025804a4dd21f0c18f170105be0c58bf2804b2fbc063801d004a4a4c0b7402597de2e041f08b8117de08d40c48025180e06ec8d443e1831e4dd45f9822517fa08845f8935701b6036406980cd16da09ac1348bf907c20f1c4a4824520aa28b44c985d107de45e2012cb8126ae03a40c48a2b18164dd41308bf5007601b438d873f08fa082c11580250e72058a515cb81031203a4105936726ca28ac0008003007632445fa8325065611f45fd935f17f128ae0c4935726ca03a41058a2b00da002482e4a2ba6d6016c9ab820b01d24d947748e8517e20cc41158bfc82df4d5c06380d90556378400e826b08f639ec600816f035a3d7a0b7cbf9045e08a4118816f03622ff45f883e11812301c1e3855314554d5e9bc8bef26de4d5a9bec6ff18154de69bc9356a6f706349985379818e036415282a9003a4a4e1c98e7b030206b45f9848b090a11ec2448c0717fe300460293211c224a4a9abc0d91702413c9ab53778dfe30229bac0d905494dc6117822326e14dce6048233044e4dc623e8bf2a3532e04105826117ea00ec9b891a917fa0894117822b04662fcc5f78739181203a42aa806d1cd6058a8d4cb8104c24dc41348bf904d60fdc9b98bf304422fc41f091a8a6e70fdc23e537197ea0aec9b18bfaa6df03649b7816d05514dbe06380d91cf60074152536d980e409c0d0822317e54dae0cf8bf304464da60c78beea6cf13bc272847118014d869b08bf2a6cb0e4c06c82a8a6c7031c06c835c9d933b245f8536188322fea9afc2a3080a40d2012c26917f209845fa8551006200a4012935d1802157c2ab8c09180e1414701823325be41349968108a6bb140c234535b97e60e8c23e5359a0b64d5e15e8bf4a6ab040c7855353980610a424b535187462a529a7c03b0a0e11b49a78bff0cc64cbc38d87770f4e3ff45fc910b180632b426f842709254d3e1a185030d414cd6021842501e2138403087cd0f9e3a8c9498f5117de15442a98c0920c208c45fc808104ba0cac00a873702164d2c0bf5107835a3a1a3d8c42908bd14461cc8bee896711e460041ad81fa11ec60084b3181606b477e8bfa835b06b42708788835b12145ff851117ee411c99a8f510f621ed45f78e651e4206b41c99033220e2fd2238c47118094d3620c8bf2801f086c02e839d10d63a9c756876f001e0a7a435c009001621aa9a5c20f04224d265f7934587462ff29a0c25d064e0ac414c52df81fe2e040818bf3020e301407080c926822fdc96f934305494b7e07080ff1702040c5f9934117ee032496f8c01268a0a9296fc10317e603fc5c08189041e020402d8107180a0384415855f25be302438d871f0f7218a41958bfd268f3d2c605534581c203fc5c0810317e600c40c4820f00b6032c234855125be1c6c38f873f0c52059c5fe83931c754d0e26f84e109c6300c6008c090ade4b129a0c20f064e3c4a99fc181031205dc5f74d81863e360277dc5510abe3bea7c6c21d0432084c5f78bf117e63e347918b80a67b00b48f7533b89162e02992c73f1bc20e4c1d18bef031e059a985c57718113cd6119867b26153b767898bf693b7198c17147658116300c2448c050eb711ec7a98c008b23018c07f80de88fb105c5fe406b981201ac2a98c07035e2fcc1098e7d00ee0e4c0c0805b01c2105c5fe83a317ee0adc03a87210e4a1d943e7847d0f72002c14b447d8426038406580c7018a2db41908ef3065e301430a8845047e143420e85d720ed01ae604817100ee1eb42c88bf300d6070c3f1845d084a2ffc3ad847d18091d6e10986150bf116460c082352046091c081824d035e2fec60386110aa6276c76e8f5108ba1f7c20d842b0eb61642314c08106523a9a03bc16d00ca06041c984dd08ea2e043148077264a300427384ef1e6a300c6058bf701160d0c06f532582e24c9499bc473180918a60b88629264a3012314c4dd02e205b42388c0109da18a4604533388e63002779c321064e2fec7798bf8a65b13e4314c6290c0d11d60d6932d180a4ad45fe8475180213bc72a834518154cb60b8932480ef05c4996807703854cb6811932589c24bee26f8c01258a300a79ac0b1017e137427384ef1806302c04580df067e0ce45fc8bfb04be0ad479a8296a56b105c5f950f9835e3b0a800cf03200100d603392d700da2fd401a8261007a00cc7818bfea0bf06040d28ec3180d3d4e078842900c2137c04180631ea62fec823905f0f7a1f3475382110426083c1068bfd18122fbc5f88119256a43e4973cc0703623b0a95ac08709be1aa46058e031ffe198c24b4f5381e210a426f806301fe121481492b518124b9c97d8211041e08345fe8bef17e206c40438c071c063d4c60587cd1d464a3422f85510cb63f7c1d18bf6a5f7121481480ff266203c403084df01063d4c3e487b9063a0d72973d2b5181212148148bff01fe03c426f848b1cf6301c00d8f530f9a3a8c94692930aa22fbc1188178a56b121481480f109be185428687cd1d464ccc946505f89be03c40308083208e417c9738c08a0bf137c2148ea308be4a342a8876f00c6417c108820f041a)) (q (ReplayFast.packedGroup 6 0x48a00ac31d17ee0cbc60580150d462fdc1938bf9065a2ff405c83d5005e009c011801b167a00541978c0b005a19e424a8c090eaa14bc8b0857902451d562998f34892b2fdc1938bf9065e302c33d8c030cc60cb45fe80b907aa2fc41e0832117f60094013831d002a16445c0802320762fcc3cf8c05017e042c899874f0eaa1c7c3df8497092a001c2149029180211ac0748c0681732fdc012832d17fa0c9c7408bf8802b2fdc1968bfd063a0094206832f181613fc6018503180210a42828c0900461e7c602832717f20c845fd832d17fa02fc05c80b5021600bc00d802707822cf41ea8bf122661d3c3aa87bf092e3f143318bff21fe2fd412d8015007612145c0479f865e302c01284f91de517e630884e30f3e11b45ff85650bf11f265c0861109c603c42368bff1d32159438d87e30bf11596034861101e20864109821f17e22fcc5fe8087034a3a6439287cf0e7213ec81d8bfb09f600f430884e31dae1aa479d8c0a8657016c30884e301e21ee43e48739086a13ec79b88b885632ffc2c480f10a0e300424680610aa606b47a88bf31d46084c753426d856215bc604826b04da1594605826917f20cac04084e501e211b423d8bff1702016c2958e4b0af62fbc813821d1cb63a623e5c4e50a0e300c65687390cca109c98d42b1806211a4962935d09ba14046018c0b18120ac45fb826917f2199423b847b08da301c5c08bff20521844213931b13650ac62808c0909ba11dc23d846d180e2e045ff90290c22109c01e89b321921f2c15887bb17ea124c131866517f12e4e27284ef09d630146008c03011620b2515c41702062fca422c0f11d8d0cc627283311d4d20f602f825f010203c415b83971cce39745f8876f208a18a4604821b17de046482f80748fcb2fe45fe871b1cfa0adc7ae4779866644c2386c2b525150b1e60082c70cb62fdc245905b180e2fd499a869710890b1e30a821318021094270845f0f661f942458c070aa617e202ccbff180210942708061011603c401284fd058e302c3868bf300b2018c07f85911dde3a3419b8bf717f22ff432d8211261218a202cc08b09fa0b1c605870d17e630045ff802517021de432d8bf720b60cd47778bf500b2418488c82a517f200b496f85b907422fba3bcc4e101e2067c5e8470d980213840788025035a040c5c08eef17ee196c1979320858f13f46008bff0a0e009419c8591170212343868bf302064d5477782c717de44245fb470d804a13f419c8591170200f421284e100c203c48858f4b17f22ff4040821106523b4c753872f0e3e3a640c0818917de4d647618bf702161c3239cc0f10a0e300c65684df0a19068619c8e7481d303a40d08ec686b30cac90042c781e2009439c8b810ef22fdc19a905b20c242e4152835917ea2fe428284fd04b20b9401d8c0b18060cac33282c70ef61c7c15e80708ef31ce45c084e101e20184012865b1816141419c86a11e96198c5fe883d1d1a037c5fc808704be1de45f8483d865a01945f7821b1e251ce601281ad17e61d947a98c0309fa3bbc2c88bf70672196c60544d589aa1172259c15b0379082e74c8bfe804b2e4c602802509c64dca012cb93180a082c5158bf31e8a2ff4117822b04662fbc39c8c090c2a062c0128c070aaa3d7c0b14025804a2e0441e84b29e8b28ac95a4291831a301a012ca2b17e62e4c60280f1004a2fdc148807f000200245f8822904562fbc5fe818922263e02396c0750e361cfc7a2429194562fcc5c98c0501e220f4600802517ee45a4605846d17fe0a44196832717fa2fe411993572216302474c8cad0c2a3d22148cb93180a03c4148802517ee082c396516997263014078883d180200945fb805f04164dac1978ea70e3e415e74c935e94572e4c60280f1004a2fdc10581ad044608945c08bef22d22ff2078c0ed01e2415a148c83d18020a4423ec47b17010a468bc802517ee0cb414a829117fa4d5c23e8a2aa2f320f4600917923524d7e2368bfea3534db40128bf700be082c01e8e9923521c6c149873f0f7201fc0048bf102c208a45f75179907a11dc600483d81b603647648b93180a45e45c0802517ee017c41e8bef04462fcc07884e104522fc403f820b045e2ff41968ea70e3e3a8c9b5865b1d8e001c22f5321856e1c2a8bccb93180a138441e8bef04522fc403f820b004a2fdc02f822317e603c41178bfd065a3a9c75182311812036c06c848b180e154c8258ec98d4a302a41ecb93180a13840128bf704163b24603883d17e603c48bc855f181208cc1168bfd17e21ce4196839d00fe32440c4933aa2f32e4c602883d17e61384078882b17023b24998483d97263014270802517ee06b41108227044a2e045f88c0917fa03b42af883c9d932e4c60284e1004a2fdc2ab8ec917e606b4110822517022fc45fe80ed10793b262ab8b93180a18740c68ec91ebf1d243f085929d9306340128bf726423d7c8bc4b93972612245c04b9397262ff41198c0926ae08bc5f7822b0e7208945f980e908fe11cc5ff8c01007a444c8684b9397262fbc11192b497274dac0128bf7073a0cb41058b931d922fcc0748f12972700945fb87471cca0adc0128bf7073a082c06c8b9321ee39740758bf517f22fec898c30122614d5e112822f17e606245f751a9a6da00945fb805f04163a1403f8bf1045208ac8d4529384e2) (ReplayFast.packedGroup 6 0x1cc21f0c05f26d1082e1ea8bf88237046c1c9805f17de00b406e82ab07362fda08dc05f17de0054085811b09ba140427d84f51812300c602821d010603c4756855502cb11dc603411b80be0594707872108f62e041058bf702362fec23c812381de415a08dc027004a046c19a882d1726048c602420b88f62e040b28e0f0e421d1c73280150792082c5fd80b10235082e02f847708da409c1054291852201c21e4c2b50e1a0a46002829682cb017c5f78291043a083c6048bf3035a2e041e4805f17de042c2a88567204e0592148c05f17de042c0b0829107c111e623b9026852306b423c829117e5046e02f8bef00ba0054085802f0a220cdc1998bfd17f2086c040811b0d463a9a33bc7452175144602f8bef002a042c0118027004a037c2c880e102062e045f98189041e058464884eb9c1e0004944412389be302c60181230d410b1602f851082373a4479b816881831d4c3be874f0ede097c1ce82c506960a5a02fc0c100be302c19c8bfb06862fdc159834517fa0cfc5fc8f5d0182017c605811917e20d145fe833f17f20f1c08d810b023b13ac3b6405f8cee1db4060811d17f60cd45fb833717fa0ccc5fc805f18020e5c41c405f818204745fd833517ee017c08d811917e201fc00a86770f3e1cbc351c0f1266d19de08c8bf1018204745fd833717fa0ccc5fc83c70236042c275c74d03990476060811d17ee07261a08a94823b047415a8ea108de2e0208ec0ef023604645f8807f023a302427881c917020f0c237c47b18010f0e077865b1ade1e2c5fa41c98236017c08c8bf100fe00547538ea30e6a399401281c91802196c8668ddf002600141c984651d0a15440c0817c8393046c08c8bf100fe0054769803d26bd047608e84e509de1f8a08ec05f01de046c060811917e201fc00a802f0e6a399408e8bfd023604645f8807f0182037401781c91802196c875411d81ba0cf45fc825f219a0724600411b81820374064811917e200540178023004e02bc10c820d042e30245f98bfd1c0606b481d834118162e045fd8bf7056a072438c8c00818304645f8802f01820474600811b043230240e4c57708d1046e08e8c010786300c08c8bf100fe046c00a92c50ada3854236847308f6301c6048bff180a0cac5c0411d823a302c0e480270046009406080df01c212545fb811917e2005432d84ef08de2fcc10692c288df03840d6871917010f0e08e8c0b09d6009c01180250182037c07086a317fa12545fb805f02322fc403f811b002a042c1e18c0108de05cc70a841118120f0410c8e77226511be1e18c0101820f26017846887870474605849517ee196c0e480270046009406080df01c212545fb811917e2005427392c3041a2fcc0d6870b1701072624a8bf70392300423d87b08393009c01280c1092a2fdc08e8c0b1d422fec2c887b0823b1a94060c49517ee017c08c8bf100fe00540858b6d09ba047433b8bf90eaa11bc60088411816141427f8c091806086421480c11d4e1cdc3a88ea30f7e44cc0e48bd1251a12441e183c90cb2197472d484197f231e43d8446f8eaa12545fb811d0cee2fe426e805f02322fc403f80150a0213ec2818c091806302c10c87370f7e210423787b1856e2e023aac49517ee047433b8bf909ba017c08c8bf100fe00543d88c010a0213ec2818c091806302c10c86650e6e1efc3aa47b1892a2fdc08e867717f2097c26e805f02322fc403f801502162db43d88c0b0a0a13fc6048c03043210a40608ea70e6e37f43a88ea30f7e196432e913303924a3424883c30792396e2ac8ef48f63097c26e811917e20054866865b0eea37643db821917a2302421484fd1805047608c811d01e2301427b84f30b9119de26e849517ee04645f880150cee08641068c0917e6141428081ad181630045c0865b264119de26e80cb092a2fdc02f811917e201fc00a80c10e6a3a9c39b87511cca3a8c3df867718161ec427d8c010cb62f4400990cd1d420d745fd4bd189ba117a3d8c11917e201fc00a84dd092a2fdc02f80c10ea21cdc3df867718163a9c751810b005a300c5e882e3078244cc3d84bd19806137403f801500be1cdc3df86630ea91ec660485011802196c3d8475589ba125c214842726be300233bc4dd021600b4281850509fe30046048c03226610a433b46a3892a2fdc02f811917e201fc08d8015021600b41fb82170d461ccc5e887511cb61374281850509fe1cdc6008c0918061efc8998429078e1d5424b4e5b8d4a1a8a5e8c6a30e6604645f88217092a2fdc02f807f002a03044ed8c0917a2138426f8c01180615dc9624bd18d4604645f8821700fe005424a8bf700be1ccc06080270046009426e80df13b6302460290231e024d824edc4e309da1f8e99b8c008e67008c013802501c203c406f84f918091a8e0118027004a302c39980e101e21a8c06f47558cc61d545fc4733981604645f88217092a2fdc02f807f002a1e7c39a8ea71cca3a8c3f1855113b6300432d846500261cca4edc57726ed1f8e9bb849517ee017c08c8bf100fe005410b879f1d4e3a8c39a8e65005e3dac600865b072e0a7e7a6829e8f3f046c08c84f109de13ac6048c0118063854962475587b60b8a351cc0509ee4dda33bc4970782276a297d1071701005600a831d092b00b41524123805e00b4897867706ea45549ae40b98a66))) (q (q (ReplayFast.packedGroup 6 0x6b481c8b8117f63cfc14f87b50f6e399439283c902ba01d214fc11b1802071c604816f01722fc4946847c82d302bc605849517ee071c6048023004e05a45f981ad20722e0415a8bfa82d3003c0578c0b039a071c60482c502de046c600805f17de0054085820f10561cc49bd8b80815f071c604800f058a05bc05c8bf10236300402f8bef002a042c00d8023004e00940578bfb1e1e30140b48bf3041e20ac5c0859101fe13f473d8c030302020c3984169801e02bc1d38bfa815f046c600849517ee196c0e38c09001e0b140b7805f17de005401180271d4203041078bf3035a3e5c5c092d31809003e0b7849517ee071c60480b917e2017c5f78015021616f46018083015e003c605834517fa086c773400f815e02e45f881c7181216f4601816f092a2fdc08d8c0100be2fbc00a865b001e3bc45fe8665067a2fe2057c0dd02de071c604805f17de042c05780f101de30145fd83e106720ccc0b48c0b17f21d043dd862a82df12545fb81c71812046c600816f01e203bc1628c0517f603741f083390666302c5fc865b21762e9c315416f8236300402f8bef0aae301c2a8849517ee071c604801502de083c5f981ad080e2e0460582b70e3105be02f8bef092a2fdc1cd811b1802017c5f78557180e15440e38c09002a042c171829f18160734203816f19210f0e148933a853f12545fb811b1802017c5f7805d002a196c1e18ea71d461dbc14f42e3838e302405c8bf105c619dc5fd80c9092a2fdc02f8bef00ba0054085801b1d4e32443b781810d46302c19f8bf91cba0ad473d8b808d47046c60080150cb63a8414e4677892a2fdc08d8c0100be2fbc02e801506720ccc6058bf90cb6020472f90ba892b125419d8bf90102005419a8bfb01de017c5f7805d06822ff410d87370f7e0d0c60581c7181218ae05c8bf1023630042de883f1805143e0c0862b204d122e0c78074880f141482643c3838e302405c8bf105c7020c23e42c58046009c01280e101e2037c27b8c04838f071c5fb933d038e2fdc016874717fa046c600810b00be2fbc1628f3d1d22071c5fb821d0abe017400a8ead0c522fe419d81cd26f9071e35181c717f6046c60082e31816196c1e1805f17de08742af801502161d344358eac8787046c600805f17de042c199833717f22ff41ce86771e790b8e0e38bfb00be2fbc10e811b1802157c05c8bf1002a042c01283390e6607343988ead05c606041c9839d17e62ff4081840703a6093a0e6c0b917e200b4040808317f2073460142e3838e2fec19c873300be2fbc10e811b1802157c00a810b078d071e02f8bef043a046c600855f002a042c07781c7170206b45f983c318160b8c1e3c18b0e610b8e016808101062fe460182e30cf61aca1e1c0ef00be2fbc10e811b1802157c00a865b1d420302171c0b917e20f5499341c781de071a0e6c67b03b60b8a0e3c05f17de005408ec21d1e2503067cf92c108c902e6060811d181602e45fb805f17de085400a8027004a0ce439981c70b223c4c5c041c7823a302c02f8bef042a01fc08d8c0100ba005426e84ff0a0a1cdc6018c090f6e10a42af845c8183017c5f780b917ee0e6c5fd80c101722fdc08d8c0100be2fbc0118027004a071c5fe81cd09ba138472a80df20462e044148bf2839b2fec0e38bfd01de0474605805f17de085403f811b180200540858023004e009475685510abe155c6048c070a0a380c996904d091604220e3c0c101de047460580b917ee017c5f7821500fe046c600805d002a00b40e6872f0e8a071c3dd8bf907820b8c331867b26a5073608d8c0100be2fbc0118027004a137427080df180a04048118b811f262fca060c11d181602e45fb805f17de085400a810b068a0cfc5fe8bf9078e03040e6411d81722fdc02f8bef042a01fc08d8c01002a196c2778751023a2fec07783c30e9e2e041ce850f17f904763a8811b180202e45fb805f17de08540858333066e2fe45fe83c7073a047441c47518236300405c8bf70cb6017c5f7875107361d323a8c05f17de02e45fb839b0e9f046c60084ef00be2fbc10a801500fe017439b87b70e6a399405c8bf70cb60a7a3a6c11b1802017c5f7810b0046009c01280e101e2037c60284f709e630244198c02817300b405c874781de437c5fd40b98e8e017c5f780b906760d0419a8bf917fa2fec1cc87448173017c0e2802d01720aaa3a3c11b1802008c013802509de13b42708c0b181230141a1926f1e023af205cc375017118ae3158254838f046c600805f17de01fc10a810b002a3ab42ab8c070abe3024648818100ba1cbc3a68419038e2fcc0ef8f1a8e8b046c600805f17de01fc10a810b002a3ab42ab8c070abe3024648818100ba1cbc3a68f5b03be106478d8bf28d47017c1cd8bee8a1f0cdc19e8bfb17f203bc15a8dd888f30adc5fb43e180be2fbc0118027004a0f8208dc11b266d0f867ab810717fa3bbc1ce8bf6823700bc08d846900be2fbc01180270a0e03c41f08c090ace11ec5c0902708f202f4107821b042a2fcc5fe8bf120762fec2368bff1d321c943e785110a1e16f465645118d524d1a275c03d1cda11f62de8c0288f300bc08d846907c230242b3805f08f62e0481380f10aa22fbc08581631c1e1c8482b43e181e2017c5f7821d09c611f4017811b08d2154402f8bef002a042c1f0816309d6) (ReplayFast.packedGroup 6 0x3004078834900b22e04012904f17ea00ec15d932f0e461e3477f82a5047242e2079c31f01e5059607880ef00b22e04827812317ea302401d82bb09c609b460586a905620592136c0f100b22e048278bf505764d3a078c05917022fec0788343180a0a445fb833504d90a4602c8b81056e0d0c6028bfb01e201a41488059170200941e28bf507c22fe43b5876d1cfa3a2c38d8359084e300c04580df06720cdc6058bfd09ca20f2213c3c517ea0f845fc8bfb05221dac3b68e8b1cfa1c6c1ac8343180a03c403480591702009426f883d17fa0cdc45480de86b3097c5fd80f101ba13ec2818c0318163b141ac43e187862fea1e2c343180a2fec0788069052201645c08025078a1c6c73e9341219e2fe460585031d190f1602c8b8100764cba1a1cbfb08e603c60788eed17ed03c660080f108fe2ffc212805d18160d4c2778f91250a097c5fa877917f103c607883c717f103c60788c03180230141a18025078a2fdc19a90b8878b0a4402c8b811d3a1ed473282b70ed503c66008c0509c201645c080f106860a44012808b1dde2fdc1e383c517f10f1e199835c878b0c9c99043c3866643621a9c0590f610d0e06e835c86571a2c37d42e78a0e32b47368427265e1a4c38d87a709250a467768bf71dfa302c32d829118010b1e99f8bf2856318447b3932e85233bb45fb8efd18160cbc012806908e611dc2368c0517fe0ac474682c717f230240408290858f00940348e8d17f201645c0803d180a03c46038eed17ee0b1c04592c501be15dc19b90270fca3b1a163cc0509ca03c402c8b81004a300c65687cb084e1994304861d09262fcc3de82550e3e060474c42b18a0213ec6048c0301060a462368bff08ee301c02c8b810aca0caa0d8c7690e4506b672582a48097012c73d418da6162fba079c2e706a50166237805917f6411c0d88bef091230140d68bf301e24cc4270820f031a155c079800d1ae903ce0c680f280b306b45f98765052201646054291891230140d68bf3004a11ec1488c011ea6300a02cc48517fe122460281ad17e611ec60082c71ea6302402c8c0283631e240d8910717f612141a182b1181215dc02c4343835a2fcc3ad8c028563441c5fd81ad17e61d940128291181611ec8838bfb090a2ffc0d682c717e50a4627f83390b2106c60d6800f004a05fc0bc84750362301c23d848918023014148910717f612141a18c090c6e154c48b82b1063a44021a1c489180a06b423d8c0117e63d4c601910717f6121402c4291835a2fcc00786150c3a4b9c60440f3841e155c26a40b998022fdc05c8bf501e6302c969852e81730c8403080f109ba003c01285f3181613fc2828c031812020c21480b90e6a1ee47538e650e363a8c22e8efb0aa60e4c1e18c068173003c0128213043a2fcc5f781ad01722e0494687b50f6e39943928075052206040b440f386420d2427f8c030a0a302404180f109ba037401280f3170200ec7918ed304262fca11cc349181613fc6018505181210a4041825900c203c426e800f004a2db4147826104d22fd45fc831f05ce0d0c39a8ea704721df47518ffd08ba117c3338efb0aba15642af8f9917de0f149a2434381ba00947c68329843a087c9a4426d8652140c13682a486530a7c01290b8824700942808123066a0a7c85c412388ee14045fd832908d215442bb856f17de409c091871b0e7e0a9c15283930682059c10d8bfc865303c40188423085a10d45ff8c0309be41848938bf918161aa498e42e3a0b62fd214fc10317e6067c14f9118858b3dec604429fa0b62fd401d810317e6041c602805b01c203249a582bd00da1c7c152906126862fe431492df2691073612c8d8117f1071e5fa80cb01922fec350910b2671068600780250aa2155c5f783a302fd05be15a832101de003c012871f0ede01d41e48181204e05a61c9817682bb2ffc01e82b50a2239b4601811b8e4a162415a832101de4b14236855117fe17e4604857717de04045fe85111d9e08542758bf082032fbc10d8eea817f00ec19280ef0e3201c45fb871b00ce1ddc01283251ffa1c645fc928f17ed017605f8bfb01de13e4012848908e6121c23f8b811802301c5ff82bf034a01d4212811b0e361ddc3d68e7d02ba04140b48bf700ba2fe40448de31e1604045f780bd2521017608284f9001e009472e8f7107262fbc0bf8f0b0aa2017422e4169804a019c947904f0d422fe45fa86631ff9057605f8ebc823703bc1a2833f06862ff45fc8bf7072e0acc72e8e7d0e3612245c0810b834a01d2080c06300ca4cac5c040bf89f2161205cc00f004a15442a98179035e301a058c05b1bc21a7c5fc8bf501020ca401d8e8480bf1ddc3488025068241845fc866500be30048278bf51ffa2fec152802904da20b460240af8d160c6a02fc7a7107d008e08381a0802b2e0405880bd017e008c02e8025002a0ce4780405d8116300c27393328047019c76e401597e62fec99384dd1e75003e08d8c0101722fc400784ed09ce11f4604400f81722fc402f8bef002a042c0118027004a071c604816f001e02bc60581cd0a0a037c02e8c0520463c3c0808bf317f62e040c490d480bb003c0e38c09015e302c0e682c502de017c5f78015021601745f9820f078d01760b4800f015e302c0e681c718120b140b7849517ee046c600805f17de017400a8023004e)) (q (ReplayFast.packedGroup 6 0x412c9468c0b1806442c5fc832700de084c16240b1838615b4600406b800a001c02c8b8100d601de14f8bf680d71c6c02c8b81056e004e002800702062fcc07080591702067c03a400780be001c6008577181215b4603805917022fec0358bf7056a0014070816f0f9a004c60284e30c221434236902917fe300c08d820c80272fec00281051d0d001e5fd806b17ee0c8402c8b81056a017c2a880770e361eb473e8007017e0a640098460800f02c4603805f0aa201dc38d87ad251a300c5fd806b17ee0c8402c8b81000a038415a8719181639f43bb80c9018a003c0128b6d180a13847a8911508ba2ffc32e8659000e004c2158297038e0e4c94f826317f20e541cb86c117fa202489682c91812429c15840b180ee1c6c73e87ad17f601ac5fb832100b22e0415a805f0aa2001400780250ad2302427680b908ba02fc0098109052e06bc0b4407780b22e045fd806b17ee0ad400280e1001e009403b8e9b02ed01de02c8b8117f601ac5fb82b500be154400280e1072601dc6048569021501de190805917020ad400284ed00ee084c5f99023265e0f240038f750ee901de00280e100b22e0402d80c1017e301479f8001265d01ae5fd8025001e01ac9a8817680d7017c00280c902e201dc60085730af601aa03bc05f02e206045fd800501c2032402c8b8100ee1c6c96b869f17e901de02f8171030201dc604805917022fec15f8777000a032401280b117fa413c6f082ab039a2fd205cc4ed0f5a118a058c4ed000a038406480591702087c058407780be001406485710af201ae72582aa80bf003c012817f01722fec02f935117ed017e05c8bfb00be3004007802502fe05e40c0800501c2032c02c8b81056a01dc05f8109049a01d438d860700d501de05c8bfb064201645c082b500be3004007802502fe05e403b800501c21c2a05cc05f1802003c012817f02f201dc0c08393000a038402c8b8101722ff41d18bf7056e01d438d8e7d0536001406580c90cb63b2205cca2b0009017e23b800f004a05e4002805900be408c0e1405f801e00940bc800500b2017c05c8bfa80bf01645c08c070a0e003c01281790302001407080cb0692042412682bf00ea1c943e7805f08da2ffc96287388173040c0e1405f8c22181c604400580b22e04007802501e202e46008165180a086400285010a0630246058213043a2fcc5f7805f02ba057c60386111e09017e10c80b9180200142808c09043a2fbc02c8b81001e00940c081a502f215b46034005843201645c08025000a2fbc10e820f18122fcc28780b9180201645c0805f17ee08640028bef04362ff40128069202a2fe4077871b1cfa3dc2002c15d02ca301408080b9180201a4078805f17ee0c8402c8b81056a003c012817f02f20e4c0c080ef0e3639f472e8297053a2fe40028089258a3c9406f8c0317fe0cfc1738c0a81df01645c080f100be2fdc15a80ef00e9042e0858c0682bb06345fe821902ca301405c8c0100b22e04078805f17ee0ad4077823917de08746048567180e409c03a846d02b908e62a88165180a02e46008059170215b42bb8c07181206943e4418d843202e4600821b043e063210cc165180a040405c8c0100d203c402f8bf7064201645c082b501de009410c8bf904722ffc01e820d1da61c6c041800b1cfa300c14b84fb202a0e5c5fe4239817211b46004219820203c402f8bf7064201645c080ef00b602047538059170203c402f8bf7056a0594602871f041a2ffc05c8c0108d605ba106c03d265d07261078bf282cb02e499941018172300499b820d181203c402f8bf7064203bc02c8b81056a05940e4810117fa02e4600806909ca137c6058c030116380a106c0f100be2fdc19080ef00b22e0415a8165039204045fe80b9180201a401284e309e213a46028c0b18060d1474a41c9817230040e48c0909c611c20e4c0b91802159c23880b925f5059605c8c01001e00940e4816502f1072605c8c01001e009403b817f02cb15dc4ed8c0882bf06bc0bc40bf8cb6017205cc0b9180a03c402f8bf7064201645c082b501de1c6402ec05d181502e622c80f100be2fdc190805917020ad4077802525a602e42708c0b017e2fe4044833f01be01945f7816510a2016c3dc8ea71da63cfc38d876f000a01d40af829682cb086c0e48bfc817f017c5fb8059170203c415a84e125a6302c22c80b9001e02fc5fe834502ca07245f78f69010e022c5f88c03043208342148c0917e643e4353816f0cc61ef424b41c9843a3d2c604416580be2fdc12f808109c201645c080f106420ad4077805b001e00943dc8ea71e7e1c6c3b7855100ea0a5c0c0815f02c902fe02f8bf704be02042708059170203c419082b501de016c0078025017e1ee47538f3f0e361dbc2a88075052e06041ce816582f22fba05fc4e100b22e04078805f17ee0c8415a80ef001e009410d8bef017e0a5c3ba8e7d0e361c3403a8007030205e42a88f74817f017c1cb8bf680bf017c0e480f080bf019c0788059170200940b28c051d2a300c05f8c01057e017a05fc165266d017e0b28c0500ce03c402c8b81004a017c60484f7251e2fe402e8c0b0cca02fc11c405f89ce020c0b28c0501e203bc02c8b8100ba302c192805f1da600ec11cd04f17e9017e02c8b81001e0094194821f043a2ff45f7805f02ee1c6c74d416582ca) (ReplayFast.packedGroup 6 0x4ce29e813284d3014c027820684bf0b0c8fa4239888648f208bc1172329087e33590790795086e02691b2843303dc02680a8842b1a2442f421380620b6c170833f21cd084632580ae841b00b400d828884171a5c87d911a840318f432841cd8d160b4c18c41c98a161aaa0b7c14b02dd071e89b838e835f115486d41a186d20e2c7f9828302e600ca0c6c053009206fa0c4c3690e4d05be141801282d30d3c93587a30d59059604584fd206d058636286cd0759057e32186ab2142193a0aed2dd1735048e2cd8fee8237113c975410b8d1619fa080c441091e414a079c44124d903c613a865281df148422185d30a8102fe7eb863b05e647ea05ec3ed24e502ee119860681731a2c1698684815f127c7b1407785024752037c28302a20e3a035c6890d1a005a02fc68d21950176349864705ed016634b9076806b32540c981a5172100961fe8972802b1bdc104400f8982404400f91ae800f1a7435284ff0d0900162629058800701640078003000a001c5fd8109064a0172003c00700d62fda003c003000a0324012832d064e2ff45fc800717e20f542064007800e2fbc002801500b22e040078bf303120384396401580b22e0423c805900de2e02007c003000a01645c0810317f60c845fb800f057602e45fa400f800600140818bfb06462ff418f8bf9064a302c1908bf70176001c5f780591702003c60080150e364c942a881a10abe301c2038c08802b001402c8b81000e2fbc070848a801f000c1918bfd063e2fe41908bf70176001c5f7800501c2032c06180591702003c6f0839f074a48ec0c78551006a4c9438d4003800e2fbc00280e100b22e0400180bd002a017c81140158006016403b8005021200549994077800602f40038bef000a038402c8b81020e301402fcedd002a300402c8b8109c6048c6044015800e2fbc002805909c213bc2768c052046302c00a8c08800701645c0805f17ee000c037c2bf057a0b8c5fd4003800e2fbc02c8b81031e000a009c36b071d000e0038bef0006072400180ef0e461e3438d8777000e2fbc10a8bf10026017c5fb807700de2fec002902301722fd405f8bf904d20f5471080af227902fe00280e11ffa03cc33186a91ffe302a05cc0050163032482740038026017c5fb8077000e2fbc00280e100b22e0402d8e85000600ec6488bf5072602fa03bc00717de001407080c900b22e04012808100fe02cc000800917f22fc403683d50e361cfc770816080bf001c5f7835300be2fd412d80770e3639f41cd829680ef017c5fa8059170200ec1a980b880bf01645c0800717de063c03b8bfb06a6004c0038bef000a032402c8b81004a02c402f8215043a083c5f88c0917e6408c077871b1cfa03c460092d3181644b41c9840d1cba082a078c005000e2fbc1078bf320460874604821517e20d4c00980cb018a030c02c8b81001e16ec0788bff0a2213aa078c057085a00cc70285751e4903be00280e100b24ca202fc35300be0012058c00717de001407080591702020403f80b317f22fc4869877280ef001c5f7800501c201645c0810317e6083c789406f800e2fbc002810317e6083c02fc0e100b22e0402d8eca8027001c5f7800501c201645c0805b17fa086c0378bfb02062fcc0c4801317ee0e746eb805f17e9004e0378bfb00262ff402c8b8105462fd401d8005000e2fbc0818bf30312041c602821b01c2016c6f08bf90c521c7c422406f802601645c0806f05760ad40588bf504c22fda037c00501c201645c0805b000e2fbc5fe821b00de3a9c3b787b90e3601dc5fb839d079101de0098059170201dc01d8bf5017f098400280c9055501de0038bef17fa086c02c8b8100b60014070874300df004c5fe800717de001406280591702003c0408083000200245fc8c0300de2fd4131929f17fe02c403b871b0e7e063c7c240b1800a032402c8b81056a0aac5fb4077800a038402c8b81001e0094106806d20460b1a037cbfd00b22e040038bef031e01645c08009000e2fbc10d800501c20e64058401397fa004c5fb806f00ee2ffc007808117f209a40418c03000a031494f8bf500fe2fc400480010726001c5f7821b01c201645c0806b17f602c481380bf0e361cfc2358c011e7a16f460440bf80b22e0415d80b9800a038403840b182c239ac96b407780de00240008393000e2fbc10d800501c201645c0807717f6040c5f9818920ba3b1a03bc06f0012001c5f7821b000a01dc811934c80ef0e4c0038bef00b22e0403b873f031e058203bc05917021c6c15f820c80df001c5f7821b00b22e041c9806b0e222fea035c00500b20a7c5c0405f80be1ee4648871b00063b1a02fc005000e2fbc0708059170202040048bf902c243cc7078bff0e423a62009c007051e0ea2003c00500b22e04003810317e6067c03b8bf700b22e0415b807717ee017c0378171072601ac73e8005000e040c5f98107180a038402c8b8100b6004c42b8e5d0e3e2fe405880b917fa084419683310f72302c7ff84df0cf6300a05cc05f02e20014003810317e60f541009095262102c603b8bf700d639f403783931cba2fe40028007206a2fd487b840b17f901de0378005000e040c9ad406f800e001402c8b8100ee00940078177000a001c081805f00b202c403587ad000a001c0818bf3020e301402f855101c201645c0800f09c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47bc86f80b11db206a435186a7882e107c66a46a39976105465e46a18a661a82058c049016239ea350c53100651a7e11282528cef06a40888e9702f119ae15e90e88ccf18fc113863482130934084466596c617bc5ac46638d16192c16886808cbb063c0c28b968cb3324c0cc8b9c8ca7459c5b446478112235231ec0e30e3118ae324864b028d18a67188e41081118962048b3d1a59181637c86f51c491806040807d18ad17e689d85d11fa117ce1f790628be3154c2aa8ce0823716b408d45838b5a3eaa1a0c3b51415056636890bc822b16840b881bd02b200b408a91f284ff1d9c13f41618dce05820acc171037a4adc023815882c3160c0b08341090d16ce06790170dce398c991459181c641f21e6c3fb0faa3aac3ca86bb079916066f4903c8af31b4c36a8a068aef15dc4ac83bb142515de1dc83bd12e115d669083128ae715cc50683bb12a515ce1de83b912d515c636386cd252515be876929d0c6d15b696885c68ad3100471c4147826e051c0194567864240322b2c6db238511362ed844c8ac7126c7cd44c5805a13122aec3f11f9504ae2ea812a88c7178423142f18b5a0bc207ec06301f9152e18191d28a830c1c4c5452f8bce246a288c1a92591143e2cd92f289e713cc7f045098aa64a5227dc709229d13c62ed8fc8843307f410c44ed80fa4b3a275c6e71d1113a6031927485ab0ddc16a44e78a564962271c2270c01131600d919286c71b541b1412b87e604aa1e6c3e3079912ee2ee91da892f173c7d34495850e0a2c13192f0892703dc86b448b80a638f2243c6c5222111f62f085a70e1218d223cc34105510a562e7862480b30d2428386b080872b9c02c83e3157244fc36c829515aa010c203c5ed20590a5657386d9052a2b742f7804280b30a5456e805915862bac28585cf14222b8c1a886d12025016614a805915c61b4456e8aeb14222b9c1a8847915961734387917720261ff42208507080e217453d4479a4860ef44b74059937a0a5456e85d115d62b8c3688a1115ce0d4402c44758bde1004755446f84c61aca22fc697074504a62928e2a8087010c22f85b70b5604a4565445f88be25bc1de8a1088bf11f4575829515ba11e4423884d0fa611d43f88acb08de117a23ecaeb052a2b742c4858d0b1625bc5658475108e11e222fc5210b9a187c48e87ed0fde1fac3e987db1bd22dbc43385630ac248642f88425218a384422f41298a420a5456e896f0b1a08f440582e311922ac41fd812502522ae44de837123d911be285846f158511e614a8add24322b9a237c5b7052a2b7423a8acb0b9a162c5b788a124d2049411a89bd1f6a39842374475852a14947278471136a44fc23744718a4a230a178c14708a6152a021c04315c5096e11e858f1141010e5758ae70da22b5414a8add22e21a5c235864321ba0f1442388491096142c28487f9100e1c5c5618b790c9e19843568f5500863d4412d8acb0f5e17343b387f305e209fa14ac29516a511be9398ae2852b2bac14a85ed15ce1b5c5088ae308d71a5c8b7917088cb1b4c7e744638b4e1522230c17921c605fa22ad2d51e9e152221ac4530a9d10b62258546852b1c2414a442b882a207a14ac5b1052a25bc1db86ed0dca2ac214ac5d9052a2b0c2d9917a852b176414a8acb0b5218d446084bb1f910a5614a8aeb0bb21b4c2d98639049244fc3ea8de908564514573442ba1c645fa214c68d0df5109e32186e0880f2b9c88d8a10852b175c2e785d3137a2b746ae8aca82cf01f402d80e3170901b6071803700da1c6c39f87ad00fa016c10e84ed21a2157c742801102ce0a5423243e1a4b2128c06f82ff8c0a462a047c3f5011e175c17f420b869a082a1e4c6e324110f163219171100639a21d4c695154242c21d2c6850cfe0cfc35243a380421aaa1cec69702bd0d660818254864b160c0888f6484e70b6413941ad875a0ebc1a081ac863f388c1c5429b8d2e0a6a17bc2f7073a162c2c783251532257c18f8325106a06241da8a86864b163c1d283a306b2163c19289610752483c7b743a9876a2a22192c3a90b1e0f1419286d90d2e0fbc8b791451bba29fc71b89a6878b257436c869722de37721d4cf6f04ea4aa21d1c3590b1627dc54d86430d2e1ab440d881d0ff2201c5bc86e104ea3dbc54143598b16163c2e683a306b20e964a1831f863e27f21acc58906b2256c53c86d90d2e45bc8c6914522e229b41fb85ed23750e8e4fb835914e50e7e3448dfa86b30fac1ac439d85ee162454889f51526190c36c869722de1ab48e19171103a2a342f688070dc639a42959300873317444d4435984f61b4c387883b1c121ff43c8853d23c622021a9c367104d0c9634b85cd0da60c921a1c5ed22e10bde17b8a9686530fbc97442f785ee0d444fe42f78b1e0bdc1a8831e864b1fcc83d884706490c7e18f89fa864714ac7ec431f8b9a1b4c34b831f13e20c8c40d88470d560c96308917086471fe43f98b7907d609d47b789ee863f1a5c8c683fd108e3aa43f9827507de0fac4c6909713dd0bde1a8894283130624173ce411ede051478442e38b16454216dc27d0ff21e3c8e242c98c821adc8448680858f02bc3648698858b1a5485642b18b1603ba14fc3fb1d710a6e72887068533146c31f4297832e3ce2148c581215205cc817428f803a00b40aa426d819246f207ec0fd215d) (ReplayFast.packedGroup 6 0x2b2e58285cd162906be1b6885f035e1eba53dd18914f52b0e1f591f093b30fbc4ec4abb87de272a55cc3eb168d2ad62858abe95630f8c1f58aba946f1a542b248a1914229142e78a3695432b6c2e68ac8953b1bd418a4a9ba2ae08bc0e04a99953217342ea89e495332d042e889d4952f2a5c4ec85d116892a5e2e685d513d126ee1f589ba8223070c08881c0952b217c1c64a9388a6014c2a7442d8b5a15242d6842d028d0b5e8879125039e0b5c06f4a8d87fa280204bc283012e0c6a179c1d9151a171436682f2951b07642e34a8385e634b2318c36b0c6238c253fc3ef07da26324d7c3ef07da26ba53dc14f00ca0e34229844b0f5d28465088afb0ba62c0a515cb190b9a2c22508c5cf0b9a2be22bfc38b0722052c3d74233846608bc2bf49fb8f5e1cd41c649c587d60fb46c7499993322c0c2e889c493c717442e7899493b7044c71849d382924a0a4e3c38b071a083466049c38b5a23024b0c96115f2175c4e249618baa174c4e1495f92c217544af485193a6214459f49a993524c545224917922e0c524dec56d201103ee07d91b68247051c09149ad845a181a302c2490c0a01447ca49a98baa17344cd49a7942a1c0a4ccc5d5138d262e2ec86fa866b418419a4973809e014c10449718f7208224b7c7750a8d220637a8880912f225c59a85d3168125ae4b58b450b9e2cb24b5c5cd2419258651b85d7132d257e2e98994866b0a9419a831492bb296c2e68a489253297c2e68a4c923b032406e851c92374b142694917a36e0c5a475c0cb01b6094a473c3ed07de26b246fc3e307d62ad246ac3eb23b9225e2e685cf165521562d6900910aa2302171c9110fba0b8c092815b112d1ec622587b0915b17bc6a248a98062007c14448a5a1de13f42b642ff8a560bfa2b6c5250bb615b408985c6914317342e98a3a9137031c919489584762662202d27b108d100e201840501bd217e0a8885e911f181c11685c6906b0c5441a831691134bb42a448818df218fa435cf690381217e09e803290ab112c0a3485193a617544f1484586d23904318c6310715210625280b88e870dac0b78fe503a60e7a033c1d706d6019c3a182331a59178e2f1863e907f129433f483d814a17ac10248398292428a3b4c6950ed120d6027828a906709c4170482d8da241ca2adc7f70fd2156a319c0c90c6520ae111817c849f032c06d824e9053404431f405980b22172411c507204903e618a831901f20d72101d21d0405207e02b8f768c8f4844101422b845647aa031c0630c8d1a8603186a08d83018c360462b80c618aa245c0630915051e03181468b67018c2d9462580c618921f0c06307c1071e03181c682cb018c0b241a180c6068208bc063022d0a4603182909023018c74a480b80c64002401c063253d008e03180228fdf018c99147eb80c64c1a3f2c063261d1f8e03191608f9b018c95247cb80c6378a3e4c06323f11efe0318e928f7b018c95947bb80c6494a3dcc06320a9139e03184e68f6f018c62147b580c642d23d8c06321f91ebe03191368f53018c80b47a780c63b923d1c06316791e7e03190ae8f23018c746478f80c640523c6c06320751e2e0318f9c8f13018c7cb477d80c63c3a318c0630c61037e03180de8ef3018c6f5403380c600ca3bac0631bcd0e7e3a28fbc86b710a41cf835a8edf16d41248dd08edb1e143fe88110ca20b0432086808ed71a3405283188ed31c5c93e86ac8ecf0f8c388476585a6475c05c475b80c6075c83f84a522451d5691b91b08ea31d441ea86988ea7141478c47518d12127c7a5868282433f647e386c902411c8e2ef87228e9b09d409280128e47018c0eb874d1fae052c39141218bba127c05781210b891d3e03186a1254200ca3a6c01306d6075c7e382691fca48123a3c6cf0e8b018c793459b8b3640223a1c16f0e8103be7e9918101dd10ee41181c888630b3c2f580a50e8610c421d8f868e87018c929803307aa49523a0c0631f723f5c16786a08e7308840f9824e8e6f3b442b3473580c6052c8a643c782060f1a355c11102f118f68108c0e890f0cbc31e42578d161a0206bc5db200503563558ce481a70294346831a818b0ff4171406786d624a2032c14f23fe1532031c06700ca121c0314069873635aa031c0d501a6035c35280c506ba019c031806911ce223c34b8ba517ae35c2034c0d300ca018c1db83b3076a22544448855037e07040348141212a095a069c8eb076a22b2034c0d501ae1a94069840f018a0d7403480650e6a239c46f888f0d2e2e9466e8db90aae370239ac06907fa0ed4452889b0d2e4a049668dca89930acc5db4487890e49fc8e884c88e6717847df47318bc218d2397c2150d923f62396c6ab19c51c8e36686a105b20f7a38cc05524290f761698fe507ba1b2c1b882331dbe3ef2388c6d122ed0f5e36783d725b115c619e85708e1b1b9484f42778bd2153a0f3c2771539078664b8c3503ce078460e44d58aae35d400684d4835301f40418c2a8163012413080b102b622748f786e503511c2e0669005081919a634a8668888b1d043d484448dc3020403e808318b116961a8834f131910962d285e10a9d018621280608d83488493046b38aae15546db46ab8d56157c2aa8dc68d5737242ab8dd280c301842778ea48d470da41d641a9875a0da414540b184c22274024927704c2)) (q (ReplayFast.packedGroup 6 0x39044f68b0903421fbe72983ae8f5305c45cd818d0fde1ea472987269b6f445c837485f8b2e217a6d7c02900320a2a56ec49b244d16ce1b88c4282c316cc2338160954b20144238aa49283106c49fc4130d5a386c8a247cd95ba24fc4a047b18f621f326ccc5e504923c1a658c74505b102862f580a1196102763448e010cfe3d8c04e8062874b0e9433f4d8f814a1a242f583c70ed6034c7da8205059a0b447b6811306ba423485f84da9b032b0c1a889848ea7353436487529aeb177c7f8856e9ae312742248649244d303e28c8e44965b1a543e18b2d181e211a6b7c52521b535ae5cd848a8047499c011917d00bd357606f87a723f90b66873900f05b200ca6a6c49f0c751d4e2f5849f042a3f1c0eb82f30ea52e6e018919a8eb717a40eb875b029a1c6406b482588fe46921bfc37f104924de15989368ecb08ec58b412185a62e5a05cc49f01721d94364812093731a44160900e8b032de42c087f686ef0fbc1f589b884e70ddc139437f86fe2fba2a2c4430a89109e34b842696670b046a64b2f8c861fec403918516f129ce5048a7322362b4a552d1710aa639a24b8c94512da446c4ad464b8d2e283a139c64b04e518c680286308ea319245cd43cd87c60f322fcc3ef0bf111d636d84748e9f2ccc4b84067a00a019a218c089086115be552874e82431d440904239822615ba0e3c5d30471023e1a6808e805f00bc09c81c68a1f148c37381710a1e0bc40d684670f512ca613d8a7c954b021c04585c4953f2a7c55240f981f20cd24dfcb2f20362ca24dec3eb137d15b64de9009118210bc2b64d5982e206f26a7ca5f0b9e2902241c47f090535262448c028e571cac2c84d3f8bae12e2150c1c3037e088c0bf40f9a0c20a8407c4d378bb2170a588c58d1c912b9e0448b110df22b9a670c0c72459337604280c3205533564fc85cd13e90a66023829899833cac7098316997724747b64cada4360e4264fc9590a16252a64bc3ef17dd32569628c948ab7156c8414c95a6ba1a0a519cf0320a5264e1f183ef1325217e84088c110be4022513c27917dd270651a8a2d146628c44e08a2694770a9c44e92f693c7278c51d4b858f4e134a3d7c44322ed01be037838b05021eba14cced9053239ea5c0c34b170110ee1068b84852b10ec14a469395321a4c2974b578dca16ac62b41cd8db61b645ab401386d6004c7f281f9039931e6741925b0b8520fe5b680890e8a20fc0194c57827a05440198f0312dd310e75492a3126d30d67548415255130ae0a48e408cc3190c33043a58a0a0e92607c50715f50b1e16081c5058d302e24f83a49507110c8c18fd287e3075c54183f098134844696822f07b52ebe7db8b9787b24c64207485f8896217a0ccc199172e067c64f4199833206545d7427f84fe1c7222ac22308a9301e60381950316324a603cc9f030a32f2602c1a3032632f2338c64b0ce125be0a8896e9807451c8ab46718e8a19c40448b6c80d31a9c20f80688cbb32f41cd8d368cb3197432c4c0183ae177c29884a50b8d2ede29691ca8ca72d2c2e6865322ce2eda5a5d165169510fe366843e97ff421458849ad8b8e14144d64ba58192032c35246718d3a1d1433c8671019e2e925fecd4f083e36ba18ad30506292fee1fd83fd15d92fe62d785490dee1bb249fc5cd127d2fde3218bee97eb12144604bf3834a338c0c78bda834b064c0d28b9c97e32fc40cf818b17392fc665e818f175d2fbe36891a697af484479883da97a334fc6a786a91a91158e2b185dd19f200ca5dbc69716c92a7e17b8a9e974f2474246445f8db2117a5d2c64916da382c3524b9b893a3d8a5c9c6d10da62d225c8d1e10b852a562518f8a93f70c4c18d868b2525161e2bf8281050627ea2bec587035615f21a3c34701bd1ebe3d78a94970b43c45b641b18362410a5c0c6d3011d001e003868096db1a04341808b0e892d8e18383de96b32d6415982b717a52d665e182bf1ad92d1e5a3839b072e338a5a3cedb1ae5018632d8060864f0c9c197832d1b3127b6017801f02a90c0618089ec968739641754b3f857e0af415b8d58967b3b548414b35807200dc0014b2d8d2a0e8a21fc6cb087d2cae06e8df89633041428e4b0987160e340298dfe95f71fe440690b1243e385a51dca3b0bae266a57cc0d30ed60ccc9494aeb8d2a1a6c5924a85882a1ab2540ca810b9a2a124f3c441138514be29785cd0baa279a573c0850186033c1ae831695c71fe43e98a758c9e1af42a247bb8112021418c422b8f7608ac0194a7194e2173453a45a988b212322a7c5e10b522b8c242854e95c716a488281c3037e14a4122817e95bb17442ea897e835f06bc1c640f381e63ea240fc7af07150f1e06983c70ed508ae0e9822b0c491ede42e87b700bd01967d4814f103e019202cc05901a5270634981c884db09b43c5474387de0f8c4e04741a00a1d0a391d09d0e810fc684e872286b717ac1ad42db87e20b6a235c6d908d5215684088548edf17943b7466b8bbe3fe22b8c03b0cd5158e2ee8562898b00bc26241a980fe06a21e9c3d30ae113ae01784ea85ab00a416a43e18a560f82099c04102652b561b491f2825f066c09747eba10e1faa3e4d0870f9122963b58e4720a515b62b684a701b6214c45240f381e601924ebcb1b0b9a2c2a385c0cf0e1514be5a185d113ad06be366852f035d) (ReplayFast.packedGroup 6 0x1c3158bf887330ee456b41ad87722b7a0b4c3b9159901be27586e502d205447208f6f05020a0c13a812506d201bc355859f2132045c0d082910dea1bdc36785870bda10e40d68641086610f432490530732100c1de841287333dbc13a86510ffe1fc41b48e4105021aac0ba812507320ec42c784138ca21ffc3ec87f71bd22fbc20987050d721b642a2897a8763390409c8f6f0502188430f82350a0e123479580b100f2330410283b101924b6a275c16902a201bc3728e411ede0a04141827506d21aac2cf81170342161c09c8f030d8213ac3a3864120a619445f787f907c6206c31d89c088070ef44bf4399877a26044c1869b2472104c2c041698aee182c0b4827b07310a565518413126909ee36c8697165e207435682b9126d05a6037860b140e24f44a2858f047a15dc36881690d2e2c246eb827b052a2e543f983292132281422081e7131e1bd4607902d19e6180c201460b877215dc0b484b58da2114e1f5842a84fb0eec4a6406f82a21b9413e83691c8201bc01885ab08961bb437b896e84fb1b942d586ed0aee1bdc1b9827d07720e6436c869718862cbc15c922887330ef44b6427d8b561b9437686f706e609ec4d88f550a461e9485b844108a6112c236916d0c822fa43a29207105a054c83f81e684f715dc49e86d105361fcc13e8847073209ec50443998b1a48644aa429b87d62824507841b082617bc14d427d9ba625a213dc3bb129d082e36c86db14a5079e1f183eb140505a64aa83bb141d05460a8816903ce390c61589a9152e2a64105839883cf05a40a881e704f609f41ba83b91542082c56f85cd15990dd64948c3512b909f60a885b702d209ec0f3828706ae143c1ba834b0772358413e8adf04162b6a1bac375069e358413e8c3514b50dd68f48d4e84fb186430586171a6a358c6af82271e8d09ee0f3827b077229f461a8a7884f727fc61a89fc83cf079c13d85d108e243920b4c6e502a216dc37686f5096a05a413e83691c8606247b782e71c8209d41d7814521ea43c41ba8817135e082c53f437584fa0da41d583f706ae49cc3d0837506962d642109273108e48e43688bef0d6e190c1648eab0c262d921bac6d117ee16ca13ec27d0f5249cc40d92390da21c3c5f786430c960ee4021837515d1192e533837514d116ce52d8a53172229220b4c4b50dca05442db835702d20da47218f6f05ce390413a83af21ea16cc40b8c43135d16ce939881b108e192c5ac8bf7153d05a60b4876d138a26142d988d48edb49cc40d88470c960ee453e8dd714f1192e4ff8a8513f905a636881690eda1a5c6eb87f31b0224fa25ac6e502a216dc37686f70dea1b44615850f096a09f43d4923924e6211c32583b90696010c6f9883b17de0b043fd86410c8629cc0038abd15b60a7c55b47a99586261410588d48c972fbc3d48643141d09f6368827902d209f4325922a896b1b9461584b506e222244b883eb077249cc423895b13f125c653e8c4314f1256e4fb89ff243227f2444c1690eda2c244f38b948edb476453c44b5938a49cc42384b50eda0ee44fc476d896a0ee44fb89f31d7112d653e8a79203629ba1ccc399151e17544d543758eda12d213dc1e70b9a09ec13c8bb484f7335413d8a7082d305a459489fe82d309e413e8a1282a305a40a886e506ea0da414789c71c823dbc0a585498a563d02147c3690a920a3c1c7820d0feb47dc729904f075a03640bc454986d23dbc720814b02723c248fb4375927a1b441ba895b077a0ee41f687f51c0e25c21bacac30a920eec5038375141d15264a6895506eb17345fb41518dca16ac37686f706ea0da47208f6f02a2315c784826722bd0dd62bb837306ea256c1de83b9041625b21bac3750776310c5074375988625521b9c6cd06e60dd444485490f62054a4adc3bd0772256a4b4caa3129d24f649e83bd077225a249ec9510776282a418c3bd077224f20b4c27517763dbc41881e70aee0eec11e83bd04ea3dbc4f78a0f0d2e05a41fb83fb19e6280a5ddc2751ede2eea147c28f0d571aac8f7915d23ed1aae1d683ab26ea1aaa5ddc6d11062079c2bb89a521ca0eec1de85d10fe6206c4238a85141d2ed613e8a0689932eec2644b3f9296110c4a644c9967e13245da4bbb85720abc15e8bba906320c44a1827b12b5080e35582028e330dd493145e98bd2053438c854c9baf206c4238a849ba71fcc423881b150a0eec5518ad29b9726041dd8ac892fb25f42e78dca92fb25f456d4dcb95820eec4bd4dc98da2174c3d74db98da23eb2552c01b11121b348fb4a758ff22a921c2c6d11c1220ec1c287fb1c4e29d2010c021096910162028564987b1a5c83d47ed8fda211c8034b918b162a8a5c2c5ef07890dfe321837e96131fdc3fc8de910362a12215c6d90d2e1c3c2159070950b1a5c5424aa38db617bc84d91ac950b2a148a244879766355c69c8c3d090e35424b3c5db12cd09c6138831493db05647049177008609f455149678a4a2e42418c27d24951fd64b385cd12d11ea613e91cd0fea1ea21ccc5cd07311ea636891c68edb1a443b640af89b215040574751a2c6010a24ec4490ea2127418382cd17091e2e1688d748e4f36bc3d445a18d1a363c3b5833501f20f4c39343359fd2430c1b98334822b168408a87a90c6623ac41880f90636430c112878a83431b9c1b4838b0502))) (q (q (ReplayFast.packedGroup 6 0xebc1d5815502ea05b42c3852d08ce3c0c86090530c76102c2068e7b174d05b63738548822f3dbc07d805306d24184729904f20b609847848ff301b2037418b8117052206840b983a1225503ee37385231c0a217a010c1150042390c09e4021822a04f487186e506d2008472088451ede00c414d816d035619dc37686f50dee430421b8f03091a073465d891d01f60a9418b83ab207e3c5a0e6c115027a1b940108f6f053605b4871884506d239040d586ed1e06430437a81e0804304f4871805918562144372836911ce16dc37686f51c823dbc1738125028a0a6c14490f107563d0433b826707ee147c010843b068a001a010c357048207341388b4915222d2c0104271839a1b4c5af8eab20e21a5c332424188ca2d64523413d86d21b940378e41027a1fd47b7411596c204541478059066609042b990750b460e1c37a82710e4e1b6434b85a1066a0ddc1fb850b07450cce08a828f00b209042b9833304e20e1c34b92190bde211c425884d0fa61c5c3f881c906ee490c1ba85cd0b1646445b74377947a0ee455f427194c20ee45704115851e0164138857320ea1bdc6c586f5022909c614780590dca0ddc1208573066616dc1cc86ed0dea104c2c188550a4a007470282708827078c5c88374880708841ac43ad8dce1c62147c28f00b2438c2b941518dca05421ccc9b70b0621421c4c73f105d0dce36c8926851f01641b9828f070d0dce02c8240851f016414781e30712016455c837307721fcc6eb8ae086e701641cc428f851e01641b9858308e226da1b9c05907320dcc1dc850f15c20ccc34b92191c36488a1ccca0d0daa114c53043898b9a0dd21c3d15915c90dfe83392228483090456c4375a2862b1a1b9d14b14ed0cce56883b914a10a3e02c857284fb1b5450641e38da61b5456341e18a6212ec2ee8f470b8106b6324884082d31a2c25283a51ae9055e3689286810b213c75c405980b2021487186e502ae1bb437b8cf882af16dc042c059019e033401386e5010a0da48028157212a118420683ac82af4204013801900523dbc1448e4115ce05520a8c709096d02163728b5302a201646d780c3003239ec0668085004e021c0b4815704aa337441881e1057a078a0b4d08100b1054602c888d0776216202cc6e516a60162037c369051e390435582811edd01660b4806f02a23dbc13a8e4100a60da402c86e5035a390c4228135152e26a429887470d260e1c29741ad82d201bc0a88f6f05023904029836900b2172c37286a1035a09f42c390c11e06170482985ed12d611ac44b427d877a1f320d6c9a91142161c24d8a3282d301bc0a88f6f050239041b480590b962d5a037c06f00b205440b4827d035a09ec1dc8ada82d305a402c85cb02a21b942d7870d0dea149480482f1085a38ac09b8d6b216609c20b4c93d00df01642e6806f066605a413d837282030ea4080917486e70ee4564433380b2054413ec8a1125226a44ae8375161209d45ca80f98ed6034c22083331eda2172037c05900de03e423880590772160c4da40f98ba2173c2388583132901be2bb80590b9a17440a886e504fa1bb437a837f00de172c1b980f9071226c47aa844112fa2c245ca40f981f20984549828a87132a948fb802d0f610dfe418893b0776263a13ec0590b9a16ac037cdcb04f609f4503405982a21b94037805906d23904721884518563dbc1bf85b7071210dc1cc43b18a0e491a1cccf6f108a00c472081251c860da456a829b02da19dc246850704ea0e641d88b6716aa27a4321852107de2a0c91c8b39093a2da21d8c6d11886296c1d889e487332d046218b4486ff05440378059108a0da43728399086e3dbc6158e411c860e241bf8031024a1b4456a829b0cee12342838403070a294c4ee83b116b5100e3688a49169a27541d8c35107de404a1ccc5b700dd0dfe7b78845006239040928c2b1c860da43728ad5053605b4321827518860dfc1c289e107de372491c8b31093a2d721c2c911082e23221bfc27513b22fba14dc3690fde1a8a02cc05905362b6c1dc8a5a85370a6c505827b15bd0a6e1dc84b514bd0166372815100de16dc37686f505360e1402c85350da20dfc5748351052a2b4c08a872701f216849288ac1156e142c7ed437f8dca054403785b70dda1bd41bf829a870b01641bf853504f60e1408a872701f216849288ac5156237221c2c6d107320a562c5829486ff0ee402cc5350da20dfc5078a6907d61fcc1c285b31036110422181150e4e016451f437f8da20dfc5098dd70d2e25043f9437f8a6a0fac6e484b514820dfc52b81150e4e16821bfc3eb0db214841bf429b80de0544368829b0772100c564850f15a617bc36d83b108e226ea1d8d20b1d561d441fd83b1156d100e14d840304f605a2201c06f053605441dc850f080617bc13d8ad688071b942db86ed0dee1bd4235840308e226f2201c6d90c861b445f791771d5609d422083f701f2258c2a3429b80de1b442018a13140e283c6eb850f05361fca201c06f0da2100c2878a4d08a62922201c6e500de16dc37686f502a21b44201841314d2082c2f783eb0e1e3aac905876907ee0fec3488a6724f228c2209c06f080605441f584131b722932209c3eb0dbe1b442f78db9082628d41d88a6b2415104e1f5925c88071b44529845314ad0ec637285b70dda1bd41698abd0a4a) (ReplayFast.packedGroup 6 0x9ac1c781b31b5902c688c82a3057e0b1c15c847b1b6a02c415382a908f2007413580c9091239ec2428dbd030209941da83b91b5a3b64759838f195233645598aad155e043407c846a858f02c46b08479082a359a15fcbd3057222745dc42a3857e0af488c889d1ac109961328bdf057e0af46d882a31ad109960588d69057244646d8426182ba1c541bd425f80422c0c1da8a44842300841da8a6c84031a5c34a8a668023155c76380110e35058e1768490807300e4074c0e91d5e3ca2085c7ab0e79040633d8df681f31384868855f0ee21d22008c7ad0e7e1174008816281a70ee401083b512c9023636e87030f861a44085895680bf191405290190a0e040202ec43900be0b94046801700ba0ed4130826512523be43cc880904be2572046c43d00be0b9421c80d300ba10f4046849f0d121bc420082c70d221cbc34185ed058238e475d911c811b01741da826080bb017c01080f9159609e4169805f0042275c1a78439087a0b9406982110de22de4321805d0ff20804515881b011a1a2424f88230d610b4e0108b070b9a2c5a134c6e506d23dbc7208e4300a61d1c29587f484cb29742e68a4a84c328b42e68a2884232bb42e68af081e3029426c80f1093e1a3410a86630d061b2436586c3059a1a6421b880b13f505ce0eb82d307b9017e02f8cd500420ed454040f183aa14cc34c40d38ea6005a02fc4390b9610f467c805f01a6075c7fd8173107a1b941b883c707be2e6c88b82690862122a069c0f100be172c21c843d19f2029406982751736445c108803300ae1364829848f0ca600845658b3d1455084621c843d0b96034c13a80f104c6098413290a504220d249b18e730ca6470456589d706f228aa069cc9d0d1a034a078c05f01e1034e6c783c70ed6034c41e81ab26c61e441e585bf0dd22be2078c0f106830ecc1a0417383ae20f41e38173173609a43d140f18b9a0ed4033c3b3140d017e02f806701e217341da8a4681e30ed452c406780be10e421e85cb19f2111403386ef0de2113c4948a1508a6173451683670dba0ec452e86450d2a1f0c1d7884705821fe41a9876b0a7203c2229c439087a172c67c844500ce113c50a892900be1a3451486dd07622cb4525444f876a017a1d8c0a524821a346c782c705060a04348883e80bf10e421e85cb19f211144eb80f900be2b2a07cca190b9a287202fc439087a172c67c844506a2017c07c8a2a80bf02946c7849f09b209d402f84410761111605292410dca3dbc1b482811016161c24d905281f310e421e86450f061944327827501f110f621e8021142110f61da88a086731a2c18d8f33013e1e2a10fc6450de21f5c35d821e804710f419c8022887b034c23790a4858f1b7437884010e06211c3cb911d058e3ad221cc02113320ed44d4406f8dca210c84c85b700dd10de2f5805f0efa17021eec3dd1f7100be0b7836b03a60bbc5b1802e88671bdc37a809b25fe330a209cba50b0a245a050c68d0f4e02843db440d8d163eec16986cb000d04860908fbb068a1d0208dca6514b2294408d921914c1046e42687f114ca294452c811b081a267208dc84d0fe2211c3ac85ef07de174458892690476254c2c58623148e141c2858a3d0d1a046c22785e7024a46e2206ca6514b229442f7840b147a232c2c6858b12a611c4523440b94b229448f48a47081a102c532440d881a1f446f485651d720a7c34883f724f228ba206c0a50b161734433844109b1102e2f78a6323d228dc5238847109a14842c585cd0fa61fc42a1440586d62e5a0d0c36b0341035606a872c8807154c28487b30fbe164a0f1c6d103c50fce1d285c08797152c08384d6875f0f2c3ce884f119e087a1d6c125046a12ca1d5c6970dba37a43f39145072e19821d3c14923fe2fe21d1c6d1069e0fb405e8eab20261e8430a8420835f053c0d742918bca3df42fd82910c690e862d18d588733008420443878d3616021bdc965076a25120bcc1790f6a05da1bbca090766286a1bacbe10aaa2e821accd7f0aaa33220d1c0f7236d031e11a81810042068c0ca80c71cf6011c60383591955031e0c580210302031c07f837506b21a9a1bac1810042062c0d1819519c63cbc65543598b3e05f60be817b018e3d8216fc01705bd0cd6010837a82b31b440ac92390e1e110413a880911490bce4dc8df285931afc59982c8813b177c344849f1a9a3f1c17986c90c4e0272199c6d507e61c3a020c5210db217342f7858b0aca10144008847109221343e987db0fe22dbc2b08621008220bc22d844485cf1b4c8df42a5854a38747e2404f809e0c4414442a589be12ac4d9429b8c52102470c828a852312f425f428f8d66336c2a98cd684e31ce492640d58be20352120c2cd063107861878356839b133431f41ab81ba3b8a0d0cb97066e44920c4c2090806081a0bac35901b20e9a0b9d24907b505b63848dee82ab24ec2ea894c822f1b443698a46822b17545a840c38b4a268a00ac6f7002a081c11092c6810f13e435240598da227b2010c021022a0164043870b1fe9021e08a90e300420344066860700b21c2c06780c30116021c85c89630b910166010805911a20ee445141158042016443783bd114503ee7408e73062d0086010811501f62b540188845031103ee08a80210dce42647208f6f00a61bdc37a909506d21bac07d8117075a)) (q (ReplayFast.packedGroup 6 0x1e40128a151ae60df46a580c318da4d8c1ab885305ca41b480e40c3861a477c6b382e5036215c2058c0eb064239bc7bc8ce31e2a347a047c035011d01860a0835702ea4244384830f063d016e9b18f2e804b00d401d80b100f200d401d80251db2144407f80471cf6050402d8d731a96338c157820f1ace40d4186847b090a3bf46ca8c6d1b8e370c6ea832701020394030405b81fe00ec20b8d390ad611ec77e8d510cb6355a012c3bd00f200d401d80c3082e009409a80e11cde050420b80e1253a016c0818bc3057a03e46ad4103855e0adc5dc80f99eda18cc0f0862c80b7105c070810300b60abc15b8bb9175a0c3477e80f91719016e20b80e102060ed41de8d871786340466580ed00b601fc10b8e7f1d223bf41988d8c81f3085c03f83b5077a0cb415b8beb17462f94272810f01ce3242070cd39056e2eca061cd73056e2f6a03cc035224a3834718805300f2491418040799c6238340298035221e0dac01d80791b5635b41cb832d018636b41ff8ed91cde493c1108bd319b2063c3b980ed01c636f47888c62818700d401d8e3101632d64047ced91b5901e601a803b00f2038471884151b5a107c6b98ed91cde041407b82b306422f6c5a38ce317e631b478989470b22087471481090e36017450e8e7d06e60a7203cc035221e0714718812506d600ec03c82b3082a36b420f841b16fe39bc9278271168e38a44c88a190baa418a03cc035007610546b94035881200d4718803b1c763834053807916b208040d9870b23423cec0588e31026a0dac4538e0d00a60ed457580c3011e359407c8cb1164d03e61a886970eca350a047c36b114e0ed40618aeb1c52383413a808f0c6206b458f8b2304f62c9a061c9cd0d2e272a047c08f16022c2c5c08a8a811f0d4434b8b7d1512023c57f4079881200d41b5870b1c62080409a8e3b018601e40d3822f221a383402990e1068a029c07c8dc104fe1d141e440f9818643841a28201081200d471881a701f2102401a836b0e1638c410081351c76030c03c81a7045e443470680530a5643841a2833d007609fc3a2900f073e1d1c20f80ab0af6121a061c03508120dac10088a71c5238ec70680a71c62049401d8211172e0f7c1a281c5022e030c31881ad03d6098413f811083d709fc6e040c3881200d41b5821107be07145cb83450402229c7188e291c763834053812500a60f048d0803b166e0a2412c826704ca22a453f811704fe403c4af931f079211a43798761018635b46d892e51b69030e20f81eb0185098620f826084cb36346d38dc102221cdc646426193222864115c5d50be508961cd8736842338ec20480351c1a46843cf80a71e7609846f8827e840338ec20480351c1a029c718805306d6468401d8e7b04e23cc40ae8b59128e256479d89550d2e04466c6839b19e9029e1e181a0806b029c01a91a107ee00ec79d811101fa05dc34b91451aae212c38b841f0d5905de50783b31441044605883b902221a5c1da8aae822345ac7e140fda2d6284a058c201066e4402053c035081238ec8d083f7007603f41128ed9081e0d1419b80b11cf6029c1158275022218cc5b590950e12153c24486c30dae17647de84290c6a17b40bb820107721d42100cd8d056637020bbc1e312be05dc5008a13141e4a9c5064177a2d608047558383196504468d0803501fa029c112840f066e02c4204822b1db2075c14d40a7806a38ec8d080fd044a103c19b80b11cf60d140678409014e0a1c17587130156431c12482650c4902c6022804906260bac053c25d0772084201ac409007602c419e8345066e2d6401a9093022205dc053801b0542402c84a86f50c6609ac12e80170d020a1c36582eb22060f7a135c09f062d029e0588337014e102419e803501b20444145822b86262a7478f86ed09261b1c69640a7881202c419e833700762d6401a811102ee424c06783451c760a1412e82eb014e02ac0ff824904560996873801682ef05dc132828516860972132c28b06263c7c10c4111807602c419b8b59212600d419e80d922ae402c37a88350162036401d833716b2424c8ab900b0dea0cf41a28111038605dc5b69095006a102471d8285002e097459b82ea82ef014c026831304d500d605880d9003a00b4132818102ee00d40ae82ab02a50996016801d007602c419b8b59068a0cf406c82a307661c54153915720161bd45b6916b04ca288a153c02d007602c419b8b59068a03642048e3b23420fdc15382a105521bb436182d5144209d41438a1f0cc63aa41c38b26854700b401d80b1066e2d641a2833d01b2102471d91a107ee251415182a705420aa437686c305aa283c13a8a0d1d52284a155c031005200740f98624855300c4014801d01b21c2431281f30c650a9e018802d0052007419b8345067a0364204900b212a1bd43198b6d0c4a005c8818316854700b400e915720161bd45b68a130086099634a82619b8203e620f8d568163103c87082250382098201dc479223202c46f0889d04ca0df48928a151ace45cc15189f1076e36b44a1803b212e2f6c4c680f90e263b64155838f17ce03647c142a3953a0c7a132c89d223202c46f0826522e6097478682a71baa198c13fc20114d509960588a1504ca0a9a135c2eb04b909966f0920284bb27bc1d989f0807700ec6ca825d1b5645cc13f8ee881f3) (ReplayFast.packedGroup 6 0x1c2431c822d03ae3df423081bb1732072401d421187a201fc03e8081184206a46fa910b183e30cc32d84731851077610885170ede1c241ad81dc84231c2417c8dfa841f020c03e8081117e24cc49881b11fda3f8a100c8b30dba0f3a0f8c8d9076a224a0eec0c3039301f4040885b10c63ebc3cc87850aba21b20d7c3bb10c906b60618868831f41e47f1416b8ba2173c43d41638f8e06b20a9c08300fa02047ea84968277177c19c89731ae902fe2928c0103ae02fc2f487a281cf145c2f140c380420604061409581ce12b40b18094809b053409d804d02a604de760831a804f057c01385970042148c37190990dee1e942368324804f270c2ed87a5004e112c840862b0246009c3458e2d1eaa0b4433186850946104a013c1370896148c17887eb1c5a165c013415580661e8c97c41379c5a165c7aa802108da08cc09b816b165605520b5c44b0b2e11b4119813702d638b47aa8021035e02240c741af8b2e08cc2258e2d1eaa00840a382cf031f38ec567857482d7148c1788e2d1eaa00843d286f90f760c5475b83d3067a1044167816b006504de2cd81370896148c84086e30915055e71d891682ab395c7d88d210f1e0c4a0a9c0331d9a054a09ec643144d04ce239891a82433f4c35e81dc805b00b400d864d0fc5012618d80490929044650f89c9150e2c142ea837e81fb0eac88f40ef8da209f2070c53d026616543f0873c81a70ef41da8978815f148c192408d8a1628e202dc0e103ea093a013c5251c9e15b2009c02f004e02bc7b7894701a6016c046895300261b4407789570c8a05643798943002e1e7477c894881df009c0578f6f128e034c02d8951011a03144a98d8f12861b741fe83a2815f034c0468953002609d491c895717de38243208441015d034e02d8027011a21640d7805c80b70314069808d12a6009c384835b1292255c747805f07f6250c02d82e881a702340138689212102364a9894b011a254407780d301fa2552069c01312a62cfc3888954811b004c4a986d1129602344ab85cf10761fec01380d3129e38d48f2894c81a7004c4a986d11296173c41d87fb035a1f6401382b101e62532046c0c51296004c4a980d312a2055c64f881b011a37944a1408d802603144a986d1035a1f640ab8847004e21642c386490222251c1fe84a501190446013895325620da4910894d0562253a069c0272596254c009894b01de009c03280d3129903be01385d3129a169c9564027818a254c013815500261b44010894716a22552069cb3f00c1009e01380ef128e1b74009895301a603144aa8275223e1a5c7068de9134d034e00989530da2034a077c01312a61b447b7827501a74c0c4aa40278b5624ec2eb8fab1295004e009894d031e0fbc53d893a8027063c4a9885907de0fb41f1893b128625240b7836b01a6253c06280ef0bd61a3402f802712ae19c4090801305021b02077c53507da0f8c4a480d3129e167c06280ef12a2250c1f7893b031e1bc44a9894b167e327c0f883a91036255c0e486910e8103be4a189530e1205b44218955167e03bc4a340d392a604444a5895501a60312088c55107da250c0c7816d12a2044409e894683e31fe4571874d0ca9063e1f5803a82bf26c437b909881fb16ac062864301fa1c2434b88c10882193c0af87f70a0e37a41a1873081fb12a40628951193e2304220839c818b02f40c78a12817b008451281f10042289407e8a5f0b6e02f452b80c513a62932062c3fd018a24441d687dc83e30edc4ac40fd804228941db80fd12b1038611080e0805f00848494027804e00ba0f5c68b048107762e9854483630fb47e0409d813a1d4a034c41700d106b62e78836833f401416b40fd81fa268c0c78a13107229342ea86d307de1c242da831f04ea20ec53291c914d1063e010916a81fb063c4ac83b701f9063e2f28175849205463849095029316d48718dd11a9218e207ec021144902f653286d10dc60e4c07e83b7212a25641d38a69149a017405e8a410f5e0f8c1f78a351c6e268a05ec0bd108e463447b869104fe17b439740bda12a0e4c07e86e3076e25641d3805d149a299445780bd13fe052419489a28293229c2c386cb08922b72088c3fd018a244411a918f2621043e1fd82c880df1c240a8806e82132b6c56f802115563774424880715b2109c5054103876e00ea07fc5ab118103e607c8021143a0ecc50540f980420ed41dc8aaa81cb008407240ef972a1fdc6f48ddc81cb2bc41da8a2c81c307d413640d38886190c5ca8a7501dd030e1de909280bf1a542f5868d00bd02c62218060811f00841de8a1880f300841de8a1680c31b447048837105a09d43ec908e809b013408981f902a5016e161821e8077034c4a2403586aa3afc3c8402580f200d401d8025142a35cc0618bdb00b639bc0588bf31b560184047405b80f2009450a803501862f6c01d8d4b033e023c0a089471b5a016c5a340c380f2009450a803500763b642888d4b168e031c4a38141011f00d401d8079004a28546b980c317b63b64288808f168e338c4c88947026a03849b181dc81c3347c8368f2d10423652061c035007601e40128a151ae6030c6d580b11b59030e03c8025142a049401a803b0692030c11a8e6f1ef22d1c6718d1f0e8626444a38e7f0842052470787a114321c843ac85d50b2207c2061c0350076)))) (q (q (q (ReplayFast.packedGroup 6 0x39e2798ce11e2d0386720813904d103062ef807b02e61c8c26292af0bda055429891d101060204060890711b61b741fe914881833ecc0a987c122b623a2059c5df0022027c0528083010224b405980c102e61c8c957892b0b721a547f191d11012238c425918c818301fc04080e5016f3f743ce884f20360f42059c07b00fe020c5ba85c70b8a14cc29285310bda01740aa83cd01c9004603f80830102004437a80b303ae07440ea80c1016e24ac49680e51fc641e47ee40b783a2075406081d7014a00d402580b711f5030604d809f0ce219fc34282d100c635d205bc1f503f201fc0408fdd0f321e6c3ce87c50fe2213c14f80b71f66248c0139139122a17b412d88f710e60e8447640b783aa026c04f80a500f600d447f867109ce0b3434240b5a39e0f42059c0a5016601460288085806a46ac2de807f0102075c2df804b11f645b47ee83fb12461e7404240b3816600442de809f0b7e35d43748e04816701ec00880b30b7a027c25280b5153a35d433184a30b0902d60fa81fb013e0b4433e80331bda047c8cc40b3814a020c0408051006a173c0eb804b127223ec1f1805ba28224ca028c07f01060204495892d1fc620543ce8fdd03ae0392025c07f010601f404084970f821e540a980399fba23e201ac07f0106020448489071fc620543ce81d71fba23c2008c1f903f61bec18880110b5601741c883808023402402e831f0701002e0ef80ad001202cc03f80830102182438485e500224244005830b006a342c0fc81f5194e34f42d88da10c7e065c01c823f17961d8c240873b052e367201ad2cb0e1232748d59091061601fc04084c5006a16e42de92bd0bfe17ec2308cb51a12020403f8d070b623fac34e8d0f1a26155c5a5891911fe247c29e8537038d00d638492cb0bca327401a81f500a100d62f2870911a5002e38492cb193a020c03e8081001613b437091ab0c02075c2df85bd0b3a241462e921d1822157c48c88f31246247c1f183fb0cd21a5410f400b8b6200d4041807d21220c24620830518c21c242f2807b1906002c64286390c6a090c3e5847318ee154c0258c4b06761de2025c08300fa31dc05680b7016602d41568f8f0181002e03e8083006a06a49659091061231041828c61045a012c634800b18ee016c20c8c3b049618bc0318c81190e1aa4062405b810601f415d847b1715002e0d4807d0106320c0058c4b067644f40e988cd035202b405b80b3016a01ec041807d03e6138c0018c19030e1352005c08300fa0ab400588cc809716ec19e8eb707aa1b944fd400b835208b4006800b010601f4125806325c2321a01ad2cb21220c241828709193a1794005807f00fa46ac01a8c23040a307461482430496012c89e8c1f055a016c03192bd18664b94613405ba5961c2464e85e500a344a48d785311a6d012e12582430bca1c241658165102244a201ac1d725961c2464e91ab0bca44f42df85bd22161674482921d00963de431c85a70069012e9658709193a46ac2ce910b227a118c01ad1ab00fa0f4400d8035009618f460d404b80fa15542af85b118f500d648c88f311fe242c22185d30ecd006e6278c8f0cb631f2008c0112122179438485b100b6006c90b80e7006a01440fa863e806b179490b8605010601f404082090006092c02580e118b22e2c83080350336312c63082b510ad039e38485bd09050386041807d0102320c62d85bd085e19d48d786348037006c02d83d10b620044720909106fa179430481df00fa02040738209040e000c12492110266038462d86751c3e442c8d58c4d191a196c63d40e180fa02040708c55182a19d470f81871892215c149886081c306740704133810601f46398c831832061c07040e9815a002403e8081170e316c0978c5481cf16c40ef80ad001201fc040925f01d207d4073890d1932343c683812f175103a62d885e51ba201ec80892ef003e15fa073c0ad001201fc041813280b716c400890910bca1c240ef80ad001201fc041851701ce13ec94c876f0496016c07481f5098e3cac099cd2b1756326c0978d2481d3081c2de84d280b71a2434e808300fa130c267804b19063204643800317163184354819b1311004600d90910e12016c2d8801101d2039c26181f30351016e02d801a81d317940fe81cc80b705042f287090b620a64008851701ce199c2468eb1052204ca008c7090b62210c2f281410532052c848860903be016c00881f301d218e202dc219105100460568001016e02cc03f807d0102081461081a9185e2e0c7378675181a46ac0c880111851006e2f2870900fe01f404085b103ba42441c0801b1ba21dbc31a86670496016c39c8eb1184206a42dc8675257a481c7f5919c80b717942d88dd104961c2433386350ede06b413b805b240a081c00f8045091a17ec7b5405b80fa016c00185bd010601f46418c8118e614ec25888fc835b16c42f2808300fa485c82c85bd0006320c29d8fe710d2061c60c81191efa118200dd09103ba1794384851b0a2a006c12182490c5e06ec0d68483084906b6848838103ba006c12482f9035e174c0d641bb80fe01f404087391d6230840d482110cea3e8a00dc51b0b621794384860903be18e4855801b03f21224074c5bd000202cc041807d190630ec0748b8a8037179438485b10c72146c8558f9524be404400d85bd0bca) (ReplayFast.packedGroup 6 0xd4023828d00fe348c00885ef00c5011e1468df500fe011c32d86ff19fd011e146807f0dfe346201acd331a06196c693402d801e000c03f807d010219d433e802d186234cc2798d310eaa345c35488fb0bbe21c41e786db124500b6016800309e60842016c00f0cfa19d4001807f00fa00b4616803b006a1d5468a841f19fa03dc0fe929b000a1bac13b8d2f069e0bda01dc003004500b6007867d0006008c01a85df005900d62f785df10e2248a016c60d0c22142c0168215116d00b603e808103621dfc3c08de90e5e21c43f689be801f003c040807f1a2613b400184f306ae343468286a9118a0d2c062402380fe01f404080e5117a3f743cc8785036224b2007c07f01023444276800f09e63434348807f0102007c30886eb1a1d003e34884ed000601fc040800f0ce64a6c67d801f0c2a13cc686401f80fe02040728ca3002b1b641e8400f89fe1a44276807f0102003c68680110c2a33ec07b929b098e02ac00f84a6802301fc041808101ca24ac7ee90790cd9000e008807b00fe01f404085df0006075c33581730352081461082cf05960054262802d2116277c07f807b03ae06a403f808100fa308416782cb002a3e8c2ef82050cd6008c835402d8f7204fc2508e0a8047177c0eb92af0dc621c429586cf240e180c1b587b9233900562ef81d7040a19ac035849909361ee439a8015004641ac11387890fca1b8c722802d217d008e2ef81d7040a19ac7f885c3203e1b3418d878d07b5005601380b28007177c008807b00061a3400a8027089a149405988c31f9a075401981370312053c01180c30075008e01080c30766218200ac0030d1a004401a802303a203ec00a868d00f6020c03e8081093e13640708d8f211a31646348de1206a120450a8c4b18c20ad45c54023a482177c03d883d040e06a41e381410936014200ac07b00461a340e880fb002a126c2c34015810601f46348015190d00d602e80030022078c01a81d103aa011c03d808300fa020424f80f118b20cfc16880a0808f000c0218011008d010e03f808111f20d94021404780f6008c346803503a203ec041807d0102011c63886951562016a023c0830102001c7f188090e1e017c46f40358bbe01fc03e80810352308424f910b24ae30cc61280158dfe1bf400a8695000d005603f8081079e23e2001c04d0bbe004403f807d0102015400182051842495c6128007026606a403f807d0096142c2518b191859000e02680550022020c03e808103a2011c62c8e8118d2000c01a804b000f0fec47d40038106013402a8047002201f40e8808118b23a04634841718763de400380030029015602e807f0102039412f83e31fba1b4c7a140478b7a005404240038b7a01ec03e80830102004462c82cd09ce177c54a832b0d1607540e881df1986000c219874f258e2e2c0238c7300ae19c41d24047815a0024041807d025e167c6414015800e14ac371868b03aa01342ef801103be01ec03e9139094a00541f081eb059a13a4245931f01ce000c2d180e8802b001c89c84a50bbe2a54008868b03aa013403d80c90182039c168867d00660f2400a8189012e0cd200ad1390792129403d81d50066052c19a4007800e226c06580c90bbe0cac34581d5009a004403d80b520a2129406080e705a200cc00a8f79008e015409d8107023d005625280110bbe0cac6618433002a48bc98f811fa58a1bac24640e786320c5c028818881831a2c2ef874f027e35d409b85850cc502d600881d10d1603ec2ef807b010601f404085bf18b231a464282d10d42018c05a8203027e1d3a05ac08300fa30642af855518ee11dc641406387f623ca003c01103a21a2c07d85df0656013400386cd0b7e01f4041808118b2418403e808318d24704375931717f62bbc2c58c82800f01ec00885df000e007c3458063027e02d406082570cfe0b34251874e81831a2c03e808107a2030418c8317192a180462f905b0cb63112060c3d10bbe020c03e82cd0cfa1d3c2e085011f1e418462540b58d16020c03e8081016a316433c83f2816b1a2c251910b0b0a0c5a003c68b03aa19c405a8033026e0b4491b8006816b1a2c0ea8671006205a2031c68b03aa074402685df002201ec12a820900c6407c4b98051050215bc41f84a51359018e345831b03d60d72028c587203d01362ef801100f6009c29288c3016607440ea805100c6414425284a3016a095491f804c816b149401388c300c641442ef832b0d1602cc0ea80c9016a15340c48433026e200a05ac68b0bbe05342b7867105a2001a026c68b04aa037c104814d009a19c491b40638d1602cc0ea81d10a4a177c44d85bd111e141412a86630412053441f405183a214942ef808300fa02040288c5909e244f444d8063111e14046258f8f07a102ce2ef820521de089c4b3409f82c63eca04dc34111c5004600880b3014a177c07380c10136027c03d807f010202d447d8fdd0f361e743f8884f053e248c01388710c06167c17f89150bda037c12d856910e623b40b88160816b004405980a50bbe039c060809f010605cc39189390bda02d2060c5df013e029403f80830102030408f81911a52343468e830706060cf4740925b18f2036c19c8f72832301fc040850b11e23f743ce884f027345141e8411f814a047c285813387f623c208fc07f0102343418184151a29)) (q (ReplayFast.packedGroup 6 0x1fc0408005000e3e943ab87951fba1d743e287610ba20fbc000808300fa125c0058903017223d2005c6d10de5001e001887500420ed443b400580021a2c00180050172001c480892510fe0fbc2eb86d100fe020c03e870f0de61f143b084b903de1104221812501ae097a002c0010d16001407280078e12262a002c001000e0012004c5d70fa9001e03f8081016d0016345800f131624b2000c00112720014000800700fe02047ee88fa800f020c04087991012001a000c0050006020c04080010012220c0c7800c801301fc04180811f4a1d743ab88090f2a3f8c01c4001800a020c04080091fc6205440988090ec21e743e3800b00020036001807f01023f7443c400b810602047f188150f3a01fc7ee80e502da23c2004c00500fe020405b88f8800b000c00280110016002444189071256175c2ec9197070201bc45583b511d10026001808301023f8c34a88151026202440687610f8e212c40d9213002a000471f887480030034004800100fe020c03e808107de175c69f82e7066645040f781ed046e111c0858130802b000c03f807d10f6240446d83ef0bb2465c871886500de08dc17c812703d1002e0b5801502a6002c43d40159106241c7d28fa11f65004600289391212000c0418081110a0fbc2eb805a801f1c24496400b810602041f78fa50eba1d84404800e800f44841e840058bba000c3469197000a14ac292800b002224ac48f85ef0db6001a008c05d010602047f186951012212c00883ef10fe159443e4011810602047f187e922821f54369890e800b005400285ed0bba1a348cb80030016001e041808100220b147f140058bba000c34691970b82170c0ec800b000e00540028011910624ac7d287571bd223dc00840078bba1a348cb800b002a001a008c02111d1002e001808301022214496893907de174402d40078bba170c0ec85c100061a348cb8005110624ac1f785d11f4a17bc3b0891f004e244c36986f2800b126c2ee868d00f6020c0408fe322921a5440683f710361fac05184510132136c6ae8507059646d435740038016000c002801700f600440708006802300840028003002e027403d801b00ba026c00888b1116e231436a83eb013d006e0eb8c010a4a02fc3ad85e905fe1892008c3ed010601f40408011003606c43c387c7092e3fdc463401b9fee235a008c07d01021e140d888ed0766235a003c36b07e1001601080050006020c03e80810812001c45a88d907fa364463488fb069e474c6d4400780060014204807f010601f40408fdd07f61e7468d8c69109e07d46a38007002a1c12003c07f01023f743ce884f0bda001c471829f22722382003c5ed00fe02047ee879d109e1e643c28007117a479c89c88ba800f0f8c03e8081083e0bea002c021000a17b4001807f00fa020400381f11fba0f3c3cc86dd0f0a06c4476400780fe020410088b4800b020400280070022008420488d907fa365a008c007010200141fd83991b2d001e00383d0801f19bc35a86f2800f0044007801b000e07e400281f50006020401084091a7632942048081032a007c2d18d950c26008a00fc861076a004a00dc00500fa0204008839918a500461fe802107f62362003c007003e01fc04085ef0db2328c4794007a58a0014007800703ea0e6437f80811a7613cc6c986150075001e03e80810c02196c62286ff1ce2314a002c00f000601f46fa8101233e001c16f80d903aa16fc41986e30dca05fc96283d1000a006c00886ff188e196c633401198e231fc60d855f15dd001600182df01ba0b8401884a70192020c04081f9000a32b46b789c500ba083c8a08042800f003c0018011000e19d433e875503ea467c6a2400780060404008802d001e467c03e8c6f191e322400386a906ae3192016c0110006040427980031bea01f4239801b07a10046001800f005a00d433e8101042a0f442df80230cfa24741eb86e30d2e004201ac035005a19f433a8003001e008c023923504de16fc36786e300221a5c1e840478006008c8cf807d0096013430a85bf00a21aa40238c3680a3008c03e8011000e1b8c2d18c3922a64b62026c07d009618446318c6d0d52001a025c07d0dfe31aa01ac02d0cfa19d40018101001e07ec0fc81f509e61bec0118755009600d43759103042a497a01ac1f503f200d4375804c806b01ec3088ca11a8200d40cd8187176232fc022925f023208a41098178809b354c5ea86a9000e07447408d4a809719d433e87550c2a184c025804d243a1bac5ea83e519da060c01a404d8b6e06f40108fde8097184c30a804b0b460e845ea84090832373a025c6130b3e2f5411e803590b60d3c439402d8cea000c080800f003e00d402581fb03ea13cc37d802d0c2a184c2cf8dda8097003c01a86e30006007c33e810100fa012c64586110c2a323461f85a322a616fc1eb404b801e00d403e8003003e19f4080804b009a30fa025c10100fa184c2cf8c8c806b01f4001801f0cea040401a8b710096141c0288c3f0c1e00442f79225117501460018675003e00d4025867d020201363df82151239012e080807d1916184430a8c8d187e011e0fb91a2806b000c00f8675020207ec0fa84f30df600b430a86130dd6376a016cd550c222742008c5ef1245003e001800f0202000c0078df500fe00b416f82e101ba00c482483d1258a) (ReplayFast.packedGroup 6 0x1446be846d1dee00f2028c1170e0a211c3fc865500a208ac523403d9b06362462884e11b0a2f1c256803721910006010840900562dac36380951c62014c38485d90df600345cb831d114e42540a481b30b6a00ec1e091a11e76001444e818104ea1824283847308fe145c10d862f25ea000c01280bd007a01cc040806d1af22efc6638d7d1892015427780e3043a0002036c003013a01ec6688d9b00da2f2204ecb89182a03ac08e4081851e491c528407b8006159c39b877b01021c7c2c84073800636cc6748d9f1af6089463a403d8c1200ac0c085b5004202545b5889d000a468479d84090782425401d8e3100a61c242ec86fb001a05240d986c708e6229c28b821b0c5e000c4e9895f022e009436b807b007a2f345f18bc525c62fb201ec003007a01cc39087df0b260a3c20d8eaa80f7000c201807b007a01cc38d87210eee1f7c2c9828f0aaa0d6460b856719a501ee001837517422f041cd8a1a8057008404a909500564ae42048e3b1c6240c42d8807b012f0dac138402b8042025484a802b012e026e04c817d1056066204bd2bb012d026632c9033180d025e2d8802517e63b6460240958e1216c418f4089931a27f44fa811513e102160bd92bb06de0e3a041c5c70b8613f483581b8807738c4288836b17ae39bc7ef803a81032e7c1cd8bbe80ff176c2a3407b82ba00aa037c06f02c901de2d685270eea051c21a406f81b238ca031c5d30e1e20ec3fe8e27024101662ee900503b2076c01984491e3a018c3d340398bda0c8a013c6dd007100665bb8e4d00f61bdc4d8844b08821c2403b80270dc601bc14383570a46230c4d291e900424a5c2368485099215f44f18019024609cc02c807d941a0ecc50f407b8dee26c43848077004e1b8c037828706ae47a429188c3134a008494b846d090a13242be80ef018a278c50a85ed0faa37a43838e390d2e2882037c6e30b32008403740778b32008437189d316ee01be057846d02bd01ae7f885c30a620552031c2cb01ba0dac55e81a11e3e0a0414182750d1a0c5c03183df0a0e130426591e913b60dac80280330a6217044478bb70c820e34092805d00d6000c4cd8c9714b101ae1b583df038a000c06281170bf22684955899c80c740141b5868d0bd602940b782ef00ee1edc2898519033e018c06f878f066e4292031c1cf26321e7c41e40299826079465b401980520062004c3ef0011018626f809480bf000c1df4035806a0b6202dc1c50bf1015e105907080ab33dc2af8553199501464e4899d052627aa026c1a102ad012e00192310025011e0018a148087000c1db80128083110497e403b9536443a01cc695101e21241af8920806b02240458f62805f000c017402b8006004a00cc089003200ac0678f59006a03340688606806b2e5c36586c70fc64c343e4402d8006294a000c0011171008e128815c803f1414835401b8036207c14087bc80370a0c8204007a34202ea002c4091c76029a001c3b50042000c06980030036008401180210006007c5908b250036274c002805d000e2a2c5c986430db200b458988ef006a27340ac85871ae22c9a01ac02100062c84592801b13a6001402e8643006a0e2c13a8bee806b006c01a8135028a077c002801f06da0dac2b1403583be0084001801f16422c9400d89d3000a01740038a8b1c620e341c8836f06da0a0c2b140058006008400d89d316162c9400f8b210a2e1dbc4e6816d0baa0014545402d8042274c585852100ba2c6c1c2858b024a1fb41b08826803f006c00f89d3000600845908b2516022c2c6e4802387c60fbc57b8e371399007e001802101a5000e010802300062bfc13d8afc8007008400d8023006a274c00f8003163a00e45b5805d005a10aa01cc69713a62c1400f86c70dc6229c58689c900820fbc58a816d0221000e01080350036274c00f827b160e00e436386c30dc6229c5878abb13961754194829510362c5c71f87091bde2bac5448b2304f2000a01cc035004209ec1a8801b13a62c1c00f85b716d61bb402e86f50dee00b43f980612026206c22085071c7e1344575849f1645008e0118035806a008413d83bd12e900d601083bd12ed008e010801b0952274c00f8035005a1fcc011842b01622c72016c01b004200b471b8abb04f60fbc4e440358042172c02e817512c100b61f1802115e609ec57a40238042375c583401f8da21b4c582401b877200845578ab304f62ab200ac6d3052900466db831a801f0cf4044879f10d5003618490f080171b74657400787da04f2002c3f50279000e1a682f306fd00060008003000a00844594005800600041da88868007001c03e8081004200140058235047608dc44f885700061d743c281b10189000e2da800707de0004001807f00fa003444c85d5025607bc44581251c62070c0de8409142a1c4c7c48c24801b17840a8400b800a001c1f7807f00fa002c7d281ed03d2227c2ea81251fce2262005c00707de01f4040875d0f0a002c13a82fc80170014040802111221d5c3ca83f911260ecc706888a800b00840028279076a2392002c34b0042001c1f7807d01020bd400280070f0e1d7c7d283ef00fe01f40f681e90baa04941da88e31fce2372002c021000a0ed44764005800e0d2c1f7807d01020bd43bf8de9082e04e2000c005000e0fbc2e88fa50ec2000400589328003))) (q (q (ReplayFast.packedGroup 6 0x36002859f0002060402580050032002c2c78007081200ac012900b07221bdc3238098800f001400c8003000238c42cf8025000e38dc009804b0b1e002e1db808e800f00142cf836b1c62000c00080070016004c604802280170014718800721323834029900506d61b8c001802b030204d400580c91c762e94202800d04c637c42a090f1101609fc1728dc517ba31c46e684af0e55002e7068001000600ac053800b221e449489a8df10d3a09fc5fe400b9c620014003859f200a0dac8d0800f00660f7a003c59f0dc6144423d8cee800b000c000800b1c7646842048e31000e00ec01280050a3a47a402780431c6e1a7c00f40078016102400080070e16000c01585890b6e16ac009804b00ba005498883b7008d00567068e3100a60dac00085df03ae01ac1ef8df1002d001600584091c62383471d800300760014009809720620572002c0030016031400084091c62009401d8e0d00a6001413a8007234238ec38589d31c6e04d479d801b04a6070423d80270da20052013ca51148e162c52c40158006013c02e8027002a0e7c3a2803514fe02241a7828f16f60234527402786d6420c3fd80268037002c00089d30812000c706827506d6036498c82c11be22ebc13f811b0ab6005602e800314aa297400a8a4a8017000c0158001001600dc4e9805d017a16dc00d803d01b2036c118822326c61a945a78bd1143a296452d841d01f900f6005817f1e9e49c200dc489006e16dc005803d18063f7c00d831f07161bdc36685c2807b00dc2db800b0002069c11181050542094c1b788a6803700dc4e98003022e141c00085b7017a01740058fdf221e419488681c3180603649b18ce102820514043803f00361a24346827f14fe41ea00dc9d30006045c000805d003629fc21d803c8037006c18b90e71cf100fe67084cb0982171201bc00b000600ac00992bb01360212014cbdd179e1aa45ec401f89120702005ca3b000600dc009802b007e01440058235007e000c01b801313a600ac0008589009e06f40928141017a015452d869700d24afc673400b8002000c01b801313a60174015800b003e013c023401f805600dc001801313a600fc00f802914860134028c5b719c501360158c930b1214f40df848519bd00a601580370006004c4e9800100ba00fc005801f1c622dcc3ee8a2907c611d200fc00b007e00ac65e8003006e004c4e98001028206d44758633004a41ac0278ce50bde02f4352801f0059002e01f802b197a331400180370026000450e8395001605044758633017a1a9452d801f8d2e333a005c001149e004c4e9825f0a421b740158b73198a38c41c68c9307220394366836d06de0f8c00585ed003e41a4667865714b5002e072801313a6097c5278ce50bee17d400585df0bba266c94e81a30051002e2e185c1038a4a740fa88030016304c66f832f02ce14f45ce81b719c500fe01f8003006e004c4e9802b00020df411a804d073601442c481bd024a050405e805514b61a5c03492bf1aed015602a89111129015611d8996809b000c50d8a1d00be28643c98389122100fe0008003006e004c4e9805d005600fc026803f00a3000c01b80130b6e2d1a01fc03f000600dc00989d300560004027865d0002000c01b801313a6013c1cd802b11d618cc8358ccd0aaa02f4352802d0d2e35da027ca1b143a162c50c403f800600dc009802b0002050484b88a704ea1b34363803f0b121bb40c681bd037e121437b824708f602f47a08bff0236006c21f806f01aa3aa4016403f8002000c01b801313a60174015803f009b011c50e403f800200ac00180370026050401f810d114e0dbc36681df06fa2d1c1cd865d036e2ef402681f503fe020a026cb35025a311a023c92f143500fe2db8caa806f000c01580010302012c01b818b030a064c1db8a1b12223ae4497808f108e17442e787f9132201e4079840b00c900de0c0802b006e031c65e8ed920660e4201bc02b16e600040c0804b00062fcc32c81a517e22e7411a82512116077c0f981fd209a32dc6098cb9006e038c038871b0e3a1d2c39480bd0396024c04883e7167500ce2048e31028a38dc0ed836b1c1a000437190750a561bd4702848b1e821d1c8608059009900ae010804707fa0fdc8928df11c1a09d4160800304fe288c2ad8a1e801b38c4706912504c64014887811300a600cc1b586e921810006384809500020fdc01591251c62014c006898a80570084023800180562dac36390950e1200042ec814903660e32000c02b000200fc5b59095258a1b142da89d30042025438485d90292013c454820d0542014c37d90f1224a3de42e1862f091a130c22b404fa12a1c242ec8149049a09140458021012a227400d832b0df6128434e81e106120d1a01fc00100562dac36388a70d8a16d40108095212a1c242ec8149048a093493285c70b823f7c31785fd037e063411c80df224a0b2c878403d84fe41ea000c02b004202545b586c7114e1b5c36185b513a642543848609000a102471d91a11e760f04718803b00a6176437d8149001a08d40d9924d038a000431a85bd0d0e17b4029800d024a2274001827f007a11042468f6b0062108c454804f05ca014402a803f1b7e36946788225191500fe1528b8f007e018202ac00319d636ec6d18225190d01466c28bc7054a362201ec89d04ea) (ReplayFast.packedGroup 5 0x43848e9f110235940198048804b000c50a8001234200640138005004a11ec01d40258012000c50a800103ce468400c802701f23ae4423802317a2187430d8b7f0fe5008e0008019004e03e42f780db019600bc11a8253004a001c02e858b124d00460048003018a285400091a101b60064013802f0186455c01480ed00ea1c943e78023037e004407c802b05c6001a008c0010032009c008803b8bfa0352011c001005e036c00c91570006285426e802702b63f7c96a8023000e15e400982e3049214342e980170bb2128c2e340118a0213d40d580010e1213ec31b847d0c6a1be42f2824f037e086400840338e123cac07a80451b3202a200cc021212a000400180c50032078c02e80030072006c5078033083610aa00dc00307660fac00d4039800601f201bc6430fe630f438888050a0e11042d48e68806b008412e40338d2e006402e86ad103620649398de903ce003c2039170806315642f78109143a0d8c4248ddc805b375420a8dc08057422c0a188ea8047176c00c8454802f09fc02b800f87d60fbc4c740098002000c00b80070042003c012800907660fac36a802300360312013c00300420dda012c5af0032050c4c388c30a5212141504023802e003c00080070b5e04a4001800100460ecc004c009131d008e00180211322175c8f48a16803f1a246054017802e0ecc001800107fa283c22f80c4802f000c010800114021b4c007800300420fac00a8017003710ac51040178a6a01742ea876f1321005600180c4800f000c010800680271f7407c400f800200ba006c0310f460b3c1ec400b80ee10b2004c021001200041f791e900322aa45568aa70da2175c0058109047617bc7178ab280172ab436887f3108e1c24557800b0e6617b48b88ab280172abc55686d10a0e30f455940098b5647a4005800102121c2400485ed0e62040c2ed8b6b0d8a2092004c8f71bd20ed450280ef0011002e00085ab23d2002c2e886dd07fa0fbc2ed801915a21b4475585ed201214942e1812500b5002e2e8823b0dba0ff41f791e70bde213400087f10c463aac3688ab515c9001e0338a18800b1b6436d802c8003008400180050016004c003800100320174015800d024a050400c8003022e03144c9842b0032045c5248a61144228c44cf80630dba0fa47558a3f007209fa006c0050006002c00980c520ea1bd4003800100320174015839104ea00345308a2114621b741f182dd24e6447c5f78a67108e1e54087400d8056000c00280c5072209d4000801900ba001c08b8ea9145e287c1f18b508017001c20480050032000c01580010302002c025858f001a4c4c128859f1a95)) (q (ReplayFast.packedGroup 4 0xd40088039158603140778d99001e004c6e485d9000e18d42a385ed0081003e34b800309f647a42f6800722e24bf4905853f0baa211c16d898e80130084004800b003200040018027002203e456180c50a16004c8f4805d1b7200e2005c0210002004400c80270006001406286970072190c00b8459001603e4018856521ba4bf4425850708821c5c24686ad001e2fd402e400f8022106c6dc400b8bb200040178b6b0d861b1438480110006031434b8019001600e4077800502920924007801b0c6a17b438092fd2416211c220807f000e0034974868d003e2bec4d0401b8002000c017870900320524124800f16d61b142838517104a003483d40178c861a5c5c283c501f2197c2f68709100e176440e91868023000c0bb400d8e12000401780030032172c4af82490291002e000802f01a2468400880170bb6002c00e800c802f00048d081ab00220374206869d000609fc0168019004e03bc062802f000e162c07c87091bde14546cc895f002e006c54640118356000c50a80012342036c00c80270022140c28284ff01aa3f7c96a85c88027000c50283b3142d00460018a152342036c06e80d100020064013800500221de427b80f9004622b2008c003018a285406d80010032009c008802502b619dc79092d50052004c7bf80068053) (ReplayFast.packedGroup 2 0x600042db802e80070014003847f0e121bb43628feb0a2e005400680070002001423f87090dda1b147f581e3001612243478003002200e45618036800f00142838019000200840018027002203e44e780c4800b002c00c80010042002438486ed0d8a1c240028003005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28787 : (runProg 6 (evenMask 217) (s28787,get4 s28787 0) p28787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h94 h96 h100 h109 h116 h124 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u100 Z2700 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2706 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2709 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2712 100) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28787 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z699 u94 94),(R Z5073 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 Z1566 63),Z6894,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2432⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4103 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z895,Z5212,Z895,Z895⟩,⟨(R u100 Z1857 100),Z7022,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z367 71),Z4527,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1103,(R Z5461 u120 120),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z7328,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z546,(R Z4863 u115 115),Z546,Z546⟩,⟨(R u28 Z1299 28),Z6713,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2238,Z7615,Z2238,Z2238⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z733 71),(R (R Z5097 u84 84) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6920,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R Z2477 u64 64)⟩,⟨⟨Z291,(R (R Z4166 u84 84) u114 114),Z291,Z291⟩,⟨Z954,Z5294,Z954,Z954⟩,⟨(R u109 Z1908 109),Z7077,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨(R u65 Z431 65),(R Z4610 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R (R Z5496 u114 114) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z7367,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355⟩,⟨⟨Z564,(R Z4917 u84 84),Z564,Z564⟩,⟨Z1381,Z6757,Z1381,Z1381⟩,⟨(R u100 Z2277 100),Z7674,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z785,(R (R Z5145 u84 84) u120 120),Z785,Z785⟩,⟨Z1712,Z6953,Z1712,Z1712⟩,Z2507⟩,⟨⟨(R u7 Z317 7),(R Z4235 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,(R Z5368 u115 115),Z1023,Z1023⟩,⟨Z1954,Z7198,Z1954,Z1954⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z478,Z4744,Z478,Z478⟩,⟨(R u71 Z1172 71),(R Z5769 u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z7439,Z2157,Z2157⟩,Z3424⟩,⟨⟨(R Z597 u92 92),Z4952,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1447,Z6811,Z1447,Z1447⟩,⟨(R (R u109 Z2342 109) u125 125),Z7729,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),(R (R (R Z5178 u84 84) u114 114) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u36 36),Z6986,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2635 u52 52)⟩,⟨⟨Z334,Z4335,Z334,Z334⟩,⟨Z1074,(R (R Z5403 u114 114) u115 115),Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z7258,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z514,(R Z4779 u115 115),Z514,Z514⟩,⟨Z1235,(R Z5839 u114 114),Z1235,Z1235⟩,⟨Z2210,Z7518,Z2210,Z2210⟩,Z3458⟩,⟨⟨Z653,(R Z5026 u120 120),Z653,Z653⟩,⟨(R Z1499 u125 125),Z6865,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2386 126),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z704 u94 94),(R Z5079 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6898,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2454⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4126 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5217 u115 115),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7028,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u126 Z2806 126)⟩,⟨⟨Z386,(R Z4543 u120 120),Z386,Z386⟩,⟨Z1109,Z5469,Z1109,Z1109⟩,⟨Z2038,Z7336,Z2038,Z2038⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z551,(R (R Z4895 u115 115) u120 120),Z551,Z551⟩,⟨Z1322,Z6723,Z1322,Z1322⟩,⟨Z2242,Z7626,Z2242,Z2242⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z742 71),(R Z5105 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z6925,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2485⟩,⟨⟨Z295,(R (R Z4172 u84 84) u115 115),Z295,Z295⟩,⟨(R (R Z968 u84 84) u115 115),Z5318,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1924,Z7124,Z1924,Z1924⟩,Z2888⟩,⟨⟨Z453,Z4658,Z453,Z453⟩,⟨(R u7 Z1143 7),Z5533,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z7383,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨Z574,Z4927,Z574,Z574⟩,⟨(R Z1388 u92 92),Z6767,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2281,Z7699,Z2281,Z2281⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z797,(R (R Z5152 u84 84) u115 115),Z797,Z797⟩,⟨(R u100 Z1739 100),Z6963,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z321 71),Z4275,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,(R Z5377 u115 115),Z1049,Z1049⟩,⟨Z1963,Z7220,Z1963,Z1963⟩,(R u121 Z2961 121)⟩,⟨⟨Z482,(R Z4754 u84 84),Z482,Z482⟩,⟨Z1182,(R (R Z5776 u114 114) u120 120),Z1182,Z1182⟩,⟨(R Z2185 u122 122),Z7456,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3430⟩,⟨⟨(R Z621 u45 45),(R Z4960 u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1464,Z6821,Z1464,Z1464⟩,⟨(R (R u109 Z2347 109) u125 125),Z7779,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R (R (R Z5184 u84 84) u115 115) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u115 115),Z7003,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z339 7),Z4355,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1078,(R (R Z5409 u115 115) u120 120),Z1078,Z1078⟩,⟨(R u7 Z1992 7),Z7269,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u124 (R u116 Z3102 116) 124)⟩,⟨⟨Z519,Z4792,Z519,Z519⟩,⟨(R u121 Z1265 121),(R Z5847 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,Z7542,Z2222,Z2222⟩,Z3495⟩,⟨⟨Z673,(R Z5039 u120 120),Z673,Z673⟩,⟨(R u62 Z1510 62),Z6878,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2393 126),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z713 7),(R Z5084 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u127 127),Z6905,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2459⟩,⟨⟨Z268,(R Z4131 u84 84),Z268,Z268⟩,⟨Z924,(R Z5271 u114 114),Z924,Z924⟩,⟨(R Z1893 u45 45),Z7038,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2825⟩,⟨⟨(R u65 Z415 65),(R Z4571 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1121,Z5477,Z1121,Z1121⟩,⟨(R Z2055 u36 36),Z7340,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3322⟩,⟨⟨Z555,(R Z4906 u84 84),Z555,Z555⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6731,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2264 u36 36),Z7654,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z749 71),(R (R Z5110 u84 84) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6929,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2495⟩,⟨⟨(R u7 Z306 7),Z4191,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z973,Z5323,Z973,Z973⟩,⟨Z1935,Z7167,Z1935,Z1935⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z464,(R Z4679 u114 114),Z464,Z464⟩,⟨(R u7 Z1149 7),(R Z5722 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7389,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3385⟩,⟨⟨Z581,Z4933,Z581,Z581⟩,⟨(R Z1392 u92 92),Z6788,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z7708,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3903 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z807 u96 96),(R (R Z5159 u84 84) u114 114),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1751 100),Z6970,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2582 u52 52) u54 54)⟩,⟨⟨(R u71 Z326 71),(R Z4292 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,(R Z5384 u114 114),Z1056,Z1056⟩,⟨Z1971,Z7230,Z1971,Z1971⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z486,(R Z4761 u84 84),Z486,Z486⟩,⟨(R u32 Z1200 32),(R Z5796 u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2189,Z7470,Z2189,Z2189⟩,Z3446⟩,⟨⟨(R u109 Z629 109),Z5008,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1472 u61 61),Z6832,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2364 62),Z7788,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3707⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4031 u115 115),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u65 Z856 65),Z5198,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1849 100),Z7008,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2746⟩,⟨⟨(R u7 Z343 7),Z4379,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1087,Z5424,Z1087,Z1087⟩,⟨(R u7 Z1997 7),Z7286,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3193 62)⟩,⟨⟨Z529,(R Z4796 u120 120),Z529,Z529⟩,⟨(R u121 Z1274 121),Z6097,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2228,Z7587,Z2228,Z2228⟩,Z3503⟩,⟨⟨Z678,(R Z5058 u84 84),Z678,Z678⟩,⟨(R u62 Z1518 62),Z6885,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u63 Z2409 63),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z720 7),(R Z5092 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1614 32),Z6911,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2467⟩,⟨⟨Z286,(R Z4151 u84 84),Z286,Z286⟩,⟨Z940,(R Z5279 u114 114),Z940,Z940⟩,⟨(R u109 Z1899 109),Z7056,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u63 Z2833 63)⟩,⟨⟨(R u65 Z424 65),(R Z4599 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1127 u94 94),Z5490,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2069 100),Z7363,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3341⟩,⟨⟨(R u28 Z560 28),(R Z4912 u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1347 28),Z6744,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u124 Z2271 124),Z7659,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,(R Z5139 u84 84),Z771,Z771⟩,⟨(R u65 Z1701 65),Z6937,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2503⟩,⟨⟨(R u7 Z312 7),Z4215,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z981 28),Z5336,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1949 u54 54),Z7185,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨Z472,(R Z4711 u120 120),Z472,Z472⟩,⟨(R u71 Z1165 71),(R Z5735 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2141,Z7419,Z2141,Z2141⟩,Z3413⟩,⟨⟨(R Z593 u92 92),(R Z4946 u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6802,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u109 Z2332 109),Z7717,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3661⟩⟩,⟨⟨⟨Z87,(R Z3980 u84 84),Z87,Z87⟩,⟨Z811,(R (R Z5172 u84 84) u114 114),Z811,Z811⟩,⟨Z1765,Z6976,Z1765,Z1765⟩,Z2629⟩,⟨⟨(R u71 Z330 71),Z4315,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1067,(R Z5397 u114 114),Z1067,Z1067⟩,⟨Z1975,Z7244,Z1975,Z1975⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z491,(R (R Z4765 u84 84) u120 120),Z491,Z491⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5804 u114 114) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2200,Z7490,Z2200,Z2200⟩,Z3452⟩,⟨⟨(R u109 Z641 109),(R Z5018 u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6851,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7831,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3713⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4067,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z877,(R Z5203 u115 115),Z877,Z877⟩,⟨(R u100 Z1853 100),Z7017,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2758⟩,⟨⟨(R u71 Z363 71),Z4407,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1099 u54 54),Z5454,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2013 71),Z7293,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3207 126)⟩,⟨⟨Z541,(R Z4810 u120 120),Z541,Z541⟩,⟨(R u121 Z1280 121),Z6289,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z7605,Z2234,Z2234⟩,Z3519⟩,⟨⟨Z683,(R Z5066 u84 84),Z683,Z683⟩,⟨(R u32 Z1554 32),Z6889,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2423 u45 45),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z701 u94 94),(R Z5074 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1590,Z6895,Z1590,Z1590⟩,(R u109 Z2438 109)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4107,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z907,Z5213,Z907,Z907⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7023,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4531 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,Z5466,Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z7329,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z547,Z4864,Z547,Z547⟩,⟨(R u28 Z1300 28),Z6715,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2239,Z7617,Z2239,Z2239⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z736 71),(R Z5098 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z6921,Z1659,Z1659⟩,(R Z2478 u64 64)⟩,⟨⟨Z292,(R (R Z4168 u84 84) u114 114),Z292,Z292⟩,⟨(R Z964 u84 84),(R Z5303 u115 115),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u109 Z1911 109),Z7078,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨Z436,(R Z4611 u120 120),Z436,Z436⟩,⟨(R u7 Z1137 7),(R Z5499 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z7369,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3357⟩,⟨⟨(R u28 Z565 28),(R (R Z4918 u84 84) u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1384,Z6760,Z1384,Z1384⟩,⟨(R u124 Z2278 124),Z7677,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z788,(R Z5148 u84 84),Z788,Z788⟩,⟨Z1729,Z6955,Z1729,Z1729⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z318 71),Z4239,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,Z5369,Z1032,Z1032⟩,⟨Z1956,Z7199,Z1956,Z1956⟩,(R u121 Z2955 121)⟩,⟨⟨Z479,(R Z4751 u84 84),Z479,Z479⟩,⟨(R u71 Z1174 71),Z5770,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,Z7440,Z2159,Z2159⟩,Z3425⟩,⟨⟨(R Z598 u92 92),Z4955,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1455,Z6814,Z1455,Z1455⟩,⟨(R (R u109 Z2344 109) u125 125),Z7772,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3995,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),(R (R Z5179 u84 84) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u36 36),Z6988,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2719⟩,⟨⟨(R u7 Z335 7),Z4343,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1075,(R Z5404 u114 114),Z1075,Z1075⟩,⟨(R u7 Z1986 7),Z7261,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨Z515,Z4780,Z515,Z515⟩,⟨(R u57 Z1239 57),(R (R Z5840 u114 114) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z7519,Z2212,Z2212⟩,Z3471⟩,⟨⟨Z654,(R Z5036 u114 114),Z654,Z654⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6866,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u126 Z2388 126),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z705,(R Z5081 u84 84),Z705,Z705⟩,⟨(R (R Z1602 u96 96) u127 127),Z6900,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2455⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4127 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5219 u120 120),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7030,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u126 Z2807 126)⟩,⟨⟨Z387,Z4555,Z387,Z387⟩,⟨Z1112,(R Z5470 u120 120),Z1112,Z1112⟩,⟨Z2044,Z7337,Z2044,Z2044⟩,Z3318⟩,⟨⟨(R u28 Z552 28),(R Z4898 u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6725,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2243,Z7627,Z2243,Z2243⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z745 71),(R Z5106 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),Z6926,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2487⟩,⟨⟨Z296,(R Z4175 u84 84),Z296,Z296⟩,⟨(R Z969 u115 115),Z5320,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1925,Z7141,Z1925,Z1925⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z459,Z4659,Z459,Z459⟩,⟨(R u7 Z1145 7),(R Z5712 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7384,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3375⟩,⟨⟨Z576,Z4930,Z576,Z576⟩,⟨(R Z1389 u92 92),Z6773,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z7701,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z799,(R Z5153 u84 84),Z799,Z799⟩,⟨(R u100 Z1740 100),Z6965,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z322 71),Z4279,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,Z5378,Z1051,Z1051⟩,⟨Z1965,Z7223,Z1965,Z1965⟩,(R u121 Z2962 121)⟩,⟨⟨Z483,(R Z4757 u84 84),Z483,Z483⟩,⟨(R u32 Z1193 32),(R Z5779 u115 115),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2186 u122 122),Z7457,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3441⟩,⟨⟨(R Z623 u45 45),(R Z4961 u115 115),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1469 u61 61),Z6823,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2348,Z7781,Z2348,Z2348⟩,Z3690⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,⟨(R u65 Z851 65),(R (R Z5187 u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),Z7004,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z340 7),(R Z4358 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R Z5412 u120 120),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z7282,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u124 (R u116 Z3114 116) 124)⟩,⟨⟨Z523,(R Z4793 u114 114),Z523,Z523⟩,⟨(R u121 Z1268 121),(R (R Z5857 u114 114) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z7579,Z2223,Z2223⟩,Z3498⟩,⟨⟨Z675,(R (R Z5042 u114 114) u115 115),Z675,Z675⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6880,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R u126 Z2394 126),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z714 7),(R (R Z5085 u84 84) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6908,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,Z2461⟩,⟨⟨Z269,(R Z4135 u84 84),Z269,Z269⟩,⟨Z926,(R Z5272 u115 115),Z926,Z926⟩,⟨Z1894,Z7044,Z1894,Z1894⟩,Z2826⟩,⟨⟨(R u65 Z418 65),Z4575,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1123 u94 94),(R Z5478 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2057 100),Z7342,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3326⟩,⟨⟨(R u28 Z556 28),(R Z4907 u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1341,Z6732,Z1341,Z1341⟩,⟨(R (R Z2267 u36 36) u60 60),Z7655,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z751 71),(R Z5111 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6931,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2500⟩,⟨⟨(R u7 Z308 7),Z4195,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z975 28),(R Z5324 u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,Z7169,Z1937,Z1937⟩,(R u57 Z2933 57)⟩,⟨⟨Z466,(R (R Z4683 u114 114) u120 120),Z466,Z466⟩,⟨(R u71 Z1158 71),(R Z5732 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7396,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3386⟩,⟨⟨Z583,(R Z4934 u120 120),Z583,Z583⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6789,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u100 Z2286 100),Z7709,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3955 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z808 u96 96),(R (R Z5160 u84 84) u115 115),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1753 100),Z6973,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u71 Z327 71),(R Z4295 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,(R Z5385 u115 115),Z1058,Z1058⟩,⟨Z1972,Z7231,Z1972,Z1972⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z487,(R (R Z4762 u84 84) u114 114),Z487,Z487⟩,⟨Z1205,Z5798,Z1205,Z1205⟩,⟨Z2194,Z7479,Z2194,Z2194⟩,Z3447⟩,⟨⟨Z631,(R Z5015 u114 114),Z631,Z631⟩,⟨Z1484,Z6835,Z1484,Z1484⟩,⟨(R u62 Z2365 62),Z7791,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3708⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4039 u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z859,Z5199,Z859,Z859⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7010,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2748⟩,⟨⟨(R u7 Z344 7),Z4387,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,(R Z5425 u114 114),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z7287,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z535,Z4799,Z535,Z535⟩,⟨(R u121 Z1276 121),Z6197,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z7601,Z2230,Z2230⟩,Z3505⟩,⟨⟨Z679,(R Z5059 u84 84),Z679,Z679⟩,⟨(R u62 Z1519 62),Z6886,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u63 Z2411 63),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z722 7),(R Z5093 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6916,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,Z2469⟩,⟨⟨Z287,(R Z4154 u84 84),Z287,Z287⟩,⟨Z941,(R Z5280 u115 115),Z941,Z941⟩,⟨(R u109 Z1902 109),Z7062,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u65 Z427 65),(R Z4602 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1128 u94 94),(R Z5491 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2074 100),Z7364,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3351⟩,⟨⟨Z561,(R Z4914 u84 84),Z561,Z561⟩,⟨(R u28 Z1349 28),Z6749,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2272,Z7660,Z2272,Z2272⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z774 32),(R Z5141 u84 84),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1703 65),Z6940,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2504⟩,⟨⟨(R u7 Z314 7),Z4219,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z982,(R Z5337 u120 120),Z982,Z982⟩,⟨Z1951,Z7191,Z1951,Z1951⟩,(R u57 Z2941 57)⟩,⟨⟨Z473,(R Z4733 u84 84),Z473,Z473⟩,⟨(R u71 Z1167 71),(R Z5755 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2149,Z7425,Z2149,Z2149⟩,Z3415⟩,⟨⟨Z594,(R Z4947 u115 115),Z594,Z594⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6807,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u109 Z2334 109),Z7722,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z5173 u84 84) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z6978,Z1779,Z1779⟩,Z2632⟩,⟨⟨(R u71 Z331 71),Z4327,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1070,(R Z5398 u115 115),Z1070,Z1070⟩,⟨Z1976,Z7245,Z1976,Z1976⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z493,Z4768,Z493,Z493⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5808 u115 115) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2204,Z7497,Z2204,Z2204⟩,Z3454⟩,⟨⟨(R u109 Z644 109),Z5022,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6852,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7845,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3719⟩⟩,⟨⟨⟨Z194,Z4079,Z194,Z194⟩,⟨Z879,Z5204,Z879,Z879⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7018,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2761⟩,⟨⟨(R u71 Z364 71),(R Z4411 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1100 u54 54),Z5457,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2016 71),Z7295,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z543,(R Z4854 u115 115),Z543,Z543⟩,⟨Z1282,Z6513,Z1282,Z1282⟩,⟨Z2235,Z7609,Z2235,Z2235⟩,Z3521⟩,⟨⟨Z687,(R (R Z5067 u84 84) u114 114),Z687,Z687⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6890,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R u109 Z2428 109),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z702 u94 94),(R Z5077 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1591,Z6896,Z1591,Z1591⟩,(R u109 Z2440 109)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4111 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z911 u84 84),Z5215,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7024,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z369 71),(R Z4535 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1106,(R Z5467 u114 114),Z1106,Z1106⟩,⟨(R u71 Z2023 71),Z7332,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z549 28),Z4872,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1302 28),Z6716,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2240,Z7622,Z2240,Z2240⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z739 71),(R (R Z5099 u84 84) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z6923,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2480 u64 64)⟩,⟨⟨Z293,(R (R Z4170 u84 84) u115 115),Z293,Z293⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5304 u115 115) u120 120),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u109 Z1914 109),Z7109,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,⟨⟨Z440,(R Z4651 u114 114),Z440,Z440⟩,⟨(R u7 Z1139 7),(R (R Z5500 u115 115) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7371,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3359⟩,⟨⟨(R u28 Z566 28),Z4921,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1385,Z6761,Z1385,Z1385⟩,⟨(R u100 Z2279 100),Z7681,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z791,(R Z5150 u84 84),Z791,Z791⟩,⟨(R Z1735 u36 36),Z6959,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z319 71),(R Z4243 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,(R Z5370 u120 120),Z1044,Z1044⟩,⟨Z1957,Z7218,Z1957,Z1957⟩,(R u121 Z2956 121)⟩,⟨⟨Z480,(R Z4752 u84 84),Z480,Z480⟩,⟨(R u71 Z1175 71),(R Z5771 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,Z7441,Z2161,Z2161⟩,Z3427⟩,⟨⟨Z599,Z4956,Z599,Z599⟩,⟨Z1458,Z6815,Z1458,Z1458⟩,⟨(R (R u109 Z2345 109) u125 125),Z7775,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4007,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),(R (R (R Z5180 u84 84) u114 114) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z6989,Z1791,Z1791⟩,Z2735⟩,⟨⟨(R u7 Z336 7),(R Z4347 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R (R Z5405 u114 114) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z7262,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨Z517,Z4784,Z517,Z517⟩,⟨(R u57 Z1242 57),(R Z5843 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z7521,Z2217,Z2217⟩,Z3472⟩,⟨⟨Z657,(R Z5037 u115 115),Z657,Z657⟩,⟨(R u62 Z1507 62),Z6874,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u126 Z2390 126),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z707 7),(R (R Z5082 u84 84) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6901,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2456⟩,⟨⟨Z247,(R Z4128 u84 84),Z247,Z247⟩,⟨(R (R Z916 u84 84) u114 114),Z5268,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u100 Z1866 100),Z7033,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u1 Z389 1),Z4563,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,(R Z5475 u114 114),Z1114,Z1114⟩,⟨(R Z2052 u36 36),Z7338,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3319⟩,⟨⟨Z553,(R Z4904 u84 84),Z553,Z553⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6727,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2249,Z7629,Z2249,Z2249⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z746 71),(R Z5108 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z6927,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2488⟩,⟨⟨(R u7 Z302 7),(R (R Z4178 u84 84) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z971,(R Z5321 u114 114),Z971,Z971⟩,⟨Z1928,Z7158,Z1928,Z1928⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z461,(R Z4663 u120 120),Z461,Z461⟩,⟨(R u7 Z1146 7),(R Z5714 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z7387,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨Z577,(R Z4931 u114 114),Z577,Z577⟩,⟨(R Z1390 u92 92),Z6775,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2283 100),Z7702,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z802,(R (R Z5154 u84 84) u120 120),Z802,Z802⟩,⟨Z1743,Z6967,Z1743,Z1743⟩,(R (R Z2556 u114 114) u115 115)⟩,⟨⟨(R u71 Z324 71),Z4287,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1053,(R Z5379 u120 120),Z1053,Z1053⟩,⟨Z1966,Z7224,Z1966,Z1966⟩,(R u121 Z2963 121)⟩,⟨⟨Z484,(R Z4758 u84 84),Z484,Z484⟩,⟨Z1195,(R (R Z5780 u115 115) u120 120),Z1195,Z1195⟩,⟨(R Z2187 u122 122),Z7458,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3443⟩,⟨⟨(R Z625 u45 45),(R Z4963 u120 120),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1470 u61 61),Z6826,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2360 62),Z7786,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3691⟩⟩,⟨⟨⟨Z162,(R Z4027 u114 114),Z162,Z162⟩,⟨(R u65 Z853 65),Z5193,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7005,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z341 7),(R Z4359 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1081,Z5421,Z1081,Z1081⟩,⟨(R u7 Z1995 7),Z7283,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩,⟨⟨Z525,(R Z4794 u115 115),Z525,Z525⟩,⟨(R u121 Z1270 121),Z6029,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z7584,Z2224,Z2224⟩,Z3500⟩,⟨⟨Z676,(R Z5051 u120 120),Z676,Z676⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6882,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2401,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z716 7),(R Z5088 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6909,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2463⟩,⟨⟨Z270,(R Z4146 u84 84),Z270,Z270⟩,⟨Z935,Z5273,Z935,Z935⟩,⟨(R Z1895 u45 45),Z7049,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u65 Z421 65),(R Z4579 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1124 u94 94),(R Z5488 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2061 100),Z7348,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3333⟩,⟨⟨(R u28 Z558 28),(R Z4910 u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1343 28),Z6733,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2268 u36 36) u60 60),Z7656,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z758,(R (R Z5112 u84 84) u120 120),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6932,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2501⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z976,(R Z5334 u114 114),Z976,Z976⟩,⟨(R Z1945 u54 54),Z7176,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z2935 57)⟩,⟨⟨Z469,(R Z4695 u115 115),Z469,Z469⟩,⟨(R u71 Z1161 71),(R Z5733 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z7400,Z2136,Z2136⟩,Z3388⟩,⟨⟨Z585,Z4941,Z585,Z585⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6793,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u124 Z2287 124),Z7714,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3978 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z809 u96 96),(R Z5161 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1756,Z6974,Z1756,Z1756⟩,(R (R Z2586 u52 52) u54 54)⟩,⟨⟨(R u71 Z328 71),Z4299,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1060,Z5386,Z1060,Z1060⟩,⟨Z1973,Z7239,Z1973,Z1973⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z488,(R (R Z4763 u84 84) u115 115),Z488,Z488⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5799 u120 120),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2196,Z7482,Z2196,Z2196⟩,Z3449⟩,⟨⟨(R u109 Z632 109),(R Z5016 u115 115),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1487,Z6836,Z1487,Z1487⟩,⟨(R u62 Z2367 62),Z7793,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3710⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4051 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z864,Z5201,Z864,Z864⟩,⟨(R u100 Z1851 100),Z7013,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2755⟩,⟨⟨(R u71 Z361 71),(R Z4399 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1097,(R Z5426 u115 115),Z1097,Z1097⟩,⟨(R u71 Z2010 71),Z7289,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3201 126)⟩,⟨⟨Z538,(R Z4807 u114 114),Z538,Z538⟩,⟨(R u121 Z1277 121),Z6269,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,Z7602,Z2232,Z2232⟩,Z3506⟩,⟨⟨Z680,(R Z5063 u84 84),Z680,Z680⟩,⟨(R u62 Z1520 62),Z6887,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u63 Z2418 63),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z723 7),(R Z5095 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6918,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,Z2472⟩,⟨⟨Z288,(R Z4162 u84 84),Z288,Z288⟩,⟨Z942,(R Z5292 u114 114),Z942,Z942⟩,⟨Z1903,Z7068,Z1903,Z1903⟩,(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z4603 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,(R (R Z5494 u114 114) u115 115),Z1129,Z1129⟩,⟨(R Z2080 u120 120),Z7365,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3352⟩,⟨⟨(R u28 Z562 28),(R (R Z4915 u84 84) u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1358,Z6755,Z1358,Z1358⟩,⟨(R u124 Z2274 124),Z7661,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z777 32),(R (R Z5142 u84 84) u114 114),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1704 65),Z6942,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2505⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z984 28),Z5366,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1952,Z7193,Z1952,Z1952⟩,(R u57 Z2945 57)⟩,⟨⟨Z476,Z4735,Z476,Z476⟩,⟨(R u71 Z1169 71),Z5757,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z7428,Z2151,Z2151⟩,Z3420⟩,⟨⟨(R Z595 u92 92),Z4948,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6809,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u109 Z2336 109),Z7723,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),(R Z5174 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u36 36),Z6979,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2633⟩,⟨⟨(R u71 Z332 71),Z4331,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1072,Z5399,Z1072,Z1072⟩,⟨Z1977,Z7247,Z1977,Z1977⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z499,Z4769,Z499,Z499⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5811 u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2206,Z7508,Z2206,Z2206⟩,Z3455⟩,⟨⟨Z646,(R Z5024 u115 115),Z646,Z646⟩,⟨(R (R Z1497 u94 94) u125 125),Z6855,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7850,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4087,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,(R Z5205 u120 120),Z882,Z882⟩,⟨(R u100 Z1855 100),Z7019,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2764⟩,⟨⟨(R u71 Z365 71),Z4515,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1101 u54 54),(R Z5458 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2018 71),Z7302,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z3229 63)⟩,⟨⟨Z544,Z4855,Z544,Z544⟩,⟨Z1288,Z6517,Z1288,Z1288⟩,⟨Z2236,Z7611,Z2236,Z2236⟩,Z3524⟩,⟨⟨Z689,(R (R Z5068 u84 84) u115 115),Z689,Z689⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6892,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u109 Z2429 109),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z703 u94 94),(R Z5078 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1600 u96 96),Z6897,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2452 u127 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5216 u114 114),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7026,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z370 71),Z4539,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,(R Z5468 u115 115),Z1108,Z1108⟩,⟨Z2030,Z7335,Z2030,Z2030⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z550,(R Z4884 u115 115),Z550,Z550⟩,⟨Z1313,Z6719,Z1313,Z1313⟩,⟨Z2241,Z7623,Z2241,Z2241⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z740 71),(R Z5104 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z6924,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2482⟩,⟨⟨Z294,(R (R Z4171 u84 84) u115 115),Z294,Z294⟩,⟨(R (R Z967 u84 84) u115 115),Z5316,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1920,Z7112,Z1920,Z1920⟩,(R (R Z2877 u115 115) u127 127)⟩,⟨⟨Z452,(R Z4655 u115 115),Z452,Z452⟩,⟨(R u7 Z1141 7),(R Z5503 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z7380,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨Z573,Z4922,Z573,Z573⟩,⟨Z1387,Z6764,Z1387,Z1387⟩,⟨(R u124 Z2280 124),Z7684,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z795,(R (R Z5151 u84 84) u114 114),Z795,Z795⟩,⟨(R Z1736 u36 36),Z6962,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z320 71),Z4271,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,(R Z5376 u114 114),Z1046,Z1046⟩,⟨Z1960,Z7219,Z1960,Z1960⟩,(R u121 Z2957 121)⟩,⟨⟨Z481,(R Z4753 u84 84),Z481,Z481⟩,⟨Z1177,(R Z5775 u114 114),Z1177,Z1177⟩,⟨(R Z2183 u122 122),Z7455,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3428⟩,⟨⟨Z620,Z4959,Z620,Z620⟩,⟨Z1461,Z6817,Z1461,Z1461⟩,⟨(R (R u109 Z2346 109) u125 125),Z7778,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),(R (R Z5183 u84 84) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),Z7002,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2738⟩,⟨⟨(R u7 Z338 7),(R Z4350 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R Z5408 u115 115),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z7264,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3060 121)⟩,⟨⟨Z518,Z4789,Z518,Z518⟩,⟨(R u57 Z1248 57),(R (R Z5844 u115 115) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z7535,Z2220,Z2220⟩,Z3489⟩,⟨⟨Z663,Z5038,Z663,Z663⟩,⟨(R u62 Z1509 62),Z6875,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2391 126),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z710 7),(R (R Z5083 u84 84) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6904,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2458⟩,⟨⟨Z267,(R Z4130 u84 84),Z267,Z267⟩,⟨Z917,Z5270,Z917,Z917⟩,⟨Z1871,Z7035,Z1871,Z1871⟩,(R (R Z2821 u114 114) u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z4567 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1115,(R Z5476 u115 115),Z1115,Z1115⟩,⟨(R Z2053 u36 36),Z7339,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3321⟩,⟨⟨(R u28 Z554 28),(R Z4905 u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6730,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2255,Z7639,Z2255,Z2255⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z748 71),(R (R Z5109 u84 84) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6928,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2489⟩,⟨⟨(R u7 Z304 7),(R (R Z4180 u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z972 28),(R Z5322 u115 115),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,Z7163,Z1931,Z1931⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z462,(R (R Z4675 u114 114) u115 115),Z462,Z462⟩,⟨(R u7 Z1148 7),(R Z5720 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z7388,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384⟩,⟨⟨Z579,(R Z4932 u115 115),Z579,Z579⟩,⟨(R Z1391 u92 92),Z6784,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u124 Z2284 124),Z7704,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z805 u96 96),(R Z5158 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1749 100),Z6968,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2581 u52 52) u54 54)⟩,⟨⟨(R u71 Z325 71),(R Z4291 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1054,Z5383,Z1054,Z1054⟩,⟨Z1969,Z7226,Z1969,Z1969⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z485,(R Z4759 u84 84),Z485,Z485⟩,⟨(R u32 Z1197 32),(R Z5783 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2188 u122 122),Z7460,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3445⟩,⟨⟨Z628,(R Z5006 u114 114),Z628,Z628⟩,⟨(R Z1471 u61 61),Z6830,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2362 62),Z7787,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3696⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4028 u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z854 65),Z5194,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),Z7006,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z342 7),(R Z4360 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z5422,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z7284,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z3189 62)⟩,⟨⟨Z526,Z4795,Z526,Z526⟩,⟨(R u121 Z1271 121),Z6037,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,Z7585,Z2226,Z2226⟩,Z3501⟩,⟨⟨Z677,(R Z5057 u84 84),Z677,Z677⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6884,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R u63 Z2407 63),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z719 7),(R Z5091 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6910,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2465⟩,⟨⟨Z285,(R Z4150 u84 84),Z285,Z285⟩,⟨Z938,(R Z5274 u120 120),Z938,Z938⟩,⟨(R Z1897 u45 45),Z7054,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u65 Z422 65),Z4595,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1126 u94 94),(R Z5489 u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2067 100),Z7350,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3335⟩,⟨⟨Z559,(R Z4911 u84 84),Z559,Z559⟩,⟨(R u28 Z1346 28),Z6739,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2270 100),Z7657,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z770 32),(R Z5138 u84 84),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1700 65),Z6935,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2502⟩,⟨⟨(R u7 Z310 7),Z4211,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u28 Z978 28),(R Z5335 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1948 u54 54),Z7179,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨Z470,(R (R Z4699 u115 115) u120 120),Z470,Z470⟩,⟨(R u71 Z1163 71),Z5734,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2138,Z7414,Z2138,Z2138⟩,Z3390⟩,⟨⟨Z590,Z4945,Z590,Z590⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6795,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z7715,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3979 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z810 u96 96),(R (R Z5162 u84 84) u120 120),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1763 u114 114),Z6975,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2626⟩,⟨⟨(R u71 Z329 71),(R Z4303 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1064,(R Z5387 u120 120),Z1064,Z1064⟩,⟨Z1974,Z7241,Z1974,Z1974⟩,Z3018⟩,⟨⟨Z490,(R Z4764 u84 84),Z490,Z490⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5802 u114 114) u115 115),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2198,Z7485,Z2198,Z2198⟩,Z3451⟩,⟨⟨(R u109 Z635 109),Z5017,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1490,Z6838,Z1490,Z1490⟩,⟨(R u62 Z2368 62),Z7827,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3712⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4063,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z875,(R Z5202 u114 114),Z875,Z875⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7016,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2757⟩,⟨⟨(R u71 Z362 71),(R Z4403 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1098 u54 54),(R Z5428 u120 120),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2012 71),Z7291,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z540,(R Z4808 u115 115),Z540,Z540⟩,⟨(R u121 Z1279 121),Z6273,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z7604,Z2233,Z2233⟩,Z3517⟩,⟨⟨Z682,(R Z5064 u84 84),Z682,Z682⟩,⟨Z1553,Z6888,Z1553,Z1553⟩,(R u63 Z2420 63),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z725 7),(R (R Z5096 u84 84) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6919,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2475 u64 64)⟩,⟨⟨Z290,(R Z4163 u84 84),Z290,Z290⟩,⟨Z943,(R Z5293 u115 115),Z943,Z943⟩,⟨(R u109 Z1905 109),Z7073,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,⟨⟨(R u65 Z430 65),Z4607,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R Z5495 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z7366,Z2083,Z2083⟩,Z3353⟩,⟨⟨(R u28 Z563 28),(R (R Z4916 u84 84) u115 115),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1378,Z6756,Z1378,Z1378⟩,⟨(R u124 (R u100 Z2276 100) 124),Z7664,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z780,(R (R Z5143 u84 84) u115 115),Z780,Z780⟩,⟨Z1706,Z6945,Z1706,Z1706⟩,Z2506⟩,⟨⟨(R u7 Z316 7),(R Z4231 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z987 28),(R Z5367 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1953,Z7197,Z1953,Z1953⟩,(R u57 Z2946 57)⟩,⟨⟨Z477,Z4741,Z477,Z477⟩,⟨(R u71 Z1171 71),(R Z5768 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2154,Z7435,Z2154,Z2154⟩,Z3422⟩,⟨⟨(R Z596 u92 92),(R Z4949 u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R u28 Z1418 28) u60 60),Z6810,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R u109 Z2339 109),Z7726,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5175 u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),Z6981,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2634 u52 52)⟩,⟨⟨(R u71 Z333 71),Z4334,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1073,(R Z5400 u120 120),Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z7257,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z503,(R Z4778 u114 114),Z503,Z503⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5838 u114 114) u115 115),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2207,Z7517,Z2207,Z2207⟩,Z3456⟩,⟨⟨Z652,Z5025,Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),Z6859,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 (R u109 Z2384 109) 126),Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z885,Z5208,Z885,Z885⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7021,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z366 71),Z4519,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1102 u54 54),(R Z5459 u115 115),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2019 71),Z7323,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z3231 63)⟩,⟨⟨Z545,Z4861,Z545,Z545⟩,⟨(R u28 Z1290 28),Z6585,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2237,Z7614,Z2237,Z2237⟩,Z3527⟩,⟨⟨Z693,(R (R Z5070 u84 84) u120 120),Z693,Z693⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6893,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R u109 Z2431 109),Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28787 ok28787)
