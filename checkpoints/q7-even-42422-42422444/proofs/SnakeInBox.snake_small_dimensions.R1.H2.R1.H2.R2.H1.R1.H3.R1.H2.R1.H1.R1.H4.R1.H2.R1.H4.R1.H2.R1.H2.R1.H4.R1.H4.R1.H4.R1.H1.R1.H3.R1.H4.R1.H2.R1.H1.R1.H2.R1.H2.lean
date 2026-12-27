import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s15171 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080976068271849548) (lf 90117) (lf 90117)) (node (lf 12282388627) (lf 8560118002699601379364) (lf 12282388627) (lf 12282388627)) (lf 8121032761) (lf 102266124582956)) (node (node (lf 80999653353768227677749252) (lf 675614716265152520) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11732412989545260630046) (lf 3440955) (lf 16107044948)) (node (node (lf 1515671) (lf 6125012663782550487052) (lf 1515671) (lf 1515671)) (lf 1495237412451287052) (lf 3219847) (lf 8412580087702768582708)) (node (node (lf 819750800901554310) (lf 891794095449096212) (lf 819750800901554310) (lf 819750800901554310)) (lf 15638257831) (lf 131950724382806) (lf 1053947873035092032))) (node (node (node (lf 1597575) (lf 8053801046) (lf 1597575) (lf 1597575)) (node (lf 828761849185206420) (lf 1044931877553176624) (lf 828761849185206420) (lf 828761849185206420)) (lf 3260681) (lf 12080332852)) (node (node (lf 81605370723245044590002182) (lf 74772159660040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 14161633475) (lf 3293521) (lf 15704457322)) (node (node (lf 15944730714125) (lf 747674509326467084) (lf 15944730714125) (lf 15944730714125)) (lf 6107603027) (lf 12080701492) (lf 1080962874132348980)) (node (node (lf 1351106279510458380) (lf 828744800177422358) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 66527500738633) (lf 10469687324) (lf 105561170018368))) (node (node (node (lf 11074084997) (lf 1080990362460094566) (lf 11074084997) (lf 11074084997)) (lf 100617260679318) (lf 3293463) (lf 105565599039546)) (node (node (lf 5436219409) (lf 7305739390291907379208) (lf 5436219409) (lf 5436219409)) (lf 47834058006599) (lf 3490139) (lf 864785694508711980)) (node (node (lf 1297071879269613584) (lf 6051225691885624573972) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 1558295504352788506) (lf 16107266160) (lf 100063611895862)) (node (node (lf 4228243499) (lf 7305658335394219212826) (lf 4228243499) (lf 4228243499)) (lf 15772246187) (lf 6863008536317934354460) (lf 8855491103254022799424))) (node (node (node (lf 1630343) (lf 666607513789169672) (lf 1630343) (lf 1630343)) (lf 102816283967642) (lf 3260711) (lf 688200)) (node (node (lf 1220629) (lf 666609712812425228) (lf 1220629) (lf 1220629)) (lf 57729796874249) (lf 3506539) (lf 819754093999734836)) (node (node (lf 125905692565667) (lf 81369229426708) (lf 125905692565667) (lf 125905692565667)) (lf 1603338648727339044) (lf 864793392365174842) (lf 102262635036730)) (node (node (lf 132503030833297) (lf 891813885987192864) (lf 132503030833297) (lf 132503030833297)) (lf 974947) (lf 85767947354140) (lf 128649974693960)))) (node (node (node (node (lf 155659) (lf 1035940072535146572) (lf 155659) (lf 155659)) (node (lf 1482805) (lf 8560181053094384680996) (lf 1482805) (lf 1482805)) (lf 925761) (lf 11543429164)) (node (node (lf 112709673787525) (lf 7231817306008113594376) (lf 112709673787525) (lf 112709673787525)) (lf 4362592289) (lf 3244351) (lf 16107044950)) (node (node (lf 101165137297544) (lf 693631312589963276) (lf 101165137297544) (lf 101165137297544)) (lf 13758972044) (lf 112159246352395) (lf 1035926877187407924)) (node (node (lf 58827831877675) (lf 6272586621870053474326) (lf 58827831877675) (lf 58827831877675)) (lf 127008828350631) (lf 131950724382810) (lf 918839883140268096))) (node (node (node (lf 1335443) (lf 1080990361923141718) (lf 1335443) (lf 1335443)) (node (lf 34638441930775) (lf 8560181064089500958776) (lf 34638441930775) (lf 34638441930775)) (lf 3195149) (lf 131953475846196)) (node (node (lf 1433739) (lf 6494001586253917896712) (lf 1433739) (lf 1433739)) (lf 46734412161093) (lf 3424597) (lf 810742496564248620)) (node (node (lf 10537361557) (lf 792710505600253964) (lf 10537361557) (lf 10537361557)) (lf 186922681647124) (lf 12483387450) (lf 1080962874669400116)) (node (node (lf 97318390292621) (lf 1044917583902015510) (lf 97318390292621) (lf 97318390292621)) (lf 131957033582820) (lf 10469965852) (lf 1080969471202082880))) (node (node (node (lf 13221601413) (lf 5682227753418909384712) (lf 13221601413) (lf 13221601413)) (lf 66524816023607) (lf 3375389) (lf 12483231802)) (node (node (lf 96766755176584) (lf 882780298319216648) (lf 96766755176584) (lf 96766755176584)) (lf 126457193447558) (lf 3391845) (lf 918828890037256236)) (node (node (lf 11476967587) (lf 693635710636474388) (lf 11476967587) (lf 11476967587)) (lf 7181492323) (lf 94567329103916) (lf 1080963974181027894)) (node (node (lf 1450159) (lf 7305676349792728727578) (lf 1450159) (lf 1450159)) (lf 1974503) (lf 819740899860201500) (lf 112156226453576))) (node (node (node (lf 1188989885118226438) (lf 666607515802435592) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 1532061) (lf 3457325) (lf 16107044936)) (node (node (lf 12147925139) (lf 6493920523659648335884) (lf 12147925139) (lf 12147925139)) (lf 99740291179273090748661770) (lf 3391859) (lf 7084387492795500675124)) (node (node (lf 125906229436549) (lf 7305658332095684329492) (lf 125906229436549) (lf 125906229436549)) (lf 125909316706469) (lf 1026926277485690944) (lf 1080966172667199546)) (node (node (lf 1080961229026328720) (lf 5369217056) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 811059) (lf 918820093944234012) (lf 8053801032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053801044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387139475112755220) (lf 828753596270444582) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 3293443) (lf 11543707692)) (node (node (lf 112711552966797) (lf 738665108095631368) (lf 112711552966797) (lf 112711552966797)) (lf 5033746499) (lf 3547567) (lf 983130)) (node (node (lf 85232590957989897410068490) (lf 747674506507845644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5436465223) (lf 819740903416971292) (lf 918833288083767348)) (node (node (lf 8633913991695816810634) (lf 1044917583901622294) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 62129454243941) (lf 1080992562758418538) (lf 8855355995265201438784))) (node (node (node (lf 872488965) (lf 131949449314390) (lf 872488965) (lf 872488965)) (node (lf 65425170161703) (lf 8560181070686570725444) (lf 65425170161703) (lf 65425170161703)) (lf 3244303) (lf 12214403126)) (node (node (lf 1140957193) (lf 7305658325498614562824) (lf 1140957193) (lf 1140957193)) (lf 125907840311491) (lf 3359063) (lf 819749695013699628)) (node (node (lf 2214846487) (lf 8560117989505461846028) (lf 2214846487) (lf 2214846487)) (lf 47834326425623) (lf 1138760) (lf 8855301946572114755638)) (node (node (lf 97318390243469) (lf 828746997589868570) (lf 97318390243469) (lf 97318390243469)) (lf 16108036324) (lf 8633850931400998748188) (lf 105561170067520))) (node (node (node (lf 1105927) (lf 6493884492663606050824) (lf 1105927) (lf 1105927)) (lf 12953526453) (lf 3244321) (lf 12885606464)) (node (node (lf 10403094675) (lf 882780299124572168) (lf 10403094675) (lf 10403094675)) (lf 57729259987013) (lf 3539301) (lf 1035922479141011500)) (node (node (lf 12013854883) (lf 8559982885914686996500) (lf 12013854883) (lf 12013854883)) (lf 15369789603) (lf 98965375369268) (lf 8412580091001303466042)) (node (node (lf 1450033) (lf 7305793443383040573466) (lf 1450033) (lf 1450033)) (lf 1892527) (lf 837755297430192156) (lf 1080976068271767624))) (node (node (node (lf 352267) (lf 8559955857719852957704) (lf 352267) (lf 352267)) (lf 1482925) (lf 3375413) (lf 128656551526476)) (node (node (lf 1237015) (lf 7305577262904345001996) (lf 1237015) (lf 1237015)) (lf 1053954476615417994) (lf 3252619) (lf 837768492509249588)) (node (node (lf 1026919682161262724) (lf 7305703368091958116372) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1044961022799544484) (lf 105562176946240) (lf 1035930176930496570)) (node (node (lf 3691421747) (lf 1044946171204288544) (lf 3691421747) (lf 3691421747)) (lf 1728691) (lf 85767947468828) (lf 1053968763756265544)))) (node (node (node (node (lf 1335429) (lf 1080992560946430036) (lf 1335429) (lf 1335429)) (node (lf 12148170901) (lf 7453376411968333201450) (lf 12148170901) (lf 12148170901)) (lf 3514795) (lf 12080185396)) (node (node (lf 7527046286980775231620) (lf 74770951700488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 15235326147) (lf 3162443) (lf 15301804132)) (node (node (lf 102264984453258) (lf 882782497342226444) (lf 102264984453258) (lf 102264984453258)) (lf 12396716465226540220432) (lf 1053928084040663068) (lf 98962087002164)) (node (node (lf 26941055131661) (lf 7305703369191469744150) (lf 26941055131661) (lf 26941055131661)) (lf 62129454243913) (lf 100066027552796) (lf 1026926274868314176))) (node (node (node (lf 1409392645) (lf 131949449314394) (lf 1409392645) (lf 1409392645)) (node (lf 101167352135846) (lf 1044946171204337738) (lf 101167352135846) (lf 101167352135846)) (lf 3162391) (lf 126456051843126)) (node (node (lf 3288473609) (lf 7453277314084833198088) (lf 3288473609) (lf 3288473609)) (lf 1026932878448541828) (lf 3359067) (lf 7527136367765052981292)) (node (node (lf 4228112407) (lf 1044912086343876620) (lf 4228112407) (lf 4228112407)) (lf 12618104419007622332438) (lf 1138778) (lf 918834387595395126)) (node (node (lf 3288719403) (lf 6272631660065350516762) (lf 3288719403) (lf 3288719403)) (lf 199018785882154) (lf 7084360458003596869660) (lf 1026926276210622528))) (node (node (node (lf 581639) (lf 630578719991365640) (lf 581639) (lf 581639)) (lf 1414164371814629418) (lf 3195173) (lf 128655746220096)) (node (node (lf 12013723795) (lf 909801896888844296) (lf 12013723795) (lf 12013723795)) (lf 57729259986953) (lf 3359083) (lf 1035922480349102124)) (node (node (lf 1351717) (lf 828743699054985236) (lf 1351717) (lf 1351717)) (lf 1876069) (lf 100064886997046) (lf 918836583665827898)) (node (node (lf 106114751783085) (lf 891803990382395424) (lf 106114751783085) (lf 106114751783085)) (lf 62129454063665) (lf 864776896133988380) (lf 128649974677576))) (node (node (node (lf 1400971) (lf 6493929528659879837704) (lf 1400971) (lf 1400971)) (lf 35738356244535) (lf 3506485) (lf 737364)) (node (node (lf 12282159251) (lf 5682272791614206427148) (lf 12282159251) (lf 12282159251)) (lf 44535388921869) (lf 3473785) (lf 7527136372163099492404)) (node (node (lf 10846928735012479320070) (lf 828743700665794580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 57731273252903) (lf 9060401236) (lf 105558888218688)) (node (node (lf 12148170915) (lf 792723699739787300) (lf 12148170915) (lf 12148170915)) (lf 8121147447) (lf 8855464061865049227292) (lf 128650914381896))))) (node (node (node (node (node (lf 155653) (lf 112158239801420) (lf 155653) (lf 155653)) (node (lf 12550824099) (lf 90165322694692) (lf 12550824099) (lf 12550824099)) (lf 1693419988264484920) (lf 105564659515436)) (node (node (lf 81000833945388945089052676) (lf 8559964864919107715080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1581121) (lf 3473723) (lf 983124)) (node (node (lf 1220745) (lf 6272586616372495335436) (lf 1220745) (lf 1220745)) (lf 112713566560397) (lf 3416479) (lf 8855301945472603127860)) (node (node (lf 1035923583015338118) (lf 8560181044298291658772) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 128108608413863) (lf 9060679766) (lf 1080969471201968192))) (node (node (node (lf 1204363) (lf 1035953265466703958) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 7305793459875714990136) (lf 1499191) (lf 1499191)) (lf 3293449) (lf 125356405981236)) (node (node (lf 1187979) (lf 1044909887320227848) (lf 1187979) (lf 1187979)) (lf 15235375299) (lf 3342673) (lf 16107110512)) (node (node (lf 18143888187405) (lf 7453250294686092181516) (lf 18143888187405) (lf 18143888187405)) (lf 6107619411) (lf 12080734260) (lf 1026919679140855860)) (node (node (lf 1351104630041640972) (lf 8560117995003019984918) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66528037642313) (lf 125354795368476) (lf 105559156768832))) (node (node (node (lf 13221568645) (lf 1080992561483350122) (lf 13221568645) (lf 13221568645)) (lf 1515577) (lf 3326231) (lf 125356808634426)) (node (node (lf 9731940489) (lf 7453313342881852227592) (lf 9731940489) (lf 9731940489)) (lf 56630687899719) (lf 3318163) (lf 918828887084433452)) (node (node (lf 2617548835) (lf 6125012668180596998164) (lf 2617548835) (lf 2617548835)) (lf 1859683) (lf 1106040) (lf 1026920778652483638)) (node (node (lf 4228243495) (lf 747682205907861530) (lf 4228243495) (lf 4228243495)) (lf 129207784521898) (lf 819740898920677404) (lf 1053947873974894656))) (node (node (node (lf 1122313) (lf 6124985639985762959368) (lf 1122313) (lf 1122313)) (lf 1581243) (lf 3309863) (lf 704584)) (node (node (lf 46731190509573) (lf 6051198665889813790732) (lf 46731190509573) (lf 46731190509573)) (lf 12101532530700077023300) (lf 3285391) (lf 8486322028001467220020)) (node (node (lf 125906229436579) (lf 1044916484389994516) (lf 125906229436579) (lf 125906229436579)) (lf 1603336999258325028) (lf 102263910498362) (lf 918836584202731578)) (node (node (lf 132504104607889) (lf 101160438923296) (lf 132504104607889) (lf 132504104607889)) (lf 974931) (lf 1053928081825792028) (lf 125351037190216)))) (node (node (node (node (lf 286731) (lf 8855491109851092566092) (lf 286731) (lf 286731)) (node (lf 1387139475112869924) (lf 1044925280483409956) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 3162371) (lf 11543461932)) (node (node (lf 112710479126669) (lf 7305604282303086018568) (lf 112710479126669) (lf 112710479126669)) (lf 35737953509409) (lf 3277119) (lf 983126)) (node (node (lf 1269787) (lf 7231817308207136849932) (lf 1269787) (lf 1269787)) (lf 112713499443340) (lf 9060401163) (lf 1080962874132201524)) (node (node (lf 90068884532267569981440010) (lf 7305604289999667413014) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15503777959) (lf 9329115226) (lf 8412634137495366893632))) (node (node (node (lf 1597587) (lf 126451891093590) (lf 1597587) (lf 1597587)) (node (lf 31339772698647) (lf 1044936275599687736) (lf 31339772698647) (lf 31339772698647)) (lf 3244301) (lf 12080578612)) (node (node (lf 1433735) (lf 6789149491433807593480) (lf 1433735) (lf 1433735)) (lf 55530505183301) (lf 3473749) (lf 810742496698466348)) (node (node (lf 10537361549) (lf 8560081960708442816524) (lf 10537361549) (lf 10537361549)) (lf 1531270608053633044) (lf 12886007872) (lf 837769591886659638)) (node (node (lf 11611234469) (lf 738675003700281370) (lf 11611234469) (lf 11611234469)) (lf 131957033582820) (lf 6641602571436743295004) (lf 105561170034752))) (node (node (node (lf 11074183301) (lf 630578716770140168) (lf 11074183301) (lf 11074183301)) (lf 66524816023605) (lf 3440925) (lf 12885491776)) (node (node (lf 1204243) (lf 891787497708175368) (lf 1204243) (lf 1204243)) (lf 15436669062) (lf 3424613) (lf 1053936877918912556)) (node (node (lf 12013838499) (lf 7231817312605183361044) (lf 12013838499) (lf 12013838499)) (lf 15504023779) (lf 918833289358835764) (lf 864793387868880954)) (node (node (lf 11745452199) (lf 765696604417376282) (lf 11745452199) (lf 11745452199)) (lf 1974447) (lf 8486322014807327686684) (lf 1026932871938015304))) (node (node (node (lf 79174032212100) (lf 7231790284410349322248) (lf 79174032212100) (lf 79174032212100)) (lf 1581237) (lf 3522861) (lf 983112)) (node (node (lf 10537312389) (lf 6789068428839538032652) (lf 10537312389) (lf 10537312389)) (lf 129206375243971) (lf 3424627) (lf 837768491569725492)) (node (node (lf 810742502000967812) (lf 747678907372978196) (lf 810742502000967812) (lf 810742502000967812)) (lf 128108474179749) (lf 1035933476740448320) (lf 102262635151418)) (node (node (lf 1080969475564880016) (lf 127550328651808) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 679987) (lf 85767679016988) (lf 1053967664244621384)))) (node (node (node (node (lf 1106053) (lf 125352379449428) (lf 1106053) (lf 1106053)) (node (lf 12416622771) (lf 882796791798988838) (lf 12416622771) (lf 12416622771)) (lf 3318163) (lf 100067638165556)) (node (node (lf 6346382602072256233604) (lf 747672307484590088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 13356277955) (lf 3162439) (lf 126459138850916)) (node (node (lf 85772310036618) (lf 765688905285763084) (lf 85772310036618) (lf 85772310036618)) (lf 5302214727) (lf 85770967351324) (lf 98961818550324)) (node (node (lf 8633913991695749628042) (lf 738672807629848598) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 66527500755045) (lf 128652189565034) (lf 918839885153534016))) (node (node (node (lf 1409359877) (lf 1080989262411497562) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 909834882237677636) (lf 101717107957927) (lf 101717107957927)) (lf 3260687) (lf 12214501430)) (node (node (lf 2214731789) (lf 7453232278088559411208) (lf 2214731789) (lf 2214731789)) (lf 125907840311429) (lf 3408215) (lf 819749695819005996)) (node (node (lf 4228128799) (lf 882782498147827724) (lf 4228128799) (lf 4228128799)) (lf 65426780905495) (lf 13691347020) (lf 864791192066850870)) (node (node (lf 11879686285) (lf 84666556350490) (lf 11879686285) (lf 11879686285)) (lf 1925227) (lf 8855211860285916020764) (lf 8486529200181396406336))) (node (node (node (lf 73735) (lf 6789032397843495747592) (lf 73735) (lf 73735)) (lf 105565532897460) (lf 3277089) (lf 12885639232)) (node (node (lf 12013707411) (lf 8560172030501967134728) (lf 12013707411) (lf 12013707411)) (lf 40136939708425) (lf 3359079) (lf 1080958476085805100)) (node (node (lf 15235080355) (lf 738671705165398036) (lf 15235080355) (lf 15235080355)) (lf 15504007363) (lf 1035926879402246196) (lf 8486367067296275890234)) (node (node (lf 62126769446957) (lf 8560172040397571784730) (lf 62126769446957) (lf 62126769446957)) (lf 131957100691630) (lf 7527109337371195686940) (lf 112158239719496))) (node (node (node (lf 614411) (lf 675614713043927048) (lf 614411) (lf 614411)) (lf 1482909) (lf 3391797) (lf 131955086458956)) (node (node (lf 10256632915856606773254) (lf 7453151215494289850380) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 128656485138570) (lf 3375481) (lf 837768492777685044)) (node (node (lf 8412526040113556504708) (lf 792714903646765076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125909249589412) (lf 9329115208) (lf 1080966173204283450)) (node (node (lf 3959857203) (lf 127550328799264) (lf 3959857203) (lf 3959857203)) (lf 15168323762) (lf 1080949679992782876) (lf 1080990361923141704)))) (node (node (node (node (lf 1597573) (lf 128650914381908) (lf 1597573) (lf 1597573)) (node (lf 99517816152213) (lf 1044928579018293290) (lf 99517816152213) (lf 99517816152213)) (lf 3178761) (lf 112162266251316)) (node (node (lf 385035) (lf 882780298318970888) (lf 385035) (lf 385035)) (lf 13624729795) (lf 3457357) (lf 128658296356966)) (node (node (lf 1286173) (lf 891789696731185164) (lf 1286173) (lf 1286173)) (lf 12396716465226540187664) (lf 85770967646236) (lf 1035926877187522612)) (node (node (lf 24741897609229) (lf 792716003158392854) (lf 24741897609229) (lf 24741897609229)) (lf 66527500755017) (lf 105563585773596) (lf 1035933474257272896))) (node (node (node (lf 2483200005) (lf 8855491123045232099428) (lf 2483200005) (lf 2483200005)) (lf 101167352135830) (lf 3211543) (lf 128655075131446)) (node (node (lf 5435957257) (lf 792708306576998408) (lf 5435957257) (lf 5435957257)) (lf 125357547602052) (lf 3391835) (lf 8412580083304722071596)) (node (node (lf 10625612834976808796176) (lf 7305586274501646270484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 50033349713947) (lf 15301959780) (lf 1035927976699134006)) (node (node (lf 3288719399) (lf 6493992588950267789338) (lf 3288719399) (lf 3288719399)) (lf 1630361895557480490) (lf 810733699665920028) (lf 8634112159970596012096))) (node (node (node (lf 1122439) (lf 8559919828922833928200) (lf 1122439) (lf 1122439)) (lf 1414164371814629402) (lf 3162407) (lf 131954281152576)) (node (node (lf 14161207443) (lf 1044909887320621064) (lf 14161207443) (lf 14161207443)) (lf 57729796874309) (lf 3391851) (lf 6863008549512073887796)) (node (node (lf 55528894341157) (lf 81368021467156) (lf 55528894341157) (lf 55528894341157)) (lf 57731139264581) (lf 1053942377691824182) (lf 102260621770810)) (node (node (lf 132503030849709) (lf 91264834125856) (lf 132503030849709) (lf 132503030849709)) (lf 7583965233) (lf 8412580074508629049372) (lf 131948912214088))) (node (node (node (lf 1663115) (lf 6789077433839769534472) (lf 1663115) (lf 1663115)) (lf 96111964126363120197550110) (lf 3522869) (lf 15301640276)) (node (node (lf 100065692762246) (lf 675616915288408076) (lf 100065692762246) (lf 100065692762246)) (lf 42336231399437) (lf 3506553) (lf 864790090139303988)) (node (node (lf 10847144907794593103878) (lf 8560117993903508357140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13208400238713586335814) (lf 126452897726548) (lf 105559156654144)) (node (node (lf 12148170899) (lf 8560081973902582349860) (lf 12148170899) (lf 12148170899)) (lf 7986798679) (lf 1026906485001322524) (lf 131949449314376))))) (node (node (node (node (node (lf 286725) (lf 1026932873280389196) (lf 286725) (lf 286725)) (node (lf 12550824083) (lf 882795692287361060) (lf 12550824083) (lf 12550824083)) (lf 991345) (lf 112161729380396)) (node (node (lf 81000834017446539126980612) (lf 693629111553441800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 35738356228129) (lf 3506491) (lf 15301640278)) (node (node (lf 1515669) (lf 6493947545257412608012) (lf 1515669) (lf 1515669)) (lf 13758972100) (lf 3383707) (lf 918833285130944564)) (node (node (lf 1035927981061849222) (lf 909808493958610964) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15504007367) (lf 9329115222) (lf 105561169920064))) (node (node (node (lf 1335435) (lf 125352379449430) (lf 1335435) (lf 1335435)) (node (lf 31339772796967) (lf 882806687403638840) (lf 31339772796967) (lf 31339772796967)) (lf 3326217) (lf 126455917625396)) (node (node (lf 1187975) (lf 6789140484234552836104) (lf 1187975) (lf 1187975)) (lf 8338874188302428700867) (lf 3375445) (lf 6862999537914772619308)) (node (node (lf 1279039888305635340) (lf 8560054939110678544396) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14161559698) (lf 12214919222) (lf 1035926878395613236)) (node (node (lf 1351106279510409228) (lf 882787995705966614) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 132506789404901) (lf 126454307012636) (lf 1026926274868330560))) (node (node (node (lf 10000375941) (lf 5460866824533992112136) (lf 10000375941) (lf 10000375941)) (lf 35737953558581) (lf 3195163) (lf 126456320278586)) (node (node (lf 11879456909) (lf 828737103596027912) (lf 11879456909) (lf 11879456909)) (lf 98531217785703672605851654) (lf 3514795) (lf 94564040376364)) (node (node (lf 2886000675) (lf 6272586620770541846548) (lf 2886000675) (lf 2886000675)) (lf 6913040483) (lf 1138808) (lf 8855473083357955145782)) (node (node (lf 11879702699) (lf 6494019610548032061466) (lf 11879702699) (lf 11879702699)) (lf 16175161575) (lf 7527091322972686172188) (lf 1080969471739166784))) (node (node (node (lf 1188959098322862084) (lf 6493920521460625080328) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1532085) (lf 3195179) (lf 15301640264)) (node (node (lf 46732801187861) (lf 6124985642184786214924) (lf 46732801187861) (lf 46732801187861)) (lf 1663051) (lf 3482023) (lf 8855256909476329340980)) (node (node (lf 125906229502117) (lf 7305649324896429572116) (lf 125906229502117) (lf 125906229502117)) (lf 1603338648727093284) (lf 918839886428602432) (lf 918836586618650682)) (node (node (lf 864788446912544912) (lf 1044936275599491104) (lf 864788446912544912) (lf 864788446912544912)) (lf 974899) (lf 1080949679992668188) (lf 126450683035720)))) (node (node (node (node (lf 286739) (lf 1053954471044661324) (lf 286739) (lf 286739)) (node (lf 1387139475112869908) (lf 792724799251415078) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 3227907) (lf 128654404042796)) (node (node (lf 112711552868493) (lf 7453178234893030866952) (lf 112711552868493) (lf 112711552868493)) (lf 12953526449) (lf 3309887) (lf 15435874394)) (node (node (lf 50031738724379) (lf 7305604284502109274124) (lf 50031738724379) (lf 50031738724379)) (lf 13758922892) (lf 10470088732) (lf 98964100153396)) (node (node (lf 6862972516324592599178) (lf 891795194289324054) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1044962122311188646) (lf 126452897874022) (lf 8486421113790339317824))) (node (node (node (lf 1597603) (lf 1080992560946430038) (lf 1597603) (lf 1597603)) (node (lf 34638307680295) (lf 127550328799294) (lf 34638307680295) (lf 34638307680295)) (lf 3162383) (lf 102266795671606)) (node (node (lf 95667176423558) (lf 747672309095251976) (lf 95667176423558) (lf 95667176423558)) (lf 55531042054213) (lf 3490133) (lf 810742496966901804)) (node (node (lf 86321998758028) (lf 7305739392490930634764) (lf 86321998758028) (lf 86321998758028)) (lf 1531270608053633044) (lf 12886040640) (lf 864791188845625398)) (node (node (lf 11611234445) (lf 747682203089240090) (lf 11611234445) (lf 11611234445)) (lf 15638249700) (lf 6715389547731715719196) (lf 1026926274868363328))) (node (node (node (lf 13221666949) (lf 6124949611188743929864) (lf 13221666949) (lf 13221666949)) (lf 12416639157) (lf 3178785) (lf 112163071557696)) (node (node (lf 1543675923) (lf 74772159905800) (lf 1543675923) (lf 1543675923)) (lf 126457193447558) (lf 3457381) (lf 1080958476085788716)) (node (node (lf 15235063971) (lf 7305604288900155785236) (lf 15235063971) (lf 15235063971)) (lf 15772459235) (lf 98965106901044) (lf 7527136375461634375738)) (node (node (lf 1433771) (lf 8560054946807259938842) (lf 1433771) (lf 1433771)) (lf 1925351) (lf 8855256896282189807644) (lf 1035940071326974024))) (node (node (node (lf 106507) (lf 7305577260705321746440) (lf 106507) (lf 106507)) (lf 1581229) (lf 3178801) (lf 13690896460)) (node (node (lf 12147925125) (lf 666609714825691148) (lf 12147925125) (lf 12147925125)) (lf 112163810721930) (lf 3506547) (lf 7527109350565335220276)) (node (node (lf 1026919682631049378) (lf 7305676346494193844244) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 127558718603460) (lf 1053947875249963072) (lf 8855464078357723643962)) (node (node (lf 1080969475564863632) (lf 107757508788256) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1666396739890462770) (lf 85767947452444) (lf 1080989262411497544)))) (node (node (node (node (lf 1138821) (lf 1080990361923141716) (lf 1138821) (lf 1138821)) (node (lf 101716973740197) (lf 1044926379995037734) (lf 101716973740197) (lf 101716973740197)) (lf 3326211) (lf 102266661453876)) (node (node (lf 7526974222789667537028) (lf 792708304429383688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 13624713411) (lf 3342663) (lf 128658162139236)) (node (node (lf 102265051635850) (lf 828739301008474124) (lf 102265051635850) (lf 102265051635850)) (lf 62127843418185) (lf 85770967367708) (lf 98962086985780)) (node (node (lf 1417261) (lf 747680006884605974) (lf 1417261) (lf 1417261)) (lf 57731273498697) (lf 94568469331996) (lf 105558888316992))) (node (node (node (lf 2483101701) (lf 125352379449434) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 1044942872669454404) (lf 101717107859607) (lf 101717107859607)) (lf 3293455) (lf 12214517814)) (node (node (lf 5435957261) (lf 747672310303211528) (lf 5435957261) (lf 5435957261)) (lf 125358017388738) (lf 3424599) (lf 837764093523214380)) (node (node (lf 2080595991) (lf 8560172032700990390284) (lf 2080595991) (lf 2080595991)) (lf 1540295949585891398) (lf 1106004) (lf 1080963973643829302)) (node (node (lf 11611185293) (lf 882790193923620890) (lf 11611185293) (lf 11611185293)) (lf 199018786078794) (lf 6715425576528734748700) (lf 8634103152771341254720))) (node (node (node (lf 188423) (lf 7231754255613330292744) (lf 188423) (lf 188423)) (lf 1531963) (lf 3326241) (lf 125357211287616)) (node (node (lf 14161191059) (lf 891787498379329544) (lf 14161191059) (lf 14161191059)) (lf 57729796874311) (lf 3408231) (lf 8855464070661142249516)) (node (node (lf 12013887651) (lf 747678904554356756) (lf 12013887651) (lf 12013887651)) (lf 15504007331) (lf 98965375615028) (lf 8855301948771138011194)) (node (node (lf 11216124826914795126800) (lf 7453376403172240179226) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7584161873) (lf 864776895194464284) (lf 5772050504))) (node (node (node (lf 1155211) (lf 6051207670890045292552) (lf 1155211) (lf 1155211)) (lf 1417373) (lf 3424565) (lf 13691191372)) (node (node (lf 10256777031044682629126) (lf 666609716033650700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1679437) (lf 3408249) (lf 8855274923874838855732)) (node (node (lf 1026919682631049348) (lf 8560081965106489327636) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 127558718357668) (lf 1080976070084001868) (lf 918839882200711232)) (node (node (lf 3959873587) (lf 6789167521225479897124) (lf 3959873587) (lf 3959873587)) (lf 8121147495) (lf 85769960734748) (lf 126451891093576)))) (node (node (node (node (lf 1204359) (lf 131949449314388) (lf 1204359) (lf 1204359)) (node (lf 12416622757) (lf 8560118009296671146032) (lf 12416622757) (lf 12416622757)) (lf 3211529) (lf 12080283700)) (node (node (lf 385055) (lf 891787497707929608) (lf 385055) (lf 385055)) (lf 14161600707) (lf 3178833) (lf 131956831289446)) (node (node (lf 18143888236565) (lf 1044912086343483404) (lf 18143888236565) (lf 18143888236565)) (lf 1728595) (lf 85771236081692) (lf 1080962874132316212)) (node (node (lf 26941055082509) (lf 8560081966206000955414) (lf 26941055082509) (lf 26941055082509)) (lf 66528037642341) (lf 10469572636) (lf 1053947873035190336))) (node (node (node (lf 9463472261) (lf 1053967665184194660) (lf 9463472261) (lf 9463472261)) (lf 828762948696850582) (lf 3227927) (lf 131953610063926)) (node (node (lf 3288604689) (lf 828737102388068360) (lf 3288604689) (lf 3288604689)) (lf 125358017388676) (lf 3440987) (lf 8486367059599694495788)) (node (node (lf 1297054836638056464) (lf 675621313334919188) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 190221619183690) (lf 15436177510) (lf 1080963973643927606)) (node (node (lf 4228259887) (lf 7305649328194964455450) (lf 4228259887) (lf 4228259887)) (lf 15772442827) (lf 810733700471226396) (lf 8855473088855513284672))) (node (node (node (lf 1237127) (lf 5534689829625983565832) (lf 1237127) (lf 1237127)) (lf 1414162721943142426) (lf 3211559) (lf 12885884992)) (node (node (lf 12013756563) (lf 5534689831825006821388) (lf 12013756563) (lf 12013756563)) (lf 44535120437257) (lf 3441003) (lf 819754093060210740)) (node (node (lf 10773348923200854310916) (lf 882786895388737556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57731139018789) (lf 1080963975456096310) (lf 1026922976333332538)) (node (node (lf 132504104607919) (lf 891809487940616224) (lf 132504104607919) (lf 132504104607919)) (lf 16175145137) (lf 8855301932278463594524) (lf 8053751880))) (node (node (node (lf 1155085) (lf 7231799291609604079624) (lf 1155085) (lf 1155085)) (lf 11732417495893935505438) (lf 3359035) (lf 15435874388)) (node (node (lf 1237141) (lf 8559964867118130970636) (lf 1237141) (lf 1237141)) (lf 44535388872717) (lf 3539321) (lf 864790090273521716)) (node (node (lf 10847144912193109417990) (lf 7305793440084505690132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 108203214755541699262988326) (lf 126452897726550) (lf 1026926274868215872)) (node (node (lf 12550856883) (lf 7305739405685070168100) (lf 12550856883) (lf 12550856883)) (lf 7986798647) (lf 1035913684256079900) (lf 1080976068271833164))))) (node (node (node (node (node (lf 548869) (lf 8855473095452583051340) (lf 548869) (lf 548869)) (node (lf 6863008549520194945170) (lf 8560172045895129923620) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 991297) (lf 11543412780)) (node (node (lf 86321394720901) (lf 6789095448238279049224) (lf 86321394720901) (lf 86321394720901)) (lf 35738356162593) (lf 3522875) (lf 15704342614)) (node (node (lf 1515657) (lf 6789095450437302304780) (lf 1515657) (lf 1515657)) (lf 112713499443340) (lf 1105931) (lf 98962086887476)) (node (node (lf 8486322024707295297670) (lf 1044916484390387732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15504007335) (lf 128652189450330) (lf 918839882737614912))) (node (node (node (lf 1597579) (lf 1053968763756265558) (lf 1597579) (lf 1597579)) (node (lf 34638441930791) (lf 891813886658396216) (lf 34638441930791) (lf 34638441930791)) (lf 3178765) (lf 128654940913716)) (node (node (lf 1433745) (lf 8560027915313891016712) (lf 1433745) (lf 1433745)) (lf 1613893) (lf 3391829) (lf 7527082324569524437036)) (node (node (lf 1279039888305586188) (lf 7305703363693911605260) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 186922681647172) (lf 12214255627) (lf 1053941276905127988)) (node (node (lf 11879686315) (lf 909809593470238742) (lf 11879686315) (lf 11879686315)) (lf 131957033582820) (lf 131951865233436) (lf 1035933474257289280))) (node (node (node (lf 11074117765) (lf 5534653800828964536328) (lf 11074117765) (lf 11074117765)) (lf 66524279136309) (lf 3277083) (lf 131953878499386)) (node (node (lf 11879456905) (lf 8560117987306438590472) (lf 11879456905) (lf 11879456905)) (lf 13356253318) (lf 3375461) (lf 94566053642284)) (node (node (lf 11208532131) (lf 6789095454835348815892) (lf 11208532131) (lf 11208532131)) (lf 7181475939) (lf 864785695783780396) (lf 1035927977907241014)) (node (node (lf 11879702695) (lf 6789167515727921758234) (lf 11879702695) (lf 11879702695)) (lf 1974507) (lf 819740899725983772) (lf 112155823800392))) (node (node (node (lf 9740205138888510980100) (lf 6789068426640514777096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1532077) (lf 3375405) (lf 15435874376)) (node (node (lf 10537312403) (lf 6272559594774731063308) (lf 10537312403) (lf 10537312403)) (lf 58829979623499) (lf 3359091) (lf 819754096281436212)) (node (node (lf 125905692565637) (lf 738671708118220820) (lf 125905692565637) (lf 125905692565637)) (lf 128108474425541) (lf 105562445135936) (lf 102262635135034)) (node (node (lf 1080969475564880044) (lf 108856349278240) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 811091) (lf 85769960620060) (lf 131948912263240)))) (node (node (node (node (lf 548883) (lf 8053768276) (lf 548883) (lf 548883)) (node (lf 1387137825643986964) (lf 7305739406784581795878) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 3285391) (lf 131952938975276)) (node (node (lf 112710479093893) (lf 693629114774667272) (lf 112710479093893) (lf 112710479093893)) (lf 12953518256) (lf 3350935) (lf 15704342618)) (node (node (lf 85231410240267290920763402) (lf 738667307118886924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 5436465227) (lf 10470121500) (lf 8855355988668131672116)) (node (node (lf 8633859947400709554314) (lf 82468741054486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1908841) (lf 126453166309478) (lf 8633995066380284166208))) (node (node (node (lf 7158066364012550996100) (lf 128650914381910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638307581975) (lf 891820483728162884) (lf 34638307581975) (lf 34638307581975)) (lf 3211535) (lf 105565330604086)) (node (node (lf 1187857) (lf 7231871349203642138632) (lf 1187857) (lf 1187857)) (lf 55531042086981) (lf 3539285) (lf 810742498980167724)) (node (node (lf 2214846491) (lf 828739302619283468) (lf 2214846491) (lf 2214846491)) (lf 186922681532436) (lf 1105992) (lf 7527136373262611120182)) (node (node (lf 11879686309) (lf 765696601867157530) (lf 11879686309) (lf 11879686309)) (lf 16108036326) (lf 7084324429206577840156) (lf 1080969471202115648))) (node (node (node (lf 13221798021) (lf 6272523563778688778248) (lf 13221798021) (lf 13221798021)) (lf 12953526455) (lf 3211553) (lf 12885590080)) (node (node (lf 1812127763) (lf 7305793433487435923464) (lf 1812127763) (lf 1812127763)) (lf 44535120453701) (lf 3506533) (lf 94566053740588)) (node (node (lf 11476983971) (lf 693635711844433940) (lf 11476983971) (lf 11476983971)) (lf 15369789635) (lf 98965375336500) (lf 864793388674187322)) (node (node (lf 1433767) (lf 828746999200677914) (lf 1433767) (lf 1433767)) (lf 1925295) (lf 819740902141902876) (lf 1053954470104891464))) (node (node (node (lf 221195) (lf 666607517010395144) (lf 221195) (lf 221195)) (lf 1581213) (lf 3309873) (lf 125358016593996)) (node (node (lf 810733704834072708) (lf 7231790286609372577804) (lf 810733704834072708) (lf 810733704834072708)) (lf 128656552321162) (lf 3539315) (lf 837768492375031860)) (node (node (lf 1026915284114751620) (lf 765693305882492948) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 127558718603428) (lf 1080969473014235200) (lf 1026922977675739194)) (node (node (lf 1466419) (lf 1044942872669356064) (lf 1466419) (lf 1466419)) (lf 1859763) (lf 85769960718364) (lf 125352379449416)))) (node (node (node (node (lf 1204357) (lf 126451891093588) (lf 1204357) (lf 1204357)) (node (lf 12148170917) (lf 8560081977201117233194) (lf 12148170917) (lf 12148170917)) (lf 3449251) (lf 105565196386356)) (node (node (lf 7527046286980976582794) (lf 828737101985218568) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 14161584323) (lf 3408201) (lf 131956697071716)) (node (node (lf 837755303000948874) (lf 76969974956044) (lf 837755303000948874) (lf 837755303000948874)) (lf 12396576851988690042896) (lf 1035913685262712860) (lf 1080962874132299828)) (node (node (lf 26941055131685) (lf 765694405394120726) (lf 26941055131685) (lf 26941055131685)) (lf 66528037642343) (lf 98966515908636) (lf 105559156752448))) (node (node (node (lf 4630585349) (lf 126451891093594) (lf 4630585349) (lf 4630585349)) (node (lf 100617327796375) (lf 1044943972181082182) (lf 100617327796375) (lf 100617327796375)) (lf 3326223) (lf 125356540198966)) (node (node (lf 2214731785) (lf 7231916385199915925512) (lf 2214731785) (lf 2214731785)) (lf 112163408068740) (lf 3490135) (lf 864785691287486508)) (node (node (lf 4228112411) (lf 891789697402585100) (lf 4228112411) (lf 4228112411)) (lf 1540295949585891350) (lf 1106006) (lf 8855355989767643299894)) (node (node (lf 1433647) (lf 891797393312579610) (lf 1433647) (lf 1433647)) (lf 199018786078762) (lf 6862999529118679597084) (lf 8855464081656258527296))) (node (node (node (lf 319495) (lf 7305541231908302716936) (lf 319495) (lf 319495)) (lf 34638576050203) (lf 3178789) (lf 126456722931776)) (node (node (lf 10403111059) (lf 8560181037701221892104) (lf 10403111059) (lf 10403111059)) (lf 44535120453641) (lf 3457383) (lf 1026915281094344748)) (node (node (lf 15235113123) (lf 765693303332274196) (lf 15235113123) (lf 15235113123)) (lf 15772442819) (lf 918834388870463542) (lf 864793391090106426)) (node (node (lf 11216124835161333678096) (lf 891797393983979546) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 7584161841) (lf 7527136358968959959068) (lf 6040485960))) (node (node (node (lf 1269899) (lf 6124994647185017716744) (lf 1269899) (lf 1269899)) (lf 864793395117523100) (lf 3473717) (lf 704596)) (node (node (lf 10256777044239291965446) (lf 8559955859918876213260) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 44535388921925) (lf 3449251) (lf 864790089333997620)) (node (node (lf 30239724199971) (lf 7305739396888977145876) (lf 30239724199971) (lf 30239724199971)) (lf 1892455) (lf 112159515148364) (lf 105558754000960)) (node (node (lf 12282405043) (lf 8560054952304818077732) (lf 12282405043) (lf 12282405043)) (lf 8121147479) (lf 1080949679992815644) (lf 1080992560946430024)))) (node (node (node (node (lf 1335431) (lf 131948912263254) (lf 1335431) (lf 1335431)) (node (lf 12148056213) (lf 882802289357127728) (lf 12148056213) (lf 12148056213)) (lf 3227913) (lf 12080300084)) (node (node (lf 647215) (lf 909801896485847048) (lf 647215) (lf 647215)) (lf 15235342531) (lf 3244369) (lf 15436021862)) (node (node (lf 18143888236557) (lf 8560027917512914272268) (lf 18143888236557) (lf 18143888236557)) (lf 5839167571) (lf 11543863340) (lf 98964100268084)) (node (node (lf 1351106279510458404) (lf 7305739397988488773654) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 62129454227529) (lf 112160655638556) (lf 1080969471202066496))) (node (node (node (lf 10000343173) (lf 1080989262948466788) (lf 10000343173) (lf 10000343173)) (lf 101167352037526) (lf 3277079) (lf 12214796342)) (node (node (lf 5436088337) (lf 7231952413996934955016) (lf 5436088337) (lf 5436088337)) (lf 47833655337027) (lf 3473755) (lf 8855301941074556616748)) (node (node (lf 1297071879269629968) (lf 8559964871516177481748) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 190221619183642) (lf 15704612970) (lf 100063611879478)) (node (node (lf 3154468903) (lf 6272640667264605274138) (lf 3154468903) (lf 3154468903)) (lf 15772442795) (lf 810733700605444124) (lf 1035933475465379904))) (node (node (node (lf 1368199) (lf 5682263782215928414216) (lf 1368199) (lf 1368199)) (lf 12550758555) (lf 3227943) (lf 13690830920)) (node (node (lf 14161240211) (lf 5682263784414951669772) (lf 14161240211) (lf 14161240211)) (lf 57729259970569) (lf 3457387) (lf 7527091336166825705524)) (node (node (lf 10773348927598900822020) (lf 891794094777696276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1603338648727339076) (lf 100064887242806) (lf 1080966172667084858)) (node (node (lf 132504104607917) (lf 96762392346656) (lf 132504104607917) (lf 132504104607917)) (lf 16175136944) (lf 864776898415689756) (lf 6040502344))) (node (node (node (lf 42334217805837) (lf 7305586267904576503816) (lf 42334217805837) (lf 42334217805837)) (lf 11732417495893667069982) (lf 3391803) (lf 15704342612)) (node (node (lf 1237129) (lf 6051225687487578062860) (lf 1237129) (lf 1237129)) (lf 1495239061920104516) (lf 3187075) (lf 864790090541957172)) (node (node (lf 127005875298467) (lf 882786896194338836) (lf 127005875298467) (lf 127005875298467)) (lf 15638257863) (lf 131950455947350) (lf 1035933474257174592)) (node (node (lf 12282388643) (lf 828752496758816804) (lf 12282388643) (lf 12282388643)) (lf 7986667575) (lf 1080949680529866780) (lf 112158239785036))))))
set_option maxRecDepth 524288 in
private def p15171 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8c07d49099292048c4844ac7823a047c4764ac58396053c0c14ac394de2a02560c1c715792afe33d866d055619820abc3e107ce0cd20aac15502ae0fca55ec14703052aee1d9818e957305240c64363868e0d8a53fc2f905ee23ba538c05514e107b6027802e81ef04c453f80f683cf07b405381e6956f0d141b040d181a2045a0d5c1cd03552ad614d82cc857b0d7c24c84dc856b0ad400d82bc956701241818ab1852a0ada557c47b04152ab624d83009557129c264835f07ce0c9a554c1f704412a9e2698466890312a42404aa586a200ba0f0c351069e00ba0edc1db03c12a8e1e580ac954305240c74a9f868e0eea54ec321068104ee00b816a810304ec22780809537095c1404a9985de0bcc14a830c952f00e402a80b3152a03cc21c8426952b048c0404a7b84522a02208c139045e2a021c2c41102f50a7e1c283f2853b0a7c14e83f2821f01c40e0810e886701c40e082570865116e22d817a94db0a5c15b41798286108c22d8178949f00545234505869a0db2280c1c907ba07a227fc29900c913de09e8083089f10a4227447d852e0aea018c031023e11f2223c34d07850c5e223831689e3024c08d8140890f0a4c1634299853210821f6c48707d913be08d80ee89db10b424e831889d30dac15d44e5896e139a14cc45302790a5e14c829707e5138e0ca809289bf0c84154832688c329ac2308a4f14ad1116036844482eb015c0ba417d80ae05f2265c13114d900360de800c81e704c4079446f826211ba262c31109d10196029806480cf014c033417980ae05e2042c06d010904460378110858b0164162408180da0202174c07305d105ee02b817a81eb015407a40f780aa03da041c06d0105062e038818a897313dc25c44b589ee12d224cc4f709951036278840c885b13fc216440b89fe102a248c4ff0931121e248848688f7124423d446b892211aa260c4c5098112de26284b6895b131425644d989ca137a26bc4e509ad126e272849a899b139426644158a0a1052269c50509b1128e28284d2891f123c251445389c6114a22cc50108b10fb627783ec89cf13b41f6441589ce0fb2008c4150021103620680108817102c008447d816e014c23e4a7984ae04dc0e0827a94d7015c5354a57819e015453d4a4380f2295a0d5c0790355026603a80988303017c0c042f180f60bc20c3c05f030d061602f81848307017c0c1419380f2064a0c6c0790319063e03c818e947b01e452140fb80ba03ea04ac0750129024e03a8092812f01d404b44c380ee28f2089c0770225045e03b811685970184165448d85360b1a035c04100d511f653c806488d3139423440c3817211f201ec03d0186291a166c0610599118e261848c88230044208846281e703340794a8b881204fa232c14702dd10ce232818a832301e40c840a188660282222c44501092a0e249841a94fb2a5409f406980a601a20bec17d014129ae0df8a6a838b01e40e280ac85df01ec17741e183c202b2538c0a114fa03d2281c05f038e02b2002c22f0009127e18780530522127a274c053093f0b5c1624437886e0282237c05301e9111e20f849e885b10b4050417582ea05ea220c50309d20fb2211c053006a01920ebc44700d1003614381d6800b014c21184c308c605e4006800514e1108e029842308822a0a0bec46f02f9122e271848a892b123c24a444595160282217c42f0141043e12b80a1088a043a53cca790275299e02f8a6688ff140c23f4a95887a1142549c0c503620792547c075018a06c454744118986104220cc4190959299e0e38a668977140c25d4435886a0282253c503094d2a460f9820c951307cc1054a7581862a22232c0a114ea119222fc4f108bd29e6228841f89e2107a23ec05714f111b6282847c8853140421441d588da0752547c04701252a36280846488df11bc22f4a8780ae2a1a545c42d09fe109a544c075007a024a218c43101412a1e0a2817a950b01542074a8380ca000c0794a8180aa03ca53fca7d0141103e20780a0887b13c421e4a7d887a11be2788430881f103c2194413882611ba21cc4ff087129b602a8035016e29a60328447814229a420d443f89c6111a207c40f087e03ca22dca6d08b529ee09a80f294f300cc0324a7789fe116a249c4ff092511162228a758a0210ba539c13b014229a4226411580ee0452538c0f300ca29be21c8a6d89fe106a179c07b05e5136e28184da82eb118c0508413086905b60b6801902e929ae0a2817888db02842368a6989fe10b2533c1470301299600d802d02d5046603b811882a305440a983f28833106427d4a6381160c32239c50308e529861fd82c3066905360a6802e89d70c8419444b989d60fb2254c4f70951112625c85050891121626084c50909297e2528a5d8a0a12e220bc33505ce12d419e84170979296e19f83ed097a13dc2754a59866a1294258c505096111d627b847483bb078c0ee80ac94af072c0c74a55863e0c9a529c01700560ada0d5c14903560632528c45b09fe11b2527c4e3087d05360a5814d07e50b1e03082c6949b0f7c525c1c90159292606a832480d7016c063806a948f016c03542ed80f60bb2164c06105260b22522c16902c600ba0c8c1cd0321290e0a7818c948313d4264c503099128fe1738340947b037c089416582ca18a212cc1f504f2096251dc2490c79) (q (ReplayFast.packedGroup 6 0xe4041c0b30105057e07b805b00c2227446a80bf00b6018402e887f0262033402f88b102be04f4228843d0822232a0afc06100b6048c42b80a500c2016c00e8013023604740af809289ef048c27b486580c2016c44d88a1059e2272431c06100b6218c46788d505b6235a431c2d111a60b3c46d4861859e22d242ac859059e215242fc8b7059e22ea42ec05d00b621f4167888085a30b54168480180be016c45a80bf11251b4e05580a5051a06ce0d981e48afb0f74082425983120962285c01d0a130464277c269022513a6257847b0421106602e805b0211102e1f0840282eb05140ba4333922e0d9212fc1bf150d057e445812984ce045a082c0ab014a07aa07bc0f702be097c199805f00ba016c2058105115621ec44b8129110e033c20c81c311791066167805b117e008400982b705ea142402f88ab118e13844528143017e017443d8131062229c41618174881703dc0af805b11f10cce02d82d511f1097e0af825f01ed057e07b815f05ba0a9c030833282bf03dc030805f00ba014420c80b7020a13a4094815f144e26844e78a1105b201bc0678a2b09c227fc01a81430846106c21c840b057e11ba0afc02100260aec1ac80b700c2017c02e801d05ae0b844cf8a29141e04c427089fd006a050c211841d08421164229815f027a082427744e99002289214cc0b700ba2694502813105311066030810513c60b5c4f042998532108a199c10509d1097e030805b020a230207bc0f700c2016c436898105c2260c05d86d300ba24ec02f8969014a0084009895f0262138415d896506b200d40a18423083a108422c845302be057409e813f0412065408d828304ee024c478811f0336253412f896c81ef03dc16b82d9130e03dc16982d7014a017c02e8021002624f44b5897f12c202dc09884e10576259c1ac80350286108c20e842108b2114c0af815d027a04fc104819502360a0c049827711ea047c0cd894f04be25ba198c4030657105427940f780b6218402d805d10de1b4c435802100260aec1b380bf059e0b54188885d10ce007407b82c306560c9442f40f780b6017c431805d10ba014428580f710d10cae2c6857b0afa0cc4199832b0832100a42fc05b015602941d283f310be093c0f5886910ca0a1c29542d185a22342481c34b06dd23e608288c491870ec41d7834b06e5228e0e1800489d3289c1698a2489c3008400984e882530074009812909c209940774883910626dc090891a9107048c08e890c90e310e454040f7845e070c07b485f8426007400f820704c6094a429c84910c2211408f885e90932124425812111092126091811d1091142602d806d00e614244298303118521ae030805b10e20b54436482d80c2017402d888305aa21fa414c06100b6228c16a889c903f0d141af480185ae0b745114769826210b2369c0610da60b5c16e897c8da7018402d886d059e21aa287c50f156d17ce4dd8a908b230d2c1c645898026007c2c3c17104e205ba272c3fb09ca298211fc05f00ba08fa2c0c19304ce063a2bfc9d905ae276a2bac133050a29ca2afc2690125157609c80cd14f5146615183f289c304a406844c189b212fa1f0c3f507ee0f8c1f08405080e157c27084c10f5215fc2c08829103e0f441e6833f067a02b441682e505ce200428c85f3021a15722afc7a910520f3441683b704da1b4c0c4855d84c61da21adc47108f6105427e835b0805156e02f8183004a02b2224c1f5021a296a092c33f089204922acc2ad0aaf0d1c1af454987c60f945644539855a2aaa0d5c1ab088d14ce1b7836d009e2ac215ec347057a0ed228ec347098e134c1da451981160c22288c34706c2143e55784d088b7116c033422b8a5209bc288850f0b0e25242a4851d0a32162c2a4826f0a3a02a403c802500ee043449185930312271c4c4822b030226fa28cc949015201d401280770aee01fc28c81890b26162c08688f9079a061a28cc07500f201dc481810d0b1500c609780308a23157c287c51f04de143c2888559021a01d403c8077080a15741e3855b0312240c03f89570aad143e28f826f0a1e161c4a48957080a02a403a8079004a01dc28c85750b1201fc086890311f206240c383cd0b2114661e3853312b614640c4853892b702a403a802500ee01fc0c088f8924701ec03c844700ea009c00a895a8a7301ec03a807900fe248c173853891f3241c47c822b1201139e27389b9895a0c9a4acc4ad09cd251e4ac8947023e23aa2c3c58704da147a4adc2bb0615245e2668476922707c410645878b0e14a2482c953023e238a2c3c26f0a1e065400a802504d605ac146826f00f601e44828acd1226245c2c38257088e256c4dc4905832a0054012816b120a255c299495b8a46056c29d495780f601d41844945868e0d822c3c9130312161a489c079128a244c08f812112ad244e4a2807500f2239c08e8912920b01d403c8077021a01fc4dc8905032e240a28cc95b0a312b4e17383b495a30d1c0c483b6959f0b9c19e4acd8046005412880ee95970d1c0c482e707752b261948ac7841a26ee23d84ae937301d403c807711fe26e40cc89ba8907062412e83b709b2120a4e6c4cd06bd26be0c4810d1399251603a807900ee240c4d78123128926ce05480a303d1256e0868586922f01d403b890992122b1c4ad8121122d242648489b29293) (ReplayFast.packedGroup 6 0x4ae09b84328253070454d40f785b20b4207ac0391529003605e800c81e7072c51e40e3839a02b2061c15b034502e60fe8238816b0d341b740ab839a0f041e9409b809603ba040c39f0101025616b80b0812719ac1cb866681071994040c3a30d3101b615782ad0cbd00ee1aa802e8067053c52140218b2a168c0ad8596803f071c0c140138092024a008c05d0022016c00f88810256025403680f7105a017402d8021002621cc15d82b709c20d6417a8875006621e4146840c8067016c02e805f10ee050c18881bb0066016c02e805f10ee050c01d80bf014a004c213844d08ae1274041815d0632211c0ca81d309e100ce53b817b058614da00fc095002201b402e812b01ee02ac02f80210026007c01982d705b226a44ca898f016e0aec15b84e106b20bd44c981430846106c20e849108521164041815d11f606543698ab31336269c0cb831305220ba455d899680db017442e82d305ae2692028c321064d004605a8081002201f4010801306120ada008c09501ee04ac05c80b500be016c00888011166213403980510da622a2028c05b00be224c02881bd1159014609880cd00be016c02881b1027e0a1c456401181ee025409580b9010202d403680cd00b601440108013056e0c24008889f1052030c039829109c21b4c1618891112a00ec0a181bb07090046040802100260adc17a80f7012a04ac05c80b500da0c2402d80110136038c039806f02522232071c0bf02620c4402883db09d9026e07b8095025602e404080b500da02fc0988311019a014404d807303622a2c276409b80b61b4c45c4011812a03dc066812b0172020405a806d0622008400982b705ea03d415f80bf02620aec028809b034e110c22a80f3027a05dc00880e30a69069e04a82c3017e0bd418483110256008400e801f091e0c64202858d069610242b881b3049e0944103815e81eb02fc098858301ea110c24784050631030e18880cd00b6227c42580730da6225406081bb14e204e444c406d80be016c02880210026069c45a88a100da0bd415b406d807201b406681310166030c04141a780b6228442c81a70da622ea0d3c13100b62364189807300be22d40668051017a06ec207822f119902d6040802100260adc04080b9025603dc066809500be016c02882f5060606fc14681a7053202d445a88a10262048c0598857018710ac214843d035203d404f82bf018502d607b80b9025602d401c828d0156029402d801d03ca065413a827104ce021412981170856088c21e8a9703690a6605c809500b6216416a857d10b5069e14680ab014a016c038806d109e069c0f241bf8a0e020418182f50172025407b805b037e228444a884b062220a40608299026a142c44242998072016c02f889303760144222819d09c222420dfc08106060bd405c80f7019a025402f805b00a2007409881bf10b2213442880bf037606c409e811b022621220dfc13101ee00e405984f6836b295c44241b3814a004c133855e835b05ac1b940818172025402d808100da01bc42a8129111e0b3c4444081812a02e40d6805b0102217c0dd8865017a04c407b80cd00a206c405c886500b6020404a885f017a04c40d9813e835310ec0d4842e8367016c05c8081012a217c432828703660b3c46441b390ca0a1c02d88cc83631144226843d085a06a616080f4810302e404a80f700b621944318131036606a408288c3032a0a0c0d888550072048c0598080836702e41ee8862835b017c02d8861115d06a605580a503d102e604a80f702560b4c16b82d9017206d416f81a913da28d420681b30b1224cc091829883530b5c16c80ab014a017c01080130576103450a89f3035a046c09189391566024c5498a390352282c0398313037e286a0d6c1310359103605580a5020a0e940f2827504e2103420880e50a2a0b0c28b44118af20b0c2bd440d8a9a0b0c2a942df8066029402f80210026277c5108a1f141a02dc09882bb09c20d644fc8423028613fc20e811b0246116449484e302b906d612885350a420394137850c817302e416c82d70066033402f8065083610e40da8a15082228b20dac0b90066019420d82d705a6017c02881b509c2141c29b8a1313da0b040dd8768836b02e40198065083629dc21c80cd00be0b7c16b82d3142627b450281bb03690b7e06680b90066019420d8439083a10a453b82d700c2017c0108013056e0bd416f857f026213fc041811d124204a44e142df8376104416b89e9140606d62378143058605ea0afc32507e5030e01c806d019a04c404180b30856109c21e840d085a05dc54040b181620b7416f8a36816328bc1708a30812b057c030809513c2030c4ee86d300c2246c058805d131a017c4ec89e70272228a061c0f700c2017404a898d019a017c4ec815f0186106c21c841113cd06b605b803309fd02560af80f700c2029402f805d00261064210811b023a114c16e850b110627044e8809501260c0c0d681b513aa27244de8073061e262c0dfc1bf0995114e03089370252275a210c15f01ee02dc019806100ba142c032842108a604f4098812f1315106607b80e1003a01f4091841904d20464096441982be144c28a851b063e0fdc19a84b3096e129c27d840305be2952095c0f701c21062094c0a5003a004c0958129012506ce05580a50365020e091808290af))) (q (ReplayFast.packedGroup 6 0xa1644088f5015e0c5c24388f1093e0b5c142431791ea02bc4778a7f006e0b7418b406380c60322142ca8300d109ee476823511d6073c11b888101f20174111807b015a02bc470827b110e239a13dc285026601c40e080a10aea122c08d8a7904f6237c12a8116910f0f04150488580e20704218488191ea0c4418788f1091a23ca0f6c29703d921fe09880ff11b90c6e216831a909306dc0dc81bb11ce2124472431b889a041c475828b027d030606083d9063505d6038817488b70c4447a40bd817a2382097c8df025e2382005c0010016116a002c00511b921f640088e690f72b14473487591c221a609988ec816f02dc47046938d26251a433c323076d0bf61a283b685f71e5c3c388590f290bde17b898505f623d217bc2fd05ee23ca094c129071615ae01682cc8a83006c166453f809a03ba298c4070cad14a63be84070fdd145606e8116885f185c2178654859f0b5c16788d2878b14cc15a42098a8a15041e28209080e0f242b5420984d615041368209078a0054012816b063214f21e2c545073614c2104c8750a3e14542a085450a7621d400a8079004a21ec104815b02e6219c29683c50a7e21a41318529031210044fa4869849e21a243dc5150a5a09ac29148758a2a21d22a0c5310a8a0e8c2a04879849a2aa243bc31f065121d6136852c8adb101c1e3856c8adf005401281708a2b101c2a24467880e10142b743b785ce145419e419f833e06241db846681630e3c16c80b090e724144a04121921e26ac090895290df0484488484f9106213a1aec8e306ba23ba436c0a3149d21ae03c807708a521a6131886490cf14f429d83950a612196136822a90c71a2c125865090c30fa4105485f8fb610143ee40bb817600da42ec0e50bcd1eee37e80e50bb11d4e0c4825c81a707c4288409981a600ba022c04501311af635e87bb03121d4a42dca55063e296242cc323159d1a4e42c8693024226c242cc1230d25215e091811d12012156155835e90a32144090811d1231214648581231369213e42788f0909b2134472484f92be047c4a6484d9286047c4aa4693922a04744834397872e1a6435183910d3d113e34c857d0c550e762028696872f0e7434b83970d250e761c9839d0d3905062278140909700d4033415582aa0632424c14f0702060a423c0db01f5096e0fa825a905b04c453e8a80905301041b681709003053c0e581808fd71fac397824b0dbd1fae12482470df11f0607289128f4705fc0b54789809e0d3a242c485067d125e25384968ed30b4c51a441583e61052094c38b0b1903d609b8128816702cc07a403785ba00dc033473b81ca2a42393c049009a04b2185c07500f60c2a392c0f904791c8e1a8816106dd1b4e100811887b70d441ed419f8312067a27ec47b09fa100a286c6f905521bda1a7c07b069d052e1f7814b0a1904ee014813a869f0a5401742f185e20d3c14a837287b7006401683da8d7f08e408082408877130421d88108c7b192c1258618876f134c1db41b383661c9a2c4c5890ca112de25b861c8c170b5417088c08a5f03ec08441f983f207ec01741ff83fe08040174011802214ba2c6c1cf03051626125861e81ab024418440d381a603541f9458381b60902271c145025507ae0e481ea89c3132c270862a8997132c271457f95320c22199c33304150a6620282988afb056c308457b868e0ed22bcc3a1073a19a22b8c4f50805157e1a3835a8ab3101c20286be8aa710142a6c4070cb514de190831f0f4514d620284070f3d0d8e1b1805088d711ac0d2451b855e0ab43e444c186420c8c4074353898228fa01dc35300750d6e1fc835a840f081c028435b83e2091c20a84e706b613cc105835d080511c627f84708a330abc15687d0866f0c8c19b833e86c7081c1b14517868e0eda235c46b09a111d60ad8510866f11d419b42a185420bca28ac4c10769144e016832485ff0c5417f450d86da013c0b5450b85ca0a9c18244ff94ba0cfa27dc2a914a90dc61a5837089ef0c8451f42b7803200b415b44f18ef60aa43c444ed86960fca274c67d07361982271c6130492185a0aec3f907ea1cea047c08f02b9138631f82450cb9132e12582470c5d12de125864e896b0d241db449d87f20fdc37042058c520e8c30c4203840608140174491838605e2247c3f104750e36163838c88eb12d425e446f88de0e741d187ea88df20ec1d087f6836706cc3e1445982b6182a22bc34b074a0db222ac40f06c5114e0fe826088a30c7c15685591372133a222c32108770c7c4104433855e19d2217c15b0c0510a61578aaa884f092c32a4421958e0cba1cfc39f099d107639183950e4910661ba836f05662a92208c1f10415103e48b8210881b10041b043eb87421562180c04701310a861508518835b00b400d81ac854701fc18041ad85460a540d643db856e0dca1ddc3eb06590e7e256832e870b092c32c435582b2082a18cc34b074a0dba0bbc0e502ed0ba61578a5485bf0e6c34942d1848e18f2160c39d073e1fe215fc48504b90a6620387c084a70a8c1794207895a133a089c0d70225079627a8473094e08340dfc3eb065106d61908a9d14be0c9a0d9c24b0d4106c623a84bc83530b0c1bd41a783e625620d1c4b909ba0eea0bdc2ad14a905de23d891282bb0acc186414389d20cba09ec14f0396064a087c137021d) (q (ReplayFast.packedGroup 6 0x1544778317006e23cc20f80ab025501561b583aa80170014057800d108a070c470813311ea0b5c0054043800a0034422801d01f6014c0218377050a09ec4794005800a01541ae88dc80ab0164478806100aa239400e80fb0446017420d8a7714d6239c03c80e280bb23d402c88f1001a211405d848711dd001600288e700f20164478806101c5001647a888100b223c4002805511ca06ec0068845017a014c038817508620ddc20f80bb059223ba02cc8f5000a015447281bb001a211405e82d7062201644738079039a02b402e88dd06ba141c02981d680b3015447280710622003442282d7000a06ec05e805310ea075a02ac1cf00be015447b8209015901561c0855a800b23a402c806100aa001447b81c9015a0dfc29e405991e2015447a805911e60034422849f092a109416b856b00d1016647a805900f6140c47288f1062215ac006884500a60724056810511d9016600283dd11ed015600288f700aa0f740f54055800a23dc1ee800511ee14040ec88f500aa0164478405586ee018405680270599001602a800d108a017c472805d016e23b40e1800480df05440c140558412292a006c06f001a0284474400d91ea01bc02a88f70412016c1ec800d039e02b2037c05511ee031c47488f507b20a6c47882d50622238403780c0801b239402a88f70412016c056805511ee0a6c478837911c2073447388ed04be294400640a180aa23dc104805b149501be2508413001a23b202bc541148d015602a82f711e1015600e805500de142446f405580ae23a442480ff11ba0154470813111ea15ac188831a80af21b418340439582238c01a88e111ea014c057886900ca107c562888d111e239a011c223046a08cc46e800711d9001646e81390009007e1a68372803b00ac06b88f1003e237c06e80df003a0c4c479812905e50076021802311ba0d74476802311ba0284472801d019608bc02b8a848143238405081cb11ce01c400e81c711d202f401188dd00aa23b409c842d089a0a1c09c813e8143010c00f88df01be037401188dd003a032c01488e1026206f402b80f5030d015e015807100e6239c47983c105e5007e00f88e50046237409a806f01ae23c400e80cb008623d418880d91509007e01480a100ae02f400f88e880af0284087802900ae036a087c0d7032503d61118a84814302841c088f681b7008c46e806f026a032c00e8a84814323b406b88f108b6008c06b81cf00860ddc46e813500de23c402a801d086a10dc2318495014223d416a82c5052223cc07a828111ce09541e0813c81b308bc47640d780560b1a005c00b02f9028601481d480af088c0c240238056036401182cd11e1008e01181cf11ca23b40e688e700ae29ac113810111d5015e01181cf11ca015c06b88df11da07344738257028a072447480bd014201bc00e802b08ba117c546843103160c4c1d9810e81b3008c0e788e5039a239c0e488e9017a23b406b88df01b603641bb829f022223c2087c2f311e5028606b812e804723b402180d711be008c47280db01b200a40508377053e23c4088810f11cd044609b801d0056051412b817504be0c4c22e88f3151a0bcc1d9818a821f0f342c040a18086035c46f802311ca00ac0db80a111e6071417940a18056010c06b88df003a04dc01188e500ae036406d81b70142122c21f80cb005207042c088e704ae043c07a83f3022209f4118822d06860cec25c844b0512049a0e0c05707660fcc1df81c0838b015c1d983c10383138c47341b7859a064e22d88f08143010c06b88df026e008c472805700de036c06c801d014223d4188830f11e223cc14f8ab482530ef41f940438ad623d2011c0f90045007600e83cd008606dc0148182804700a40c0401d836e00a400e81930382239a00ec023036e0074021802b002e00a41018129030606f61c383f2825300ac011801d002e080c02180df0067099c0198260808723940e188ec801f04e420f80550ad62214473841b09260024007842d038606f447288e9008621140e28ac48087053c56283810085001e09c80550ad6000c003841b083e124c21c8a81001e04a44788311098a22141bb887a800f15ac01b88ef052e019c16b82e111e2222447b40038272001c00180351502238c2218ac1092a07161bb84c5111504ae44288e680b30ddc02c88e5038e156a02cc377062215ac02c81c907a60ecc4768105038a02b44738077028a04ac46f41058386017446e8139045e0414141827f0912122c21e838b01410c1e0e4888685370a6c47b82f786fe0b2a14dc2c705360a4c47788f5060e0bdc16d865e8ad702fc4704371900201c447341d5844606020dcc1b911d207542b5435d82622382021c0c7038e060c52388f70082010c1b8804311de01041ae866505b623d2425c23707e60a5c06d83248717002454041d580e20e2c4788059070223dc05780a70146212c422888711ea2384474831107b206e40cb887f03a9212e1c588f1070223dc057803505b2019c20d88f510960c44445c38b11e1212e47080af00e2212c0e0c1c111d9212e0298869085915ae47a888d015e031c42288e111162394053884b11e215ac0c1484b91c2031c422813100a623d405782d71096107c447c88511d92236187831111e62ad4478488b8262228c476488987060b32443c05b018e02b208dc11b022d) (ReplayFast.packedGroup 6 0x1ae08e80a7056a042c157814300d60b9c17783d51465050e1578141080a1fe20a0c2e7057904e617382af0579029e1e6812110be0e5c08580a7055e1f9c3f98207103d029e09c82af014e081c08e413d8052144a099c1330ebd04e620287f4826710143b0412387f60d141f641218fa610143e8411d880a1fa208dc4050fb5042e3f784050fd903be20385d4819f1f7421987ee819721743ee40ab855a0d1405540118a86032c00880cf048e09ac29040cf848608fc29240cd87760832065c52b080e150a059c2af0149029e1a2839106bd02563358699072a1a7a040c08111b61da451b408587ea0fe431c4083878607340aa4081812a032c46b405780ae21ca035c46f107a0b0442140578242048c08e88fe808324c409189e4807f00fc2bc80830d2d00fe35180810cd500e638684050e1500260208147148e029c55e800900ae0e242438041007d00260a38041001200e40bc8041028e291c00480a7157a0e1c1c0884b007f0db42c340398082051c0048a47014e2af40358171070205340b58039007e29b41198133051e016e02d8783080a1e1202dc40708121fea01fc05b0082051c0048a470146029c55e838702e20e040a6884b056207fc083823a807301040a3816b020e09b4020814702d6099c0a3803d00d6010452380a7157a05ac0b88381029a04cc004838710960654111803f0072021449c89a9152e27ca042c1950446021409e80b313422a5c49740b385160612042c9df13c60f5c0a14039808205c40b581950446291c057806b007a02cc01c82d5019a061c4f040399322279448e8039019e0214215843d0aba27aa067c2f505f20f144f840b3808205ac0ca8223007a02cc06782d513462a5c49840cf933e2a5c49640b3808205ac0ca81710446291c057806b007a02cc16a8187019b05144cc40b3844602cc0668a97027224aa059c99d11fa0a2c0918141016500fe0a3803d00d6010452380a7157a0e040a68009070e212c11180af007e042c08d810301de258c4bd893f019e25d208dc041148e02bc0358103023506160a183a30cb9046e49e896112e6033c4bc40ef825a0b5442789770236166a01fc1470082291c0538abd0702053400480a3070e03bc02d829703da0fcc01f80df030903be0208a4702d6028c02d81ff04ea14540778184830f0f640a14185929a254416a894e820b0a2c082414593ba249c0818144801f003c09a8118819f0a2c067418183a616520bec6350ca20924345417b880a196a0bcc1f7049a08ea0bac3230f2d059631b8699049219520a7c7490f8a09e43b9414d808205c41a58828828b2a5c4b841438d46196c1258164827f1a8c30881d30cb904f64cd8a971251033e067882c82730a2c416413786920eda09ac4ef04c10266079823880af22241c1802d00ae029c0c140098012291a01fc05b007e0262073c0e70259004e1ef8309018a004a011c2af073e008a009c30900260c12038c323021a01c2099c319074a06bc1ef413194aa125c171412f84ea16a2095c395068a215205ac3af016904a64dd84ea81eb043407a41278dfe16e408686e8822709e4089411b8b52092c2cb40ef8056006c0774113821a0c84088c48504b5043e36d85c101ca1caa082c0cd105903fe529853e81f717cc27540f584f2096a071c3ef04750376125861a81b70cbc4dd807281b326ec10740d78646105a065c2d5059d03062b68466817b0e8416f40bb891a0c22025c04b029902961a28393014a295205bc2c310b502ae052817a8067044c01940a5939a12aa046c08d0afd02860ee828e813f03941974049856a0aec0248308813b06cc1c286268137026c381872904921b9204dc09b0e62092c3a4409b848a091c3e240798276026a039c1f3041d01c61738353076901b6086825a80d307d4220406782b61324239886106c1019628c87db05561ff2031c2af03e60cca02ec3930a1d016602c805d0cdd018614e82c680bf00a401682b708320aea02ecabf00b20aa4332405980da2afa02ac0e50285014e0c484b4808700b40e6818c802f00a400b816e806f11ac1b0403583be0f7a011c2af06bd00760fb824d01da0882001c0031256247c0cb8924801f07f4369400d81ca17cc197400b87de08e2003c349033d0016547826f1525000e0018a17033627ea001c19d033227da000c0030446010c472800b11ba0004002803714ce238c0dc887c8007003400280c911da001447a804311ca002c46e800d108a000404f809d015e000c032841b001e21c2000c881000a02bc00688450016237447681390002228c4724001800200344228007006a238c0a380050013029c0c04007801623744768139001a21140298005015e29a4000800b11ba23b400388e5045e149a003c371000323b402188e5000e0004477801d00e2239c0a7807311e60014052878911c60024111800b11ba04e4057800d108a2a0453784228003001c00480010446002c46e8139000a02bc006884511ea0b745618066800f23d4006800501920014057800d108a014c00588dd027210c421e8223003a23840118a57000e23ac46f81fd023615d2021c00b11ba23b409c8005015e003445188448017002c01bc00d108a018c002400b91da001447088f5053623c400e80fb1102088c057800d108a014c099804311ca070c0bc88e300160ddc1bc88f707ba)))) (q (q (ReplayFast.packedGroup 6 0xa41fc840309ea0f2413481b70a6e11040e9c3490cad070e139802907f2100c27a84c904ea070a0dbc1f1036d072e4618374838f1e7c05087908057176c3a8802b03ea097408687ac838b0d2403441c38caa0706217894483771e1c1738796836f07d437441b385ca011a05ec24f051d025605e809480bf009400c805e832f10140cb419d880e1be20bac1750f2905c63d288770f31046e0fa875281ef1edc1c987bc818728ec32d40b1863e0d6a039c84d10ae21bc4d6403584921902014c029006a101c135864a808f07d40b84029873600d4014826b0a6100d60148093008e01cc1c78407006a192a04dc0e5084101ce023802904ea06dc274839b000a18e41cd85a5013601ca023c0470162101c131864a8163011c014809b8736101c1318656808f02c4023826f0375011e01481b70162026c0f88247017a13a4104838f0b3a03943e0842108f20a9c256837506da13ac09d8079024a011c000830d0cbe01fc36240b1805206dc2748005073618e4203865700e609bc2d240738c8a01cc346409b800a18c202ac0b101ee233c16d88d48073182c46282d9144d00ae35d87b503121d42014c3c90052046c01483c907461a02014c02b079200a2015c26b079200ac02d802b079200141d1809b00720f2401583a3032d00e61d183c9033a0d2c002838f080e1cc44818159082211e425681b314aa030a015c26f079200ac0ce8005071e00e41a584050e6a179412381f101ca06cc210402b84de0f24102838f000a06741e483a308020d2c01581590382104423c84ad06da0a9c02a80510bed07062e6805503670a9c1b641b18e760394053c0a708f106861fb83f50e3506561fb83f5080e1e9a0b4c4070ea90516202819481871de41d187a8800b0014061826b0051030e002809301860514027838f027204040bf816b04da0014014414582720d2c1c7836c81870014061809282030d2c2c882930719030e09c802b871e240a014c4070cb60e8c3254005827208241e4800503ee07040b181690b1a051401580c2800b0704014804f000a0adc0d0816a805304e41e4838f06da0f2c0d98101036100161048139079200141b4804f056204141f98325005216342c14005879600120dbc1b70c31070609c83c9071e0dbc1a8858d07de1afa0ddc4070c9506e61e981cf048100161c783df000a0c32049c1b9012619a20dcc3a307361a72061c24d0326030a0dbc39b0c4906ce1a8818300150516104838f024a05141b641b187de0d442c682408297052c1b741af8f661e643d287b50f161eb418f813683470d1c43341a184120e3c077c0ef07bd067e2138622805b00b400d816e8273067405ec0bd027202f4332419d879200fa0cdc0470259005e00b832480930124182419987be03142bf4197880e1c0a0cac4070bb905360a68a9083270804392418b880a101c3db418781f200ba06cc31f01ca036419441858c960924318417983ea05560c4815482e306240d1415585ce0c8c08682bf068105360868470828f131c2698516817f07cc23a4097879a0642035c06b04c602fc330404b818a025a008c0110095017e008805e8077004401d4145802207b2099c0110f1104a60088a4a824b00440f0412180222a8a08ec011069d042e00881f8820b00440ff40fb8022080a077c01103b5035600881dc8197004452640c380222912056c011015900be008802e817f016c03580d50efa1e1413485d5017e099437b877b0122030c35b40bf8eea0abc3bc80a507921dfa053c4ad10ed02862148570812300444ab83c7011a2a8a035c06b0cc101ce072824701f501ae04880a701de0414135806b0fc61b142f0870702b603940398479095a21dc3ef406b812209ac08280a701de01ac3f786c70e1a032c0ad812880d70c84048806b021609ac05380ef020a199408e80a10242091c07d80e5078e02fa090c6b10186170a08ec26b0cca0c842dd80a10dba0fe4224834507921c22050c01112ae093c050410584de0242077c75d0eb61d8435a826f0ba2030c13586ea8187056c07284eb095612bc266847b041e08441f4840c817f178c2dd855f0b85029e0858091013300d41e483ac81230474053810b00d602441e380990a52048406184070dee1e0405f86b681871c3436387f9017f056c0c48363054e0c34182807d05ca030c5538a9e81330f1c2948121064209cc077810d01aa1e143c086b7031204cc39681f70afe01f41268099067e049408a8779097a12fc4e389cb07ee12a423480bf066e13ac08281a081ab101c335409180d6042c05382710122048419080d501de043407284eb09fe1292077c0ef0bcd035638684070ded024604880d5078e2a62053c0a70ec104a609480728287120412d413383ea0d1c241410b90be016c085813302821fa4190826b0e1a09b4363815b04de179c065810d067e06c40394141880a19a2035c06b02821f243ac87c702861dd41e4814706421f2c3e987cd068a0fd41e381450f9d051e0f9826b0e09051625c84dd0a2e062413686c28287101c3e9414180d60f2433281410fae1fa428d87e5014a1f7a0a0c665078e05043ec8347076e0c8c3ea4141864205043fc8347076d050609c82af02820abc3f880a50fc104e61c9866682431fa4203877a823b1f742038776814f101c3a5406b8242217c053810b00d61f9c3fb803f0271) (q (ReplayFast.packedGroup 6 0x2dc055802d001203a4076801d08c9002600180ab016e001c0fb81bd002e02ac05b800703ee000c004824d005a007407c8108805b02ac1c080b6803b0d2c016836c8007001c13880ab01e607dc05b887901d2030c13581e70762007403a82090006147a00ec0b7000e21e40fb801d01d2030c1d8803b02be01ac030810300a9030e1a58142816f02ac059c58d027a0542058c153024a02a40c140ab800e024e12681f7047100b61b4815e802f00b400b4083828e2512003c265000d01b62a9806c80cb0f3c056400784e609c40034041808217ac19185ec800f09ac00383c9000e0f340158191022a079c30886a10c9216a409f8691031204344e240498cfe1a54338869b01661a1a022c4050d01001e138800680830c8418f85f0800f09ac003401b80361d041fd874680370ff41ff882a800f006c020800703f6084c10c857f14ea14ba020c1130037006c1e380ab00360f1c020401b84d6001c00d821707de0dcc15982b112ae042a00dc11300360c04003821b042a07ec08b83c700da101420385dd01861a4a00dc00702260fbc041801e800f09ac02280070092038403583ad0036004c1e382a080370f1c015801a808b001c024804500d60ea4076847d00ca00f408e4065800e03b4024804508fa0c32022c0d1008a0ad408f80f700ca0592024c26b000e03b40748049043e255c09281428093044c1e3804880db05543514049800e011c0b1834d03fe03a409981d6808f0f1c05a4007808e08841358007005a01b404983c705e60122049c26b000e053c036c0ab008302dc07b400784d6001c1e3802b0d42197434f868b0c7e1844324868306920fec0fa8259088a0fb2003c0470442056413580410056001a020c047044206ac172826b00da0ebc28282a7060602c41d78093008202de20280c28083079c4bd8a1d0082169c0c0859a80db011c11081ab069a0772023c0b700da0f1c0238957075a032a0a7c3c7022700ac30886910d4216a4345863f0c9205e433a40b780da09440f08047043a0f1c0a782a702261e8439987bf0f5602dc3c2414f86e6094c18241138d221a0c2d4863f02261922058c6910d0616a40588648808f01b40f083c70c221a44350869f0c7e19240ea84c1029e011a0f0c25101eb0f1c015406d84a2078432e825103c203d4204806c83c3094407a824301ed001e350869f0c22192409f800681eb087407a41dd875e14ca07ac251016a00ac0e582a701ea0556204865c808f0d24023414f87ca05541fd83fd0e81050e0af837282471d5c204877280db21044188773103a20fc3a4806d063e048a036c5ff0ee6053c3a4806d107102ae0358397028610243dc87bf0f5602ac3d04143903a20fc15680f58bfe20c43b9814f103a1d2441c8a55021a050a067c1e1019d006e0f0801b040a07e4222832d09561294266846d03ba04ac07a415582aa1dc208fc06b03c2047a07ac7710bfa20dc07a8746823f0e5c1d389350406274c08f89ee840b201441e876f0bf61d0c41a86d702f220920aac5fd105620dc40481550db1080e2fe85f50bde02ac2fd41ff87860f3c55c41f98e7e2044407881710261d9c0fc84c1024707d409141f98e7e206c36782590ecd006e36085df0e661e4c3d587570f6205e43e14019803600641e7818d05da0f0a0afc29702bd020e1f88083052a0bb20f6c015004e0aec185418b87ee0fd44114065880a101c3de87a900ca02943cf4169880a05a207bc18b080e03dc202875481ef021420287310f5e1ef407b87a903ea0c8c1a2832b0815021e04380ac83d7101c39741dd8eca1e4c39c86c904b220320dbc3f1036d010e1ab804303b907860f0881305520ab440241e185560ab43ff41df86ca2adc157880683bb0bac1e141db880a169a0ecc4050c1d075e1d7850483ab06d43504001909e214c16988510002075408f894a83ab2574169895e823b0c1455a805480b3007c08e844680630164018404d809a0aea018c9ef13a624d401888d2816f0ffc05b41c3880a1cda0e0c05500d5020628e894480ab015404040398072231c51582d7145106de1f782a4836b19d417386908367128c252419987320c541548130830b132426d85570a1615ea0bec3f507ee1e9a015c02b080e18ba0bdc4f302ef0d2420a402b880e00ac32c40b1821a06d2034c17709a100d63cf87830f22137c3d7402b880e05ec1fc8029016200ac0c2817d0c9e0c7c1e4865706920b0c1388603006a295427384ab044a135c1be403587f20a9c154864d04ca0c140d98034805700ac05883f90052100c138865109ea136c253864f063e2954153845700d20664132830505ca0ed41dc83490d79066627a84a709f61932034c3f90efe0d2403482650e9505d617382a281631384014819907f2100c27a84730c9e166c3e08616805702c40b2802a816300ac327817d00521144035402b816206641fc802902ea100c27a847f04e20994015417587f200a4327857109920fac03541718a6e05d2058c4e1033202c438085db0f3206dc0728479095a05c2058c02907f202c42018a41038102c620283f9005202c437d87030142024437c40b1868e193c0588650836f1c042ed87c10f31066613984cb036d032e0cc80ca836f09cc01481c30c9e0fe420184f503aa09a40db84a708e60fe429b84410686194c02882a7080a0dcc1aa870283ab) (ReplayFast.packedGroup 6 0x7200fc2ad00a10076018801d003e1fac0158047004605640f581f1080e01741e6878c803f011c00e801f009601840118159038607c420285111015012e1e6801f008e00740258061848e070a025c02302b2070c0f8805d080a201a023c01d033a0074030801f804602640b6401d880e04e4025801d004605b404c8054803b007c023802302b210140b68099010601a400e81f10822144423b84cd06ca0abc1e68818803b007439e4069902a1d1403481de8107101402e8ab703e2133c268873d095a11ec1578092808f008c0b6840501320f84023401f803e00c61d0806a803f165c0118159003e091c018401f80460564018841108ee133400f83648063171c1578365099e12b417485c88047101c01880090caa000c018802301860282011c4070142020c0188003000a12dc2a980230792195a011c2af068a02943dd80228143028404180050062101c2eb87870006026c37c40a1810600c420380b707920f1c002817102fa02843cd879d05fa1e5a05bc405080e00141f081c68167001c2654083880e00c4025c02b080a0f1c32d403185060024041800504c602cc08a80bd039209b40f4804b018e0ec415a80308167020c00483c9017a03541ee81e3002a009c52382b9059a0702041c00700420154010824300e3098c432806381aa0a3a00fc359003d012606186748043002409c826f04da0082023c0030199008602380210092076402dc06709ea102a024c003016500860248047000600241e382630042016c0ad84590c0a18240d1860c8043189c1a380630106008430d861f0c4201c430a4083810602040c486ed05ce1bca031c6a70b561aac35680710d4901260238263009202dc0ec815b080a1a0432380630ce50336050871680930f2413180b701ba011c00480cd08ea0f1c02440dd83e207cc31640cd8c0218242ca81b10c0d02de02380030c36000c30983f901421872059c4050c51021e1a4886680b7093c05e83dd1401011e00482630006188c32185a30cf606c43424035863e0cc200fc2ab00d500660fe848f09d9002600483190032154a004c05b00060064023801f001202cc01a405b808e0334121805b00320024001826907b60dcc1e580b50306064c092811901d6021c0964035880a101c06e84a50069011e0018019008e016c13480cd14a60a9c08c84b7013a1c9c53680b70b1207bc18f84e7080e074a06ec4050532101c1f0816902e21c0c0bb87bc819b011c02d82690032000c01480cd06e60d0c06884f509e6129c25d80e1080e03740be817105f613c42868415067a0b9c3a640e1880e1962066c047003200a415380d109ea129c25d80cd01bb101c0b8832705f503460ca8402819b129c33f80510d1d030e06e864c816b14b41258522816707f40dc83d301f2073409a405b8006006405a80b70186016c25b809d0b120c7c1338407019a129405940cd94ba033432081770cad033637c812709ee1bfa061c019078e154a05ac05b0186099c00c8003016a00a4203817d0f3a1d3c3cd86fb02e205ec20140c3803202d41e38534816b000c00c8029016a0fdc18f840309ea129c20380b2816b101c37e809b0bb101fe2028145080e1e7c04d870280b7011c00c80b5080a156402d8299028a101c01a879f0f221ebc25582a900fe0b9c55640b587b6011c1e5818f0032000c17882cb016a12dc20381710c96193405982a90956126c04e86530c9a166c0ba8602816f0fdc1fa817d04961c6a05ac0470032000c00482230052101c0be8171080613d427c84f3094e12ec26b84b101661e543bb87970f3a1e1c3cd82c3037628fc1a4833906fa118450c40b3864e0ca428680e50baa0aa42eb40b187de08e407180f90161024e07280cc803309bc13680190632024c1e881e9015e00244d9888704c60454001804b0446240c0e5838101fe01ce0ed805780ae2424429849100e5006604980190012093c05981c907a60d441ee836e816707241e983dd0b1a002c1b740ab81c60dba049c0bd00110066136826300310026202800904de1534004826f01e90186202870e80b3101438b400980c218cc02c800300aa0184004800306320f1c2cc863b0c2618e404280e50692098c31a862d063e069c43b406180b2000c02a80590006091c30e861b00120f1c123800306321894313834907f2098c30f8615063e07d427382a90c3101660498059063201840ae8029080613d433684db0cfa19fc1a48ad30cf1026e07280b280c302ac0308059063200a404d80b301ca171415485c2816715240f28402813702cc27a840307ca0fd404d85ca8167129c04f85988157000c03086df00b200a400183190dc60fd420184f5094e1b741548a550dc1024e1e3805880c3000c03083f90052100c27a84a70c36186427d861e80c300a41fc840309ea11cc3e084a70b3e168427d859c80b3000c014840500b21cf437285cd003b03941f0840309ea11cc253801c80b3101434083f9080a000c01480590e1e1c2c20182a909ea129c028872080b310142d383f9005213f43e04055880a00ee1688628805b1c6408685be803b244c10681bf0e79002601583cd00560f1c0044019803e0d3415b8a53079e00640c68058801302d4015400384ca000c1e4800700060f2c0048abd0125005e154885a801302cc003824d03ee21e407e823c800709c400381f70006))) (q (q (ReplayFast.packedGroup 6 0x444018821105e10ec09b4011807a003c1e4869f00220d2433a88670d2100461e386a1001f009c008800f007f03541ef400f807a00241e3804b004e00ac1e480030796003a008c3c7007e00ac1d2803d0012009c00183cb1542003e55e8a650276003c22986bf04ee0fc40828011033500fe01e8009004e0354137830102420324083828e804f000c01280150146014c0b5826d04ce005c0ac80a90792060c104803d078e009c01580d109ea1afc23984bb03de082c313854b0a9e21642a84027804e0b1c03a80770b1e162c2c285730aaa04bc2b183230586220c0a6403d878e024402b800300820c14159857f007a0f244ab83dd02420f2c045803e808306b4179403f871e0a9c158836700b607bc01f80fb04ee0a3c121804507ce0f8c020843b080613d427c84a709ae016402e86770136014438c405d94aa06a433e40598cc6295419187d6808b0114042840309ea13cc25384410962016419381570cfa0b0c1a487d880b701341f986bf063a130c524813d108e1604130810904860114042840309ea13cc25384b100b20cd4193867d0586198202cc3270ced011634f801b0cd601142d4405792ae0f1c065404380861b9a029c319078e04844ab80090d3e164c2bb858b010e1612027c69f0d160b0c335404b829207340c7403b800200ea022c045096629840064045894e0c9c40d873f038a1d9a006c80f0ed6003438f40438b9e039439f40338d16091c30f402f87a202b2016c16702c200ba00bc00109c1002e1ef838f030900060018001001602d42a2400b8002002c00a802504da05ac4ab80090a89002e000802d0a750006001800104ea005c1e4800b00d9005e005803300b20004016804f0486011416183fb00860c7c00b838f000a012c2d4862b054e039404f84a509620ce407880ab02b2036c1338648802f005c0058043006601141fd8059058600041e3809d06920244024837b036613ea00bc00b008600cc02c8045058600b40278001048600641d7839900961c8c153801700ba0122027c19f0d31012e1ba836d02ce02c2022c5890d15010e25b86828067011434f40198aa61a8a00bc2b1007e0acc01780f90475002e1368001801600042c483f7003200cc06183c9096e016402282c3002d00ce00c802d001600040cf80330796010c0314033803200b40058001033e013c1218056803300042a9800b806609bc00c8243000202f40e4800b00960024202815914ca04ec19284ed03de1a0402d86288097012c0e58a8f0619006600c803381aa02f200cc02d073a0006000868b0d0600640248033078e0164348809d09f6297c42c403380021a8c341801900921a2c029805909f60aa4255849b05fe0f34019405380021a8c34180190d16102402f87be8033000400c868300c209a40218691013a023c032805300aa0482029c61100a61a8a032c3d100c701540564053875e014c153836d06ea04ec092405380a212ac204812309b2014c3df40198002090c00c83c900af0f2c02680b904ed00ce0da809c80330004030824300ae09dc0fe80b900320f3401940578002018412182770172073c005400184de01841218263022a02f406a81290392221c06280af00160d2c1e6857f00ae0db40e5837f00f216a4000866a80af0d2c121822314a603fc243815f021208dc2c8836b00ae16a2005c04d075e002c0a5823880970ac4159804a80c300b434c404384d201941a680430116023c531810502be0fcc06f80e680bf1e143c982c30331017618a813080b71a2406c85a680b318f4335404f88ae0e9418c8101009e1e8a026c183027a01ba01fc2b105660412016c003005a1514016862b06b201ac016803f00b20f1c341809d009a11444314059805a1a8c204802d0cba00fe1ac806b04da05b42be80bd01aa07244438129007e0ec445380c51416016416b80bb1411016606782b5140d01361e48094808f0394341402d805a0054012804706b205bc02680b504de255c011404d84e607b4011402d805a09ac02c8359008e00b40b6802304c6088c08a80bd01aa04a40e483b1015e0314063857f061a0f34021804d00be060c039405984de00b202ac08b0afd00b6001802c808f000c023404b820a1afc11d817f030d011e136802d8b12154c002863d005a12da022c65704961892018c3ad07920ec2016c451078e0272010c26f000d00760b68020800f00b40598007008a007401682430061011602a802c8063255c031402d800e00c4016403583a20f7a016c045006a00b40238407080a026c3cf4047806a00b40a24045806a00b40cb403581ea00b6016803187420d64035402d800e098c00e802d006200d4048809b008900d600e802d0122076a018c02d003a011c1a38031012201641fc84050dea012c38e4031803a024420286e4805b00b40238035006207c423a809b0c0d00c6018847502b607cc4a2810f081d00d601a81f108ea165201ac5ad017e1702016c047068e016c24e8613005a1aa437787130e2a07d4086832300b900b61a3802d03ea1852016c0350de21aac38c802d064201761f6811a80b712742db85b50b7a16fc025c1f50069011e13680470096016c20286cd013616ca025c04706b21014205871709ea14e40354047808e0f1c31d804b0b62026c365404b87f2019c2b84047878e189a018c5ad01361aca00ec3590006) (ReplayFast.packedGroup 5 0x41e580ad0afe022406283df071e144404081ef05ca11f41824023808a008a013c045001a000c0218275012200b40248029005e006c1338026808b0f1c006801305ce002400283c90af600f426e84990256003a021c00901310016002869880830014021403f800a107201ec0050d3d00ee002844e807300142604031800a1c7a017c0050ffd00b60028710805700142d44029800a17a2013c0050ec9009600286488047001433a4021800a1aba00fc0050c210076002862a803300142fa4015800a17ba009c0050d4100460ad8210801b00143484007805a001600c8007001a0024008803909f2136413a8407000a255c43580c10ac215a42a385651596159a002c00d000e004401c84f504ea101c32784f909b20f2c0028009015a004c1e38269079206bc214874d0d722b443c74011878e0042009c3c700a9001e006803d0042002400a803909ea0014003801d001a000c00984070bb616bc03385b88027101c0108015001200e427a84a7000a001c006800301361c0437f801f00d5001e00680030002001c009819e803b0074010c015000a0004006800300fd00760018009003a255c2b78022803b00541e583c7001200e427a847309920014000800d000602b404683c90046056413384070c9e00740d78a89085200ea00ec0270e01005600883c7000e0e740048018802700242a94011805600360068009080a0042006c26f04da098c00c800d006208ac01f400d8062000c0068025002a01ec0b98023002600a2006c01d0596000405e80d50252031c146800c803b000c136802100020f34020802f003a15fc06280bc808309b40018025002a01d403d81730612008a014c9b3017900861318021079a00a413683c90062045404b84050bf220cc3b6883b135e1b5201ec4070c9d00ee3b1809b0ba500e601e8039007600f60028001081500ee002800100060f1c1e4826d08060f941fb83f503421b44413800908ea062a01cc00500020f24068402d808e18aa00bc0030072005c137800104c600b432486910c7e16a419183ff021a04441148336807300cc0018405007500ce1218003002e0004038402d8066000431a40278c4e00a44a24019880a004400c401b81ca0c840a640118d46000c314803b0d0209bc13185a70c8e06c4344400f8cd60504004806a801b01ac1d38038801300441d2800f004e00f41e38003079609b400b801b04ce000c16582ef009a1afc0f783ef040200b400483730d3e10ec09782a70082003427283490d4100b61b581b7005901063fc87d3026e1fa200dc02b0d22006c33a86a10d16013c06b4011801e009c077400f801e0f2434f803d078e)) (q (ReplayFast.packedGroup 3 0x41318025002e00140058001001a002400340058016000400a8005001a00e40a6400b84de0002004c005014e2a42003c01b00310006000806c800b09bc1358007005500061e48023078e15fc00480030002003c01f800b03a20f1c0028013004e00841a3807d007600da005c0030002002c0184001804e00cc000801e8017008c1e38009000a004c1a3800b09aa0f2401e83fb06f60b0c00740018012001401183c7002600040ad845500220a9c23b830d099a11a403e8945034a0e3c01a400180020024002815b0046255c1e38013000615fc09080c501160f7c020838f01a50006004800502b6008c4ab83c70026) (ReplayFast.packedGroup 0 0x3003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15171 : (runProg 6 (evenMask 217) (s15171,get4 s15171 0) p15171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h100 h104 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u127 Z3211 127)
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u123 := (R u127 (R u119 (R u111 Z3254 111) 119) 127)
  have u95 := (R u127 (R u119 (R u111 Z3257 111) 119) 127)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have good : Claims4 f s15171 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5722 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1277 121),Z7529,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u64 Z3089 64),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z268,(R Z6759 u104 104),Z268,Z268⟩,(R Z1579 u63 63),Z3593,(R (R (R Z5154 u20 20) u84 84) u106 106)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z6919,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R (R Z1949 u46 46) u54 54),Z3868,Z5346⟩,⟨⟨(R Z964 u84 84),(R Z7153 u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u119 Z2646 119),(R Z4612 u107 107),(R Z5594 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5794 u107 107) u109 109) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1338 u122 122),(R Z7725 u104 104),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z3355,(R (R (R Z5080 u20 20) u84 84) u109 109)⟩,⟨⟨(R u7 Z317 7),(R (R Z6788 u80 80) u104 104),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u65 Z1703 65),Z3694,(R (R (R Z5188 u20 20) u84 84) u124 124)⟩,⟨⟨Z657,(R Z6966 u104 104),Z657,Z657⟩,(R u57 Z2089 57),(R (R Z4126 u20 20) u84 84),(R Z5394 u109 109)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z7252 u104 104),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2680,(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z5615 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5866 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1393 u95 95) u123 123),Z3428,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u7 Z344 7),Z6841,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1770,Z3739,(R Z5245 u124 124)⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z7054,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,(R (R Z2320 u46 46) u61 61),(R (R Z4180 u20 20) u84 84),(R (R Z5479 u107 107) u124 124)⟩,⟨⟨(R u7 Z1143 7),Z7325,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u119 Z2761 119),Z4952,Z5647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6733 u80 80),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1499 u95 95) u125 125),Z3503,(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106)⟩,⟨⟨Z440,(R Z6886 u80 80),Z440,Z440⟩,Z1837,Z3808,(R Z5318 u107 107)⟩,⟨⟨Z897,(R (R Z7077 u80 80) u104 104),Z897,Z897⟩,(R (R Z2582 u54 54) u58 58),Z4372,(R (R Z5530 u100 100) u124 124)⟩,⟨⟨Z1224,(R Z7446 u80 80),Z1224,Z1224⟩,(R u57 Z2939 57),(R (R Z4994 u100 100) u109 109),(R (R Z5676 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5745 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1288,Z7550,Z1288,Z1288⟩,(R u64 (R u62 Z3279 62) 64),(R (R (R Z5064 u20 20) u84 84) u107 107)⟩,⟨⟨Z286,Z6771,Z286,Z286⟩,(R u64 Z1616 64),Z3609,(R (R (R Z5162 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z6923 u95 95),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3931,(R Z5358 u100 100)⟩,⟨⟨Z1032,Z7176,Z1032,Z1032⟩,Z2655,(R Z4640 u109 109),(R Z5600 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5808 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1347,Z7752,Z1347,Z1347⟩,Z3373,(R (R Z5085 u20 20) u84 84)⟩,⟨⟨(R u71 Z325 71),Z6807,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1723,Z3710,(R Z5198 u106 106)⟩,⟨⟨(R u94 Z684 94),(R Z6987 u104 104),(R u94 Z684 94),(R u94 Z684 94)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z4136 u20 20) u84 84),(R Z5415 u124 124)⟩,⟨⟨Z1105,(R Z7285 u104 104),Z1105,Z1105⟩,(R (R Z2714 u84 84) u124 124),(R (R (R Z4919 u20 20) u84 84) u124 124),(R Z5622 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6715,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1401,Z3451,(R (R (R Z5113 u20 20) u84 84) u124 124)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z6848 u95 95),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,(R (R Z1814 u100 100) u103 103),Z3776,(R Z5266 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z7059 u95 95),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2518 57),(R Z4248 u124 124),(R Z5506 u124 124)⟩,⟨⟨(R u119 (R u71 Z1165 71) 119),Z7336,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R u127 (R u119 Z2856 119) 127),(R Z4957 u107 107),(R (R Z5655 u100 100) u109 109)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z6739 u95 95),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u126 (R u94 Z1536 94) 126),Z3531,(R (R (R Z5135 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z469 76),Z6890,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1894,Z3835,Z5327⟩,⟨⟨Z910,Z7100,Z910,Z910⟩,Z2596,Z4448,(R Z5556 u107 107)⟩,⟨⟨(R Z1231 u84 84),(R (R (R Z7456 u80 80) u95 95) u104 104),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u57 Z2946 57),(R Z5010 u124 124),(R (R (R Z5685 u100 100) u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5766 u106 106) u109 109) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7592 u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z3325,(R (R (R Z5071 u20 20) u84 84) u124 124)⟩,⟨⟨Z293,(R Z6779 u80 80),Z293,Z293⟩,(R u1 Z1672 1),Z3620,(R (R (R (R Z5170 u20 20) u84 84) u109 109) u124 124)⟩,⟨⟨Z625,(R Z6933 u80 80),Z625,Z625⟩,(R u7 Z1984 7),Z4064,(R Z5371 u124 124)⟩,⟨⟨Z1073,(R Z7200 u80 80),Z1073,Z1073⟩,Z2667,Z4712,Z5605⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5814 u107 107) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1359,Z7801,Z1359,Z1359⟩,Z3385,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z335 7),Z6811,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1744,Z3716,(R Z5210 u100 100)⟩,⟨⟨(R u7 Z710 7),Z6999,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2204,(R (R (R Z4144 u20 20) u84 84) u100 100),Z5440⟩,⟨⟨Z1114,(R Z7297 u80 80),Z1114,Z1114⟩,(R (R (R Z2718 u84 84) u100 100) u124 124),Z4933,(R (R Z5630 u109 109) u124 124)⟩⟩,⟨⟨⟨Z88,Z6720,Z88,Z88⟩,(R u76 Z1432 76),Z3471,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z418 65),(R Z6858 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1821,Z3783,(R Z5280 u107 107)⟩,⟨⟨(R u65 Z851 65),Z7066,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2542 121),(R Z4284 u109 109),Z5515⟩,⟨⟨Z1182,Z7370,Z1182,Z1182⟩,(R u127 (R u119 Z2869 119) 127),(R Z4967 u100 100),(R Z5660 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6746,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 (R u94 Z1544 94) 126),Z3563,(R (R Z5144 u20 20) u84 84)⟩,⟨⟨Z493,Z6894,Z493,Z493⟩,(R Z1922 u109 109),Z3854,(R Z5331 u107 107)⟩,⟨⟨(R Z914 u84 84),Z7121,(R Z914 u84 84),(R Z914 u84 84)⟩,(R Z2610 u122 122),(R Z4462 u124 124),(R Z5579 u124 124)⟩,⟨⟨(R u57 Z1239 57),(R Z7477 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2963 121),(R (R Z5021 u107 107) u109 109),(R Z5698 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5783 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1320 94),Z7667,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z3337,(R (R (R Z5076 u20 20) u84 84) u100 100)⟩,⟨⟨Z298,(R (R Z6784 u80 80) u95 95),Z298,Z298⟩,(R u65 Z1695 65),Z3661,(R (R (R Z5181 u20 20) u84 84) u124 124)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z6938 u80 80),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R Z2054 u48 48),Z4108,(R (R Z5382 u107 107) u109 109)⟩,⟨⟨Z1079,Z7241,Z1079,Z1079⟩,Z2672,(R (R Z4906 u20 20) u84 84),(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5835 u109 109) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z7835 u104 104),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z3422,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u7 Z340 7),Z6833,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1761 u100 100),Z3733,Z5236⟩,⟨⟨(R u7 Z722 7),(R Z7029 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2213 u44 44),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z5462 u124 124)⟩,⟨⟨(R u7 Z1132 7),Z7308,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),Z4939,(R Z5641 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6726 u104 104),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1469 u30 30) u61 61),Z3489,(R (R Z5123 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z6869 u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1828,Z3801,(R Z5305 u124 124)⟩,⟨⟨Z864,(R Z7072 u80 80),Z864,Z864⟩,Z2560,(R Z4340 u109 109),(R Z5521 u100 100)⟩,⟨⟨Z1210,(R Z7416 u80 80),Z1210,Z1210⟩,Z2897,(R Z4982 u107 107),(R (R Z5668 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6753,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1554,Z3569,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109)⟩,⟨⟨(R u76 Z522 76),Z6901,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1928,Z3862,Z5341⟩,⟨⟨(R Z938 u20 20),(R Z7132 u104 104),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2623,(R (R Z4554 u106 106) u107 107),(R (R Z5589 u100 100) u107 107)⟩,⟨⟨(R u121 Z1270 121),(R Z7517 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z3022 57),Z5044,(R (R Z5703 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5723 u107 107) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1279 121),(R (R Z7534 u95 95) u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z3095 u44 44) u58 58),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z269,Z6762,Z269,Z269⟩,Z1606,Z3594,(R (R (R (R Z5155 u20 20) u84 84) u106 106) u124 124)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z6920,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,Z1957,Z3875,Z5349⟩,⟨⟨(R Z966 u84 84),Z7156,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2649,(R (R Z4614 u107 107) u124 124),(R Z5595 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5802 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,Z7741,Z1341,Z1341⟩,Z3357,(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u71 Z318 71),(R Z6791 u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1704 65),Z3696,(R (R (R Z5190 u20 20) u84 84) u124 124)⟩,⟨⟨Z663,Z6976,Z663,Z663⟩,(R u57 Z2095 57),(R (R Z4128 u20 20) u84 84),(R Z5406 u124 124)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7255,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2683,(R (R Z4915 u20 20) u84 84),(R (R Z5617 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5869 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1394,Z3430,(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u71 Z361 71),Z6842,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1773,Z3756,(R Z5247 u100 100)⟩,⟨⟨(R u1 Z814 1),Z7055,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2507,(R (R (R Z4182 u20 20) u84 84) u124 124),(R Z5497 u124 124)⟩,⟨⟨(R u7 Z1146 7),(R Z7327 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2770 u118 118) u125 125),(R Z4954 u100 100),(R Z5648 u124 124)⟩⟩,⟨⟨⟨Z141,Z6735,Z141,Z141⟩,(R u126 (R u94 Z1530 94) 126),Z3505,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107)⟩,⟨⟨Z458,Z6887,Z458,Z458⟩,(R Z1839 u44 44),Z3823,Z5322⟩,⟨⟨Z899,(R Z7080 u80 80),Z899,Z899⟩,(R (R Z2585 u54 54) u58 58),(R Z4416 u124 124),(R Z5532 u106 106)⟩,⟨⟨Z1228,(R (R Z7448 u80 80) u104 104),Z1228,Z1228⟩,(R u57 Z2940 57),(R Z4998 u100 100),(R (R Z5681 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5747,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z7559 u104 104),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z3317,(R (R (R Z5065 u20 20) u84 84) u109 109)⟩,⟨⟨Z288,Z6772,Z288,Z288⟩,Z1623,Z3610,(R (R (R (R Z5163 u20 20) u84 84) u107 107) u124 124)⟩,⟨⟨Z599,Z6924,Z599,Z599⟩,(R (R Z1975 u110 110) u118 118),(R Z3939 u107 107),(R Z5360 u100 100)⟩,⟨⟨Z1049,Z7181,Z1049,Z1049⟩,(R u119 Z2658 119),(R (R Z4644 u109 109) u124 124),Z5602⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5809 u107 107) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1349,(R Z7761 u104 104),Z1349,Z1349⟩,Z3375,(R (R (R Z5086 u20 20) u84 84) u124 124)⟩,⟨⟨(R u71 Z328 71),Z6808,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1724,Z3712,(R Z5199 u107 107)⟩,⟨⟨(R u94 Z686 94),Z6990,(R u94 Z686 94),(R u94 Z686 94)⟩,(R (R Z2160 u44 44) u58 58),(R (R Z4138 u20 20) u84 84),(R Z5421 u106 106)⟩,⟨⟨(R u94 Z1107 94),(R Z7293 u80 80),(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R (R Z2715 u84 84) u100 100),Z4921,(R (R Z5623 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6716 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1407,Z3454,(R (R (R Z5115 u20 20) u84 84) u100 100)⟩,⟨⟨Z387,(R Z6849 u95 95),Z387,Z387⟩,(R (R (R Z1816 u100 100) u103 103) u107 107),Z3778,(R Z5273 u106 106)⟩,⟨⟨(R u65 Z845 65),Z7060,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2535 121),Z4272,(R Z5509 u100 100)⟩,⟨⟨(R u71 Z1167 71),(R Z7338 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u127 (R u119 Z2860 119) 127),Z4961,(R Z5657 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6740,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u126 (R u94 Z1539 94) 126),Z3534,(R (R (R (R Z5136 u20 20) u84 84) u100 100) u124 124)⟩,⟨⟨(R u76 Z477 76),Z6891,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1903,Z3837,(R Z5328 u100 100)⟩,⟨⟨(R Z911 u84 84),(R Z7102 u104 104),(R Z911 u84 84),(R Z911 u84 84)⟩,Z2602,Z4452,(R (R Z5557 u107 107) u124 124)⟩,⟨⟨(R Z1233 u84 84),(R (R Z7459 u80 80) u95 95),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u57 Z2947 57),(R (R Z5012 u106 106) u107 107),(R Z5694 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5777 u106 106) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1315 94),(R Z7607 u104 104),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z3326,(R (R Z5073 u20 20) u84 84)⟩,⟨⟨Z294,(R Z6780 u80 80),Z294,Z294⟩,(R u65 Z1689 65),Z3642,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z6934 u80 80),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,(R u7 Z1990 7),(R Z4082 u106 106),(R (R Z5373 u106 106) u107 107)⟩,⟨⟨Z1075,(R Z7210 u104 104),Z1075,Z1075⟩,Z2668,(R Z4716 u124 124),(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5825 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,(R Z7803 u104 104),Z1369,Z1369⟩,Z3386,(R (R (R Z5092 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z336 7),Z6812,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1757,Z3718,(R Z5212 u106 106)⟩,⟨⟨(R u7 Z713 7),(R Z7011 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2209,(R (R Z4148 u20 20) u84 84),(R Z5441 u124 124)⟩,⟨⟨(R u94 Z1116 94),(R (R Z7298 u80 80) u95 95),(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2719,Z4934,Z5638⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6721,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1442 u84 84) u124 124),Z3472,(R (R (R Z5119 u20 20) u84 84) u109 109)⟩,⟨⟨(R u65 Z421 65),Z6861,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1822,Z3784,(R Z5282 u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z7068 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2547 121),Z4294,Z5516⟩,⟨⟨Z1197,Z7375,Z1197,Z1197⟩,(R u119 (R Z2874 u103 103) 119),Z4968,(R (R Z5661 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6749 u80 80),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u126 (R u94 Z1545 94) 126),Z3564,(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R Z514 u12 12),Z6895,(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R Z1923 u103 103) u109 109),Z3858,(R Z5332 u109 109)⟩,⟨⟨Z915,(R Z7123 u104 104),Z915,Z915⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4508 u100 100) u124 124),(R Z5584 u124 124)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7481 u80 80) u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5026 u107 107),(R Z5699 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5784 u106 106) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1322,(R Z7680 u104 104),Z1322,Z1322⟩,Z3351,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R u7 Z309 7),(R Z6785 u80 80),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u65 Z1698 65),Z3675,(R (R Z5183 u20 20) u84 84)⟩,⟨⟨Z652,(R Z6939 u80 80),Z652,Z652⟩,(R Z2055 u48 48),(R Z4114 u124 124),(R Z5385 u107 107)⟩,⟨⟨Z1082,(R Z7243 u104 104),Z1082,Z1082⟩,Z2674,(R (R Z4908 u20 20) u84 84),(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5857,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1390 u95 95) u123 123),Z3424,(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u7 Z341 7),(R Z6834 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1762 u100 100) u106 106),Z3735,Z5241⟩,⟨⟨(R Z779 u12 12),Z7046,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2313,(R (R Z4168 u20 20) u84 84),(R Z5468 u106 106)⟩,⟨⟨(R u7 Z1135 7),Z7309,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2744 u54 54) u61 61),(R Z4940 u100 100),Z5643⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6729,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1470 u30 30) u61 61),Z3498,(R (R Z5124 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z6876 u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1830,Z3803,Z5313⟩,⟨⟨Z882,(R (R Z7073 u80 80) u95 95),Z882,Z882⟩,Z2563,Z4356,(R (R Z5524 u100 100) u109 109)⟩,⟨⟨Z1212,(R (R Z7418 u80 80) u104 104),Z1212,Z1212⟩,(R u64 Z2898 64),Z4985,(R (R Z5669 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6754,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1574,Z3570,(R (R (R Z5151 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z6912 u104 104),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,Z1931,Z3863,(R Z5342 u106 106)⟩,⟨⟨(R Z940 u20 20),Z7135,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2634 u55 55),(R Z4570 u106 106),(R (R Z5590 u100 100) u109 109)⟩,⟨⟨(R u121 Z1271 121),Z7520,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z3032 57),(R Z5045 u124 124),(R (R Z5705 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5741 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1280 121),(R Z7541 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z270,(R Z6764 u80 80),Z270,Z270⟩,Z1612,Z3595,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z6921,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3881,(R Z5352 u100 100)⟩,⟨⟨(R Z967 u84 84),(R Z7158 u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u119 Z2651 119),(R (R Z4616 u107 107) u124 124),(R (R Z5596 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5805 u107 107) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1343,(R Z7743 u104 104),Z1343,Z1343⟩,Z3359,(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u71 Z319 71),Z6796,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1706,Z3707,Z5194⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6980,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R Z4130 u20 20) u84 84),(R Z5410 u124 124)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z7267 u104 104),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2693,(R (R Z4916 u20 20) u84 84),(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6713,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1395,Z3443,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u71 Z363 71),(R Z6843 u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1788,Z3763,(R (R Z5250 u100 100) u109 109)⟩,⟨⟨(R u1 Z823 1),Z7056,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2509 57),(R (R (R Z4184 u20 20) u84 84) u124 124),Z5500⟩,⟨⟨(R u71 Z1158 71),Z7332,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u119 Z2852 119),Z4955,(R Z5650 u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6737,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u126 (R u94 Z1533 94) 126),Z3519,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩,⟨⟨Z459,Z6888,Z459,Z459⟩,Z1871,Z3830,Z5324⟩,⟨⟨Z908,Z7088,Z908,Z908⟩,(R (R Z2586 u54 54) u58 58),Z4428,(R Z5540 u124 124)⟩,⟨⟨(R Z1229 u84 84),(R Z7451 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u57 Z2941 57),(R Z4999 u100 100),(R (R Z5682 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5748 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7583 u104 104),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z3321,(R (R Z5069 u20 20) u84 84)⟩,⟨⟨Z289,Z6773,Z289,Z289⟩,(R u94 Z1643 94),Z3611,(R (R (R Z5167 u20 20) u84 84) u109 109)⟩,⟨⟨Z609,Z6925,Z609,Z609⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z4050 u20 20) u84 84),(R (R Z5361 u100 100) u124 124)⟩,⟨⟨Z1070,(R Z7195 u80 80),Z1070,Z1070⟩,(R Z2663 u123 123),(R Z4702 u124 124),Z5603⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5811 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1352,(R (R Z7789 u95 95) u104 104),Z1352,Z1352⟩,Z3382,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z6809 u95 95),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,Z1726,Z3713,(R Z5200 u109 109)⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6994,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,(R (R Z2161 u46 46) u58 58),(R (R Z4140 u20 20) u84 84),(R Z5431 u100 100)⟩,⟨⟨(R u94 Z1110 94),(R Z7294 u80 80),(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R (R (R Z2716 u84 84) u100 100) u124 124),Z4922,(R Z5626 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6718,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u76 Z1423 76),Z3469,(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u1 Z389 1),(R (R Z6851 u95 95) u104 104),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1817 u103 103) u107 107),Z3780,(R Z5274 u106 106)⟩,⟨⟨(R u65 Z847 65),Z7061,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2538 121),(R Z4278 u107 107),Z5510⟩,⟨⟨(R u119 (R u71 Z1171 71) 119),Z7341,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R u127 (R u119 Z2862 119) 127),Z4963,(R Z5658 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6741,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 (R u94 Z1541 94) 126),Z3545,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩,⟨⟨(R u76 Z480 76),(R Z6892 u95 95),(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R Z1919 u103 103) u109 109),Z3840,Z5329⟩,⟨⟨(R Z912 u84 84),Z7111,(R Z912 u84 84),(R Z912 u84 84)⟩,(R (R Z2607 u118 118) u122 122),Z4456,Z5574⟩,⟨⟨(R Z1234 u84 84),(R (R Z7463 u80 80) u104 104),(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5013 u106 106) u109 109),(R Z5695 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5780 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,(R Z7625 u104 104),Z1316,Z1316⟩,Z3327,(R (R Z5074 u20 20) u84 84)⟩,⟨⟨Z295,(R Z6782 u80 80),Z295,Z295⟩,(R u65 Z1692 65),Z3651,(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z6936 u80 80),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,Z2042,(R Z4086 u107 107),(R (R Z5374 u106 106) u109 109)⟩,⟨⟨Z1076,(R Z7222 u104 104),Z1076,Z1076⟩,Z2669,(R (R Z4904 u20 20) u84 84),(R (R Z5608 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5826 u109 109) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,(R Z7810 u104 104),Z1375,Z1375⟩,Z3388,(R (R (R Z5093 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z338 7),(R Z6813 u104 104),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1759 u100 100) u106 106),Z3719,(R Z5223 u100 100)⟩,⟨⟨(R u7 Z716 7),Z7014,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2210 u44 44) u47 47),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z5451 u100 100)⟩,⟨⟨(R u94 Z1119 94),(R Z7299 u80 80),(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4937,Z5639⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6723,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1447,Z3475,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z6864 u104 104),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1824,Z3786,Z5300⟩,⟨⟨(R u65 Z854 65),(R Z7069 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2548 121),(R Z4308 u124 124),Z5518⟩,⟨⟨(R Z1205 u20 20),Z7377,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u64 Z2895 64),(R Z4979 u100 100),(R (R (R Z5663 u100 100) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6750,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u126 (R u94 Z1546 94) 126),Z3566,(R (R (R Z5146 u20 20) u84 84) u124 124)⟩,⟨⟨(R Z515 u12 12),(R Z6896 u104 104),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1924,Z3859,Z5337⟩,⟨⟨(R Z916 u84 84),Z7126,(R Z916 u84 84),(R Z916 u84 84)⟩,(R (R Z2612 u118 118) u122 122),Z4544,(R Z5587 u100 100)⟩,⟨⟨(R u57 Z1248 57),Z7502,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z3020 57),(R (R Z5027 u107 107) u124 124),(R (R Z5700 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5786 u106 106) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1325 94),Z7695,(R u94 Z1325 94),(R u94 Z1325 94)⟩,Z3352,(R (R (R Z5078 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z314 7),(R Z6786 u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u65 Z1700 65),Z3689,(R (R Z5184 u20 20) u84 84)⟩,⟨⟨Z653,(R Z6944 u80 80),Z653,Z653⟩,Z2083,(R Z4116 u124 124),(R Z5387 u107 107)⟩,⟨⟨Z1088,Z7246,Z1088,Z1088⟩,Z2677,(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z5613 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5858 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1391 u123 123),Z3425,(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u7 Z342 7),(R Z6839 u95 95),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1764 u100 100) u106 106),Z3737,Z5242⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z7048 u104 104),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z4172 u20 20) u84 84),(R Z5470 u106 106)⟩,⟨⟨(R u7 Z1137 7),Z7313,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u119 Z2757 119),(R Z4942 u106 106),Z5644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6731,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1472 u30 30) u61 61),Z3500,(R (R (R Z5125 u20 20) u84 84) u124 124)⟩,⟨⟨(R u65 Z430 65),Z6884,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1831,Z3805,(R Z5315 u100 100)⟩,⟨⟨(R Z887 u20 20),(R Z7074 u80 80),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2576,Z4360,(R Z5526 u100 100)⟩,⟨⟨Z1217,(R Z7437 u80 80),Z1217,Z1217⟩,(R u119 Z2911 119),Z4988,(R (R (R Z5670 u100 100) u106 106) u124 124)⟩⟩,⟨⟨⟨Z247,Z6756,Z247,Z247⟩,(R Z1577 u63 63),Z3589,(R (R (R Z5152 u20 20) u84 84) u106 106)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z6915,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1937,Z3864,(R Z5343 u107 107)⟩,⟨⟨(R Z942 u20 20),Z7145,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2637,(R Z4602 u107 107),(R Z5592 u100 100)⟩,⟨⟨(R u121 Z1274 121),Z7524,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z3033 57),(R Z5049 u124 124),(R Z5714 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5744,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1282,Z7544,Z1282,Z1282⟩,(R u64 (R u62 Z3277 62) 64),(R (R (R Z5063 u20 20) u84 84) u106 106)⟩,⟨⟨Z284,Z6769,Z284,Z284⟩,Z1614,Z3596,(R (R (R Z5161 u20 20) u84 84) u107 107)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z6922,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,(R (R Z1973 u104 104) u118 118),(R (R Z3903 u20 20) u84 84),(R (R Z5355 u100 100) u109 109)⟩,⟨⟨Z969,(R Z7165 u104 104),Z969,Z969⟩,(R u119 Z2652 119),(R Z4636 u109 109),(R Z5598 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5807 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1346,(R Z7749 u104 104),Z1346,Z1346⟩,Z3372,(R (R Z5084 u20 20) u84 84)⟩,⟨⟨(R u71 Z321 71),Z6804,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1712,Z3708,Z5197⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6985,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z4131 u20 20) u84 84),(R Z5413 u124 124)⟩,⟨⟨(R u94 Z1104 94),(R Z7278 u104 104),(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R (R Z2713 u100 100) u124 124),(R (R Z4918 u20 20) u84 84),(R Z5620 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6714,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1398,Z3446,(R (R Z5112 u20 20) u84 84)⟩,⟨⟨(R u71 Z366 71),Z6846,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3775,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u65 Z840 65),Z7058,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2512 57),Z4204,(R Z5501 u124 124)⟩,⟨⟨(R u71 Z1161 71),Z7333,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u127 (R u119 Z2853 119) 127),(R Z4956 u106 106),(R (R Z5653 u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6738,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u126 (R u94 Z1535 94) 126),Z3527,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z467 76),Z6889,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1879,Z3833,(R Z5325 u124 124)⟩,⟨⟨Z909,(R Z7090 u104 104),Z909,Z909⟩,Z2589,(R Z4440 u109 109),(R (R Z5549 u106 106) u124 124)⟩,⟨⟨(R Z1230 u84 84),(R (R Z7454 u80 80) u95 95),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u57 Z2945 57),(R (R Z5000 u100 100) u124 124),(R (R Z5684 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7590,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z3324,(R (R Z5070 u20 20) u84 84)⟩,⟨⟨Z291,(R Z6774 u104 104),Z291,Z291⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3613,(R (R (R Z5168 u20 20) u84 84) u109 109)⟩,⟨⟨Z620,(R Z6932 u80 80),Z620,Z620⟩,(R u7 Z1981 7),(R (R Z4052 u20 20) u84 84),Z5370⟩,⟨⟨Z1072,(R (R Z7197 u80 80) u104 104),Z1072,Z1072⟩,Z2666,(R Z4704 u124 124),Z5604⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5812 u107 107) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,(R Z7798 u104 104),Z1358,Z1358⟩,Z3384,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨Z334,Z6810,Z334,Z334⟩,Z1729,Z3715,(R Z5206 u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z6996 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z4142 u20 20) u84 84) u100 100),Z5432⟩,⟨⟨(R u94 Z1113 94),(R Z7295 u80 80),(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),Z4924,(R Z5629 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6719,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u76 Z1426 76),Z3470,(R (R (R Z5117 u20 20) u84 84) u106 106)⟩,⟨⟨(R u1 Z398 1),Z6856,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1819,Z3782,(R (R Z5275 u106 106) u124 124)⟩,⟨⟨(R u65 Z849 65),(R Z7063 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2541 121),(R Z4280 u107 107),(R Z5511 u106 106)⟩,⟨⟨(R u119 (R u71 Z1174 71) 119),(R Z7357 u104 104),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u127 (R u119 Z2866 119) 127),(R Z4964 u124 124),(R Z5659 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6743 u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 (R u94 Z1542 94) 126),Z3550,(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R Z491 u106 106),Z6893,(R Z491 u106 106),(R Z491 u106 106)⟩,(R (R Z1921 u103 103) u109 109),Z3841,(R Z5330 u106 106)⟩,⟨⟨(R Z913 u84 84),(R Z7113 u104 104),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2608 u118 118) u122 122),Z4460,(R Z5575 u124 124)⟩,⟨⟨Z1235,(R Z7466 u80 80),Z1235,Z1235⟩,(R u121 Z2962 121),(R (R Z5019 u106 106) u124 124),(R (R Z5696 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5781 u106 106) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1319 94),Z7641,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z3333,(R (R Z5075 u20 20) u84 84)⟩,⟨⟨Z297,(R Z6783 u80 80),Z297,Z297⟩,(R u65 Z1694 65),Z3653,(R (R Z5180 u20 20) u84 84)⟩,⟨⟨(R Z650 u109 109),(R (R Z6937 u80 80) u95 95),(R Z650 u109 109),(R Z650 u109 109)⟩,(R Z2052 u48 48),Z4102,(R Z5379 u106 106)⟩,⟨⟨Z1077,(R Z7233 u104 104),Z1077,Z1077⟩,Z2671,(R (R Z4905 u20 20) u84 84),(R (R Z5609 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5830 u109 109) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1381,(R Z7825 u104 104),Z1381,Z1381⟩,Z3390,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u7 Z339 7),Z6831,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1760 u100 100) u106 106),Z3722,(R Z5235 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z7017 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2212 u44 44) u47 47),(R (R (R Z4154 u20 20) u84 84) u107 107),Z5461⟩,⟨⟨Z1129,(R Z7300 u80 80),Z1129,Z1129⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z4938,Z5640⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6724,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1461,Z3488,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u65 Z424 65),Z6867,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1825,Z3789,(R Z5301 u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z7070 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2550 121),Z4328,(R Z5519 u124 124)⟩,⟨⟨(R Z1207 u20 20),(R Z7378 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u64 Z2896 64),Z4980,(R (R (R Z5664 u100 100) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6751,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u94 Z1547 94),Z3568,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107)⟩,⟨⟨(R Z518 u12 12),Z6899,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1925,Z3861,(R Z5340 u100 100)⟩,⟨⟨Z928,Z7130,Z928,Z928⟩,Z2613,(R Z4548 u124 124),(R (R Z5588 u100 100) u106 106)⟩,⟨⟨(R u121 Z1265 121),Z7510,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z3021 57),(R Z5033 u109 109),(R Z5702 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5793 u107 107) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 Z1331 94),(R Z7707 u104 104),(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z3353,(R (R (R Z5079 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z316 7),(R Z6787 u80 80),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u65 Z1701 65),Z3691,(R (R (R Z5185 u20 20) u84 84) u124 124)⟩,⟨⟨Z654,Z6957,Z654,Z654⟩,(R u57 Z2086 57),(R (R Z4124 u20 20) u84 84),(R (R Z5388 u107 107) u124 124)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7250,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2678,(R (R Z4910 u20 20) u84 84),(R Z5614 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5860 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1392 u95 95) u123 123),Z3427,(R (R (R Z5100 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z343 7),Z6840,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1767,Z3738,Z5244⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z7051,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z4176 u20 20) u84 84),(R (R Z5471 u106 106) u124 124)⟩,⟨⟨(R u7 Z1141 7),Z7320,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u119 Z2758 119),(R Z4943 u107 107),(R Z5645 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6732,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 Z1481 94),Z3501,(R (R (R Z5127 u20 20) u84 84) u100 100)⟩,⟨⟨(R u65 Z431 65),Z6885,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1834,Z3806,Z5316⟩,⟨⟨(R Z888 u20 20),(R Z7075 u80 80),(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R Z2581 u54 54) u58 58),(R Z4364 u124 124),(R Z5529 u100 100)⟩,⟨⟨Z1223,(R (R Z7439 u80 80) u104 104),Z1223,Z1223⟩,(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z4989 u124 124),(R (R (R Z5672 u100 100) u107 107) u109 109)⟩⟩,⟨⟨⟨Z267,Z6757,Z267,Z267⟩,(R Z1578 u63 63),Z3591,(R (R (R Z5153 u20 20) u84 84) u106 106)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z6918,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R (R Z1945 u46 46) u54 54),Z3866,(R Z5344 u109 109)⟩,⟨⟨Z958,(R Z7147 u104 104),Z958,Z958⟩,(R u119 Z2645 119),(R Z4610 u107 107),(R Z5593 u100 100)⟩,⟨⟨(R u121 Z1276 121),(R Z7526 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z3034 57),(R Z5054 u124 124),(R (R Z5715 u106 106) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15171 ok15171)
