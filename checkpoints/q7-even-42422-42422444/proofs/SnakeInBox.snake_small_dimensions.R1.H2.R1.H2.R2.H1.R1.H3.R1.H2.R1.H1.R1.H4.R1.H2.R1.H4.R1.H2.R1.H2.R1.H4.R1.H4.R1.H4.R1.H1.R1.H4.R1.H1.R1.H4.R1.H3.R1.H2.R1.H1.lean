import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s36721 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 909809594007109654) (lf 90117)) (node (lf 11208532131) (lf 7527091320773662916632) (lf 11208532131) (lf 11208532131)) (node (lf 105015844192430) (lf 963872582355566650) (lf 105015844192430) (lf 105015844192430)) (node (lf 15034212566) (lf 1103475378200330276) (lf 15034212566) (lf 15034212566))) (node (node (lf 1269899) (lf 3342687) (lf 7453340383171314171946) (lf 1269899)) (node (lf 32438747504683) (lf 1053925883205468184) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166948361) (lf 112158642667596) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 1130525564609478712) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 954857688331354156) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 7822239236948668891180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376005711) (lf 1035951067114553440) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7674728314962298044424) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 123151745499147) (lf 10268893333) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 98963563429940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 1130500272888872972) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178761) (lf 909804096448970764) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3506491) (lf 828746999737548826) (lf 1204363)) (node (lf 11611185315) (lf 9150422813661565763608) (lf 11611185315) (lf 11611185315)) (node (lf 1663171) (lf 1116994970625966138) (lf 1663171) (lf 1663171)) (node (lf 6913024067) (lf 1130500274633703462) (lf 6913024067) (lf 6913024067))) (node (node (lf 6346382602072256233604) (lf 3244399) (lf 7674755362948341383224) (lf 6346382602072256233604)) (node (lf 1417261) (lf 9150395794262824747036) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1026937270790029396) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235091) (lf 918833289358835764) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 8633995055385167888428) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 1117019159479058534) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800679) (lf 7010429357724455305228) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 123154631475296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515703) (lf 7822257256844736544822) (lf 1515703) (lf 1515703)) (node (lf 53332287348809) (lf 1130493676355878932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 6789140490831622602772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 909817290588504100) (lf 4630683653)) (node (lf 1368103) (lf 954846689926742040) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 9150548940839411433544) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848296484) (lf 1103483075184492586) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433745) (lf 3539321) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 8265096193911231774748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053955576194228362) (lf 8634085150467459645526) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 110620845065368920025317422) (lf 6051162634893771505672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 100063074762763) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387139475112755220) (lf 1116987273641852972) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1008921229322191048) (lf 1103473177297993736) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905708437688) (lf 6125012663782550487052) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537361549) (lf 8456634375) (lf 10537361549) (lf 10537361549)) (node (lf 1414164371814629402) (lf 9150539923744552026166) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103971162662587912732344344) (lf 1130488178931875862) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244315) (lf 8191183112428646236180) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3490133) (lf 8781505954281794551846) (lf 1122313)) (node (lf 1450151) (lf 1053925882802683928) (lf 1450151) (lf 1450151)) (node (lf 8412670172896167501956) (lf 1053952271484534856) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911015) (lf 1130514568956166192) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940557) (lf 1116976279800709144) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1026906485403975708) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849485) (lf 123152819290202) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 693629115311538184) (lf 974947) (lf 974947))) (node (node (lf 117657945956498) (lf 112156226453515) (lf 117657945956498) (lf 117657945956498)) (node (lf 93696104730988573316399126) (lf 7822338320538517733428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916691) (lf 137997836812296) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 6789167508031340363788) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 7379472332187444281368) (lf 6375858207) (lf 6375858207)) (node (lf 1548461) (lf 8634112154473037873206) (lf 1548461) (lf 1548461)) (node (lf 53332690034775) (lf 1130494776270176282) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 7010528442413815775254) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286727) (lf 3506485) (lf 1071939182068957206) (lf 286727)) (node (lf 11476983971) (lf 8264961083723387158552) (lf 11476983971) (lf 11476983971)) (node (lf 1564857) (lf 102262098313274) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 1103483074781839396) (lf 1843297) (lf 1843297))) (node (node (lf 24740152582149) (lf 3424613) (lf 828759094365454384) (lf 24740152582149)) (node (lf 90068884478223274941366282) (lf 83571340345368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1477229061658451976) (lf 8486466160781729382484) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1630363545429098538) (lf 1130514569895690302) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013756563) (lf 1008900880973791243) (lf 12013756563) (lf 12013756563)) (node (lf 1450159) (lf 819749697698054188) (lf 1450159) (lf 1450159)) (node (lf 7449862223) (lf 1053965466563592288) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 936823495189987336) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 128652189450330) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813337) (lf 9150593965840568942644) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151126) (lf 1130507969470382092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3244351) (lf 8781587012478017601562) (lf 1597587)) (node (lf 125906229436579) (lf 7896107267041817853976) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 9150503904843137646664) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1130507971215212582) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980775231620) (lf 3408241) (lf 8781587028970692018232) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 819740902544556060) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979639883) (lf 1035944470044786772) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 1130525565817438282) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339658901) (lf 98965375549492) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 9150539918246993887276) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192777) (lf 128651317084266) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 666609716570521612) (lf 7986798647) (lf 7986798647))) (node (node (lf 85772310036618) (lf 1117018061242564708) (lf 85772310036618) (lf 85772310036618)) (node (lf 1515701) (lf 9150422830154240180278) (lf 1515701) (lf 1515701)) (node (lf 48934106505241) (lf 1103478675661520916) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227925) (lf 6494019607249497178132) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 7453250308979743342630) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 8634031073187070640152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 1117002666804461640) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1130514568553513002) (lf 15906676933) (lf 15906676933))) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 9150539909450900865052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 1026938370301657174) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 7453115184498247565320) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238650343447) (lf 954865384912748602) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 8633895980591412068404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229322158224) (lf 1103478674856214536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056413) (lf 7010456379322219577356) (lf 2056413) (lf 2056413))) (node (node (lf 10537312397) (lf 136348771008632) (lf 10537312397) (lf 10537312397)) (node (lf 105015911276715) (lf 9150548930943806783542) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 1103478675795738646) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 8781587009179482718228) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205143286557491204) (lf 3178841) (lf 8781559997477323096102) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 8486511163792654336024) (lf 12416589989) (lf 12416589989)) (node (lf 15503909065) (lf 109959619412040) (lf 15503909065) (lf 15503909065)) (node (lf 15504007335) (lf 138000521166896) (lf 15504007335) (lf 15504007335))) (node (node (lf 1450129) (lf 837755301926486044) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 9150638988642703196188) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301325) (lf 1053968763756265562) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 112157702848523) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 8265096207105371308084) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 1103463281961631756) (lf 48933972369477) (lf 48933972369477)) (node (lf 991345) (lf 7010555458514021908492) (lf 991345) (lf 991345))) (node (node (lf 15100780689) (lf 8633850929201975492632) (lf 15100780689) (lf 15100780689)) (node (lf 12684992669) (lf 9150639002936354357302) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701903) (lf 1103483074110750746) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260715) (lf 7674674279463350894614) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 6789149501329412243482) (lf 286739)) (node (lf 15235113123) (lf 9150404799263056248856) (lf 15235113123) (lf 15235113123)) (node (lf 1515697) (lf 1008908579568877626) (lf 1515697) (lf 1515697)) (node (lf 15101321425) (lf 1130514568150859812) (lf 15101321425) (lf 15101321425))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 1071953475720118320) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 7895981168451274506268) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 963886876946251860) (lf 13490495625) (lf 13490495625)) (node (lf 130307900334251) (lf 138001460691006) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 29139004497941) (lf 94565516541963) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450129) (lf 7527109346167288709164) (lf 1450129) (lf 1450129)) (node (lf 16040730831) (lf 1035953266137808996) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 1071931485487562760) (lf 2007269) (lf 2007269))) (node (node (lf 12416393353) (lf 9329164378) (lf 12416393353) (lf 12416393353)) (node (lf 1405154423445291032) (lf 1026919679543509044) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14967038103) (lf 1130517865075179532) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 6051225691885624573972) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3178821) (lf 7010528450110397169700) (lf 872488965)) (node (lf 12148056197) (lf 900803495874592792) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 8634031099575349706824) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 1130517866820010022) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 3424627) (lf 8191291225207982391364) (lf 385041)) (node (lf 97318390292645) (lf 7822320292945868685340) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385855918090) (lf 1053958869493825620) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130525566220091472) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136316053) (lf 98965375664180) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 9150593961442522431532) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 1130480481410842632) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130743) (lf 6051207673089068548108) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 128650377510923) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 900819988549009462) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332377) (lf 1103486372243030036) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 7010555462912068419604) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 7231952430489609371686) (lf 13221601413)) (node (lf 15503581351) (lf 963853889181499416) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 9150593976835685220424) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 138000118513706) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 819738704393715736) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 9150548916650155622428) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104460) (lf 1035945570495938646) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407344681134) (lf 666607517547266056) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 84023517546404981246148614) (lf 1035930178205564986) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 837768492777685044) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 1103486371437723656) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 7453223273088327909388) (lf 2007229) (lf 2007229))) (node (node (lf 14832345229) (lf 7379400274593406222360) (lf 14832345229) (lf 14832345229)) (node (lf 9224227824150620029082) (lf 1116992771199811638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558295504352788506) (lf 1130507970141470742) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 8191048005539336503318) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268844169) (lf 3359067) (lf 1071947978161979430) (lf 10268844169)) (node (lf 1515685) (lf 1008889887871205400) (lf 1515685) (lf 1515685)) (node (lf 117661570236610) (lf 8265096220299510841420) (lf 117661570236610) (lf 117661570236610)) (node (lf 1892581) (lf 1130507972423172152) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 85769423388683) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1116978477951549468) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 128651317035098) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 6494019600652427411464) (lf 2056437) (lf 2056437))) (node (node (lf 31337759301641) (lf 112158642372619) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617327796375) (lf 9150539922645040398388) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 1130488178260787212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 7231952416195958210572) (lf 3187075) (lf 3187075))) (node (node (lf 1843353) (lf 7822230218754297856024) (lf 1843353) (lf 1843353)) (node (lf 11732412989545260630046) (lf 1116992771602710582) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825364451407) (lf 1130514567479771162) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457325) (lf 855766398478565398) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 6789167515727921758234) (lf 1138821)) (node (lf 55528894341157) (lf 837753099614896152) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 9150639005135377612858) (lf 1614019) (lf 1614019)) (node (lf 6913040483) (lf 1130525563267301412) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 3391851) (lf 7453367412465659838520) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 810733700873879580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 8634085149367948017748) (lf 14027399365) (lf 14027399365)) (node (lf 131407411765419) (lf 1103496271069052996) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 83417800140907063963435012) (lf 94566456066059) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 7822320301741961707564) (lf 3557187603) (lf 3557187603)) (node (lf 1827023) (lf 1117018059967430756) (lf 1827023) (lf 1827023)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029725442067) (lf 123152819290123) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416639157) (lf 1053941277307781172) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 1103464382010146836) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 7010456383720266088468) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 7010555471708161441828) (lf 1409392645)) (node (lf 125906229502117) (lf 8633995044390051610648) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 963880277460566088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1103512761730449446) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 3375481) (lf 999910174259609674) (lf 385055)) (node (lf 97318390243469) (lf 900805695837372444) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206375243971) (lf 1053959967663145046) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574827) (lf 134706147213400) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136283269) (lf 1008906381418037302) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869924) (lf 1035922479812231212) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123709085556937) (lf 1130485978969063432) (lf 123709085556937) (lf 123709085556937)) (node (lf 1117028512710705334) (lf 7453160222693544607756) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 156132597514252) (lf 128651317035019) (lf 156132597514252) (lf 156132597514252)) (node (lf 1531963) (lf 918834387998048310) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1130517865612050452) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 7231952420594004721684) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 8191183122324250886182) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 963853890657894424) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 1026930674659786824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1612353545167495266) (lf 1130504673351368752) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 5436219409) (lf 954846693215076376) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 1008892085954936860) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323595) (lf 117656200806486) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584210993) (lf 675614716802023432) (lf 7584210993) (lf 7584210993))) (node (node (lf 118207768879251) (lf 1116994971498381370) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307680295) (lf 8265042163909842763828) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586627) (lf 1130514566271811592) (lf 6107586627) (lf 6107586627)) (node (lf 1126034063100707004) (lf 6789149493632830849036) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 4228112411) (lf 702645112269930520) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 1008906380545622070) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 137998776336406) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 747680007421476886) (lf 3211559) (lf 3211559)))) (node (node (node (lf 221195) (lf 3539291) (lf 792726998811541546) (lf 221195)) (node (lf 1450121) (lf 1026904286380720152) (lf 1450121) (lf 1450121)) (node (lf 126458200178882) (lf 112158642487372) (lf 126458200178882) (lf 126458200178882)) (node (lf 2040037) (lf 1130517868027969592) (lf 2040037) (lf 2040037))) (node (node (lf 5570256915) (lf 810742500255236140) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672337) (lf 8486313016404165951532) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 8634103170363527299168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 828737104132898824) (lf 2056439) (lf 2056439))) (node (node (lf 48929945329673) (lf 1008923973604081750) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968320663) (lf 963869283820683316) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 1130494775330652172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260675) (lf 8191183108030599725068) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 8633886957998994522136) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 7896161328929044070458) (lf 12819325111) (lf 12819325111)) (node (lf 105785658228184424395685918) (lf 1130525562596212762) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 7674728322658879438870) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 936831191771381782) (lf 155653)) (node (lf 11476967587) (lf 7822239225953552613400) (lf 11476967587) (lf 11476967587)) (node (lf 12819341489) (lf 1008908577555562554) (lf 12819341489) (lf 12819341489)) (node (lf 15034212558) (lf 1130496975964553252) (lf 15034212558) (lf 15034212558))) (node (node (lf 1400971) (lf 3514795) (lf 909820589123387434) (lf 1400971)) (node (lf 58827831877675) (lf 9150638986443679940632) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 1117004866230616140) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 1103512762938409016) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403111059) (lf 963864887586111532) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660497424) (lf 819749696221659180) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 7449747535) (lf 1035951068054077536) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 8191237149027105013768) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 123154631229530) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 98964502954036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1103483073171226636) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 936825694213242892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3522875) (lf 8191183115727181119514) (lf 1335435)) (node (lf 12148056227) (lf 837753102030815256) (lf 12148056227) (lf 12148056227)) (node (lf 1728707) (lf 7822338331533634011208) (lf 1728707) (lf 1728707)) (node (lf 7181459523) (lf 1103483074916057126) (lf 7181459523) (lf 7181459523))) (node (node (lf 7526974222789667537028) (lf 3260783) (lf 909828285704781880) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 810733703289798684) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 9150611997831264501844) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224435015574619766954) (lf 1130517869235929162) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 99516339626131) (lf 954862086377865268) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 9150503889449974857772) (lf 12550840499) (lf 12550840499)) (node (lf 53331750395977) (lf 126452293828710) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800663) (lf 7231790286609372577804) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897477251082) (lf 125351842578443) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 837769592289312822) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 1103473178103300116) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 7010501419716539875348) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 6494019617145101828134) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 8265096191712208519192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 963880279876485192) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789637) (lf 1130504672948715562) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 8707655931444491223180) (lf 8412670146501176623132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053954476615417994) (lf 1008923971792142422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110621361578709332299202606) (lf 6272523563778688778248) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957683957892) (lf 100064887177270) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 94566456623148) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265082710607389065360) (lf 1130494775062216712) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056427) (lf 6272586616372495335436) (lf 2056427) (lf 2056427))) (node (node (lf 12684861595) (lf 8456634379) (lf 12684861595) (lf 12684861595)) (node (lf 1414164371814563866) (lf 954863185017077814) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 103972048106303450790821912) (lf 1130493676490096662) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3277083) (lf 8781478922788425629716) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9739988966106397196292) (lf 3539285) (lf 7674728331454972461094) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 1116976278525394968) (lf 12416508041) (lf 12416508041)) (node (lf 14430052547) (lf 9150639012831959007304) (lf 14430052547) (lf 14430052547)) (node (lf 2023655) (lf 1103496269726875696) (lf 2023655) (lf 2023655))) (node (node (lf 1187977) (lf 83572212875288) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 1035913683719208988) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 1117015860944044122) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931))) (node (node (lf 963870386017198226) (lf 1008918476045942860) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107957911) (lf 9150503893848021368884) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 1130525561388253192) (lf 14430134467) (lf 14430134467)) (node (lf 1040505) (lf 7010528436916257636364) (lf 1040505) (lf 1040505))) (node (node (lf 1286297) (lf 7822194189957278826520) (lf 1286297) (lf 1286297)) (node (lf 1548445) (lf 1035927977370370102) (lf 1548445) (lf 1548445)) (node (lf 69825498701915) (lf 1130496975293464602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7453250300183650320406) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548871) (lf 3522869) (lf 6272631660065350516762) (lf 548871)) (node (lf 12013854883) (lf 8412535036313332006936) (lf 12013854883) (lf 12013854883)) (node (lf 1564849) (lf 102263037837370) (lf 1564849) (lf 1564849)) (node (lf 53332690018385) (lf 1130504672546062372) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 24740957921293) (lf 3457381) (lf 8191183127821809025072) (lf 24740957921293)) (node (lf 90068884532267569981440010) (lf 1116976278928293912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12101460473106039078920) (lf 8634040113371674230868) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630363545428901930) (lf 1103496270666399806) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161240211) (lf 1008900883859898412) (lf 14161240211) (lf 14161240211)) (node (lf 1450157) (lf 9150404810258172526636) (lf 1450157) (lf 1450157)) (node (lf 14027448523) (lf 1117015860944175200) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 8191291192222633558024) (lf 1728691) (lf 1728691))) (node (node (lf 10268876937) (lf 136347495645195) (lf 10268876937) (lf 10268876937)) (node (lf 66524279136309) (lf 1008905281033994292) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038163) (lf 1103489670241091596) (lf 14967038163) (lf 14967038163)) (node (lf 3326217) (lf 7010438369321756573716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3277119) (lf 6272640672762163413028) (lf 1597603)) (node (lf 12148121765) (lf 8265042148516679974936) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 918844283602698312) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 1103489671985922086) (lf 15369789603) (lf 15369789603))) (node (node (lf 139275) (lf 3482023) (lf 999900278654959672) (lf 139275)) (node (lf 1351106279510458404) (lf 7822257242551085383708) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979607107) (lf 1035944470984310868) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 1130534361910591562) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525703317) (lf 1116991671687872523) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 1008900880974168108) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 1117021358905032810) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 102265051635850) (lf 125352782102539) (lf 102265051635850) (lf 102265051635850)) (node (lf 12416622745) (lf 837769594705231926) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882073) (lf 1130500273425743892) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277077) (lf 6789167512429386874900) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 6789194543922755797030) (lf 13221568645)) (node (lf 11745419427) (lf 954846691403137048) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 109959619231816) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 1103496269324222506) (lf 15906676901) (lf 15906676901))) (node (node (lf 113261375783050) (lf 702645114081869848) (lf 113261375783050) (lf 113261375783050)) (node (lf 1433647) (lf 954848891365916700) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 9150611998930776129622) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877774) (lf 7674476113383164837896) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 47832447000599) (lf 963872584167505978) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 819754095744565300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 1130500272620437512) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056381) (lf 7453178237092054122508) (lf 2056381) (lf 2056381))) (node (node (lf 12684861589) (lf 6346382606463792283672) (lf 12684861589) (lf 12684861589)) (node (lf 105015911276699) (lf 963870384271835190) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 1130500273559961622) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 999880487445659668) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205143287027277830) (lf 3227993) (lf 936839987864404006) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 8634085116382599184408) (lf 11879620745) (lf 11879620745)) (node (lf 14430101699) (lf 1117002667207360584) (lf 14430101699) (lf 14430101699)) (node (lf 16577847527) (lf 1130525564072607792) (lf 16577847527) (lf 16577847527))) (node (node (lf 1712273) (lf 954848888546885643) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 1053928083168247836) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323533) (lf 126451354222682) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 7674593206973476683784) (lf 679987) (lf 679987))) (node (node (lf 13745439023113) (lf 112159515082828) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 8412670159695316156468) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 1130484879725854732) (lf 48933972254741) (lf 48933972254741)) (node (lf 991329) (lf 7674638245168773726220) (lf 991329) (lf 991329))) (node (node (lf 1843357) (lf 9150359763266782461976) (lf 1843357) (lf 1843357)) (node (lf 1564735) (lf 1053942376819408950) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1130504671874973722) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 828744800714293270) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3211577) (lf 8191102050933888303130) (lf 548883)) (node (lf 8338730055520019054755) (lf 819738703521300504) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 104466222612656) (lf 9150611983537613340730) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101305041) (lf 1103496268921569316) (lf 15101305041) (lf 15101305041))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 855785090176237624) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 774704903854850076) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712329) (lf 1008922871206723668) (lf 1712329) (lf 1712329)) (node (lf 130307900137643) (lf 1130525565012131902) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 46731190542357) (lf 1116987273641295883) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 837764094731173932) (lf 1466419) (lf 1466419)) (node (lf 1695947) (lf 9150621013826612281444) (lf 1695947) (lf 1695947)) (node (lf 2007253) (lf 5534689831825006821388) (lf 2007253) (lf 2007253))) (node (node (lf 828746454143238280) (lf 1026943867054456843) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1405189058262908980) (lf 1035926877858742324) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804653068439) (lf 134699570364428) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260685) (lf 6272586620770541846548) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 7453250307880231714852) (lf 1409359877)) (node (lf 15369412773) (lf 9150485864056349065240) (lf 15369412773) (lf 15369412773)) (node (lf 55531042054213) (lf 954873079682203720) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 134701315194918) (lf 15772442819) (lf 15772442819))) (node (node (lf 647185) (lf 3506547) (lf 999906875724726340) (lf 647185)) (node (lf 97318390292621) (lf 8265042150715703230492) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 1117009263874408532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1067481769849749676) (lf 1130534362313244752) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626117) (lf 837769590141796359) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 1008900882987483180) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 1103463281693196296) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781975) (lf 6272568601973985820684) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 128652189499498) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515673) (lf 900819989488533558) (lf 1515673) (lf 1515673)) (node (lf 66526426865737) (lf 1130507970007253012) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 7453277320681902964756) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3211601) (lf 7453313359374526644262) (lf 11074183301)) (node (lf 15503646887) (lf 8265105198911463276568) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 1008916276150272072) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 837753102903230488) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 963856090620674076) (lf 7449485359) (lf 7449485359)) (node (lf 1495237412451287052) (lf 1053959968065929302) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407076245678) (lf 8781316786604770230280) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84023517546408279848181766) (lf 1053944576715079738) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638441930791) (lf 8633913994989921583156) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107619411) (lf 1130507969201946632) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 7674584201973245181964) (lf 1941725) (lf 1941725))) (node (node (lf 121506572181645) (lf 7822122132363240767512) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150619963546) (lf 100064014581814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 6272631657866327261206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490135177) (lf 3391835) (lf 8781650069469870669862) (lf 13490135177)) (node (lf 1351817) (lf 8486529178191163850776) (lf 1351817) (lf 1351817)) (node (lf 126457663258818) (lf 9150539935839179931724) (lf 126457663258818) (lf 126457663258818)) (node (lf 16711999689) (lf 1103489673193881656) (lf 16711999689) (lf 16711999689))) (node (node (lf 1812111379) (lf 1116978477548142603) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 6715425585324827770924) (lf 16040583343) (lf 16040583343)) (node (lf 8117504253868195217548) (lf 136347495825498) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 7231916385199915925512) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346057) (lf 1008922871206674443) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 954862085505450036) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522401300) (lf 1103472078054785036) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195139) (lf 7453313345080875483148) (lf 3195139) (lf 3195139))) (node (node (lf 1843345) (lf 810731501850624024) (lf 1843345) (lf 1843345)) (node (lf 11732696719070832476190) (lf 900822187572265018) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451359) (lf 1103496268250480666) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506477) (lf 8191210135125922136086) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7010528444612839030810) (lf 1204357)) (node (lf 55528894275589) (lf 8412553050711841521688) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 1053944575842664506) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1130534359360454692) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293049477) (lf 3457387) (lf 7674728341350577111096) (lf 95118293049477)) (node (lf 8633913991695816810634) (lf 8412526031313100505116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912455598217) (lf 1008922872280514644) (lf 114912455598217) (lf 114912455598217)) (node (lf 129207851638955) (lf 134703328460868) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 83418980732527781374738436) (lf 94567329153068) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 900814490990870572) (lf 3959873587) (lf 3959873587)) (node (lf 1958095) (lf 125352782200932) (lf 1958095) (lf 1958095)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 123154631360608) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 1116991671688364084) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 1130485979774369812) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 8781343814799604269076) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 7453277329477995986980) (lf 2483134469)) (node (lf 125905692565637) (lf 918817894384107544) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 8265105225299742343240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 195719848542276) (lf 1130534359494672422) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 647199) (lf 3408249) (lf 1071967769371279434) (lf 647199)) (node (lf 103915460010125) (lf 7822338307344378200092) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206509461699) (lf 117655261102166) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574823) (lf 138004682096728) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6641530511650192507012) (lf 1026920779927552054) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112869908) (lf 1035922480751755308) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 114912724066449) (lf 1130488177992351752) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 7674521151578461880332) (lf 2039929) (lf 2039929))) (node (node (lf 1279038238836817932) (lf 128652189614186) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 7896161326730020814902) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287234073) (lf 134700107235348) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522841) (lf 7453313349478921994260) (lf 3522841) (lf 3522841)))) (node (node (node (lf 73735) (lf 3391829) (lf 8781478932684030279718) (lf 73735)) (node (lf 11208532105) (lf 9150548914451132366872) (lf 11208532105) (lf 11208532105)) (node (lf 8412634141899923931268) (lf 8634112164368642523208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 1130507971886301232) (lf 1892579) (lf 1892579))) (node (node (lf 9731940489) (lf 83572212580376) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 1008892086894460956) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 1117010363788755030) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 8191029983444245594120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 102263910547514) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 900818889037381684) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 1103496267042521096) (lf 6107586579) (lf 6107586579)) (node (lf 8523735135) (lf 8191102043237306908684) (lf 8523735135) (lf 8523735135))) (node (node (lf 6375596059) (lf 9150287705672744402968) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 1026920778115612726) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 1130525562327777302) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 8191102048734865047574) (lf 3227943) (lf 3227943)))) (node (node (node (lf 352267) (lf 3211615) (lf 7010591503803715354666) (lf 352267)) (node (lf 1515657) (lf 1035911484695953432) (lf 1515657) (lf 1515657)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 1876169) (lf 134702523154488) (lf 1876169) (lf 1876169))) (node (node (lf 10134659219) (lf 819749699509993516) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 8633886968994110799916) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8707854109071898083468) (lf 1026943867859796064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 8191183105831576469512) (lf 2023651) (lf 2023651))) (node (node (lf 48932092846101) (lf 1053959969877868630) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 963869284760207412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 1103475376589717516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3285391) (lf 8781478918390379118604) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 810731503327019032) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 954865381624414266) (lf 12819325103) (lf 12819325103)) (node (lf 105785658223678075989245982) (lf 1130534358689366042) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 882787996242837526) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 8191291199919214952470) (lf 286725)) (node (lf 12013838499) (lf 7896026202248525037592) (lf 12013838499) (lf 12013838499)) (node (lf 1564861) (lf 1035930175722438714) (lf 1564861) (lf 1564861)) (node (lf 123160269340878) (lf 1103478676735262756) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1663115) (lf 3375461) (lf 1071950177185234986) (lf 1663115)) (node (lf 58827831894059) (lf 1053925884144992280) (lf 58827831894059) (lf 58827831894059)) (node (lf 1477229061658452036) (lf 963886874530332756) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 58830516477995) (lf 1130534360702631992) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12013723795) (lf 94564040146951) (lf 12013723795) (lf 12013723795)) (node (lf 1369155862660481040) (lf 8412535047308448284716) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6375989323) (lf 1053965465624068192) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 8781532959386884407304) (lf 2056371) (lf 2056371))) (node (node (lf 101715094462613) (lf 128649974726663) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 8634085131775761973300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 1130504670935449612) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 5682272796012252938260) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3162431) (lf 855768597501820954) (lf 1597579)) (node (lf 15369281699) (lf 7527172385566955733016) (lf 15369281699) (lf 15369281699)) (node (lf 1859779) (lf 8265060189303468556360) (lf 1859779) (lf 1859779)) (node (lf 15504023779) (lf 1130504672680280102) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 936849883469054008) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 819740901605031964) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 1026937271729553492) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444022773874507946) (lf 134703731114058) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 117108525670547) (lf 98965375369268) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 918828890439909420) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 1117019159881777254) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957988797898440714) (lf 125353654616164) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416639129) (lf 8633913996089433210934) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348761) (lf 1130494775867523092) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178773) (lf 6272640663966070390804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 6789167522324991524902) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 8412670144302153367576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 1008916274136957000) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789605) (lf 1130507971483648042) (lf 15369789605) (lf 15369789605))) (node (node (lf 1433739) (lf 3219847) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 8486457122796149047324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053955576127045770) (lf 9150593984532266614870) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110621361574202983892762670) (lf 6493884492663606050824) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957885309060) (lf 1116992771199516683) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 1116987274044571692) (lf 101716973625493) (lf 101716973625493)) (node (lf 941365585509941392) (lf 1103475376321282056) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 6493947545257412608012) (lf 2056379) (lf 2056379))) (node (node (lf 14832345243) (lf 9329164400) (lf 14832345243) (lf 14832345243)) (node (lf 1414162721943142426) (lf 8412679167994082541622) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103972048137830297449857048) (lf 1130494776001740822) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293467) (lf 882786896731209748) (lf 3293467) (lf 3293467)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 882796792335859750) (lf 79791760533807327459983364)) (node (lf 1515687) (lf 83571340165144) (lf 1515687) (lf 1515687)) (node (lf 14430101705) (lf 1053952272424058952) (lf 14430101705) (lf 14430101705)) (node (lf 1892519) (lf 1130517867491098672) (lf 1892519) (lf 1892519))) (node (node (lf 11879456905) (lf 774704907143184412) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1035913684658733084) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323589) (lf 123153758814298) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899))) (node (node (lf 117659959230615) (lf 1026932874555457612) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015777091751) (lf 918833288486420532) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 1103512759717183496) (lf 14430134419) (lf 14430134419)) (node (lf 1040497) (lf 765688908372852748) (lf 1040497) (lf 1040497))) (node (node (lf 15100780697) (lf 7895981166252251250712) (lf 15100780697) (lf 15100780697)) (node (lf 12685058221) (lf 1035927978309894198) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034719) (lf 1103478676064174106) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195179) (lf 8191120063133374562326) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 6493992588950267789338) (lf 155659)) (node (lf 15235080355) (lf 8633895965198249279512) (lf 15235080355) (lf 15235080355)) (node (lf 1548473) (lf 8634085135074296856634) (lf 1548473) (lf 1548473)) (node (lf 6510338129) (lf 1130507971080994852) (lf 6510338129) (lf 6510338129))) (node (node (lf 42334217805837) (lf 3506533) (lf 8781478938181588418608) (lf 42334217805837)) (node (lf 129204361732267) (lf 6641602571436743295004) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399365) (lf 963886876006727764) (lf 14027399365) (lf 14027399365)) (node (lf 1630361895557480490) (lf 1130517868430622782) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7748434236364146507923) (lf 1035922481624170540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 819749698637578284) (lf 11879686289) (lf 11879686289)) (node (lf 1712335) (lf 123153758945376) (lf 1712335) (lf 1712335)) (node (lf 9224480056518695862450) (lf 8781587002582412951560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 136348770959450) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136281) (lf 1026919678603984948) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430134423) (lf 1130514566540247052) (lf 14430134423) (lf 14430134423)) (node (lf 3178765) (lf 7453160227091591118868) (lf 3178765) (lf 3178765)))) (node (node (node (lf 873787397950750852) (lf 3350935) (lf 6789149506826970382372) (lf 873787397950750852)) (node (lf 11611185285) (lf 8412616101106624823320) (lf 11611185285) (lf 11611185285)) (node (lf 55530236715075) (lf 7896161336625625464904) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772475619) (lf 1130514568285077542) (lf 15772475619) (lf 15772475619))) (node (node (lf 139271) (lf 3359091) (lf 1071957873766629432) (lf 139271)) (node (lf 1351106279510458380) (lf 7896044218846057807900) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99739700883462732043010058) (lf 1053958868554301524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 134704133767248) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190661) (lf 1116991672963498036) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 1053936877918961708) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 136347898544240) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 837755303000948874) (lf 125353654730852) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 16711622837) (lf 7527172402059630149686) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 1103483073708097556) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326229) (lf 7010528441314304147476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 8191147093527231856678) (lf 10000375941)) (node (lf 12282290339) (lf 9150539907251877609496) (lf 12282290339) (lf 12282290339)) (node (lf 117111478853765) (lf 8634085142770878251080) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1130517867088445482) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 774702708119928856) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8486466129995403804700) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 1026938371241181270) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 5534689829625983565832) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84022336846697872777953286) (lf 102263910252602) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 819754096684089396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1103483072902791176) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 6789140486433576091660) (lf 2007277) (lf 2007277))) (node (node (lf 14832345237) (lf 6641530511643681980440) (lf 14832345237) (lf 14832345237)) (node (lf 105015911211163) (lf 1008906378532306998) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 1103483073842315286) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473693) (lf 1071938082557329428) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10268778629) (lf 3277145) (lf 8191291208715307974694) (lf 10268778629)) (node (lf 1450149) (lf 1008889886931681304) (lf 1450149) (lf 1450149)) (node (lf 15503909059) (lf 7896161338824648720460) (lf 15503909059) (lf 15503909059)) (node (lf 16040911015) (lf 1103512762401538096) (lf 16040911015) (lf 16040911015))) (node (node (lf 14027202705) (lf 954848892238331932) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 1116978477548830748) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 128650377511002) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 747672310840082440) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 31337759301653) (lf 1117004865827602443) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642841255) (lf 8486457135990288580660) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522516036) (lf 1103464381473275916) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 925793) (lf 792710506137124876) (lf 925793) (lf 925793))) (node (node (lf 1253521) (lf 6862999526919656341528) (lf 1253521) (lf 1253521)) (node (lf 69823216705591) (lf 1116992771199991862) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 1130507970409906202) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375405) (lf 8191183113528157863958) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3227961) (lf 8781397861293667696666) (lf 548899)) (node (lf 1351717) (lf 7822257240352062128152) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1026922978078392378) (lf 1597507) (lf 1597507)) (node (lf 123709958095056) (lf 1130517866685792292) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95117487743109) (lf 3457383) (lf 8191210153817619808312) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 8633850931400998748188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399305) (lf 116556688998484) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962059) (lf 1130534361105285182) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801155093) (lf 1116987274916986924) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 8633913990591875072044) (lf 3691421747) (lf 3691421747)) (node (lf 14966972619) (lf 9150639028225121796196) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 5682263784414951669772) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 1053965465221333003) (lf 1269787) (lf 1269787)) (node (lf 1405189058262908952) (lf 1035926878798266420) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16577650839) (lf 1130525561656688652) (lf 16577650839) (lf 16577650839)) (node (lf 3293453) (lf 6493947549655459119124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 765702102512386084) (lf 2483101701)) (node (lf 15369281669) (lf 900803496814116888) (lf 15369281669) (lf 15369281669)) (node (lf 55530236715013) (lf 9150539933640156676168) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772442787) (lf 137999850078246) (lf 15772442787) (lf 15772442787))) (node (node (lf 253963) (lf 3539315) (lf 936859779073704010) (lf 253963)) (node (lf 103915460059301) (lf 900805694897848348) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813212455107) (lf 116556689178708) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 134705073340504) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 837769595577647158) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 1026915280557473836) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573325) (lf 1130484879457419272) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 6493929530858903093260) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 1117021358502264843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2039993) (lf 918834387058524214) (lf 2039993) (lf 2039993)) (node (lf 48933972287513) (lf 1130514567077117972) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 8781442893991406600212) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 7674674288259443916838) (lf 13221666949)) (node (lf 1035927981531652258) (lf 8486466127796380549144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377182341) (lf 1026930673720262728) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365607) (lf 1130534359763107882) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288473609) (lf 900803497686532120) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1116978477548650524) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 9150639020528540401750) (lf 114912724082885) (lf 114912724082885)) (node (lf 1076488969238724782) (lf 6789077433839769534472) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546408279781031942) (lf 102263910432826) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930775) (lf 837768495193604148) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839151171) (lf 1103489669972656136) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 738667310608580620) (lf 1941693) (lf 1941693))) (node (node (lf 8117414155484147122316) (lf 8412417942723020161048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224218816401005428890) (lf 8634085132875273601078) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305037) (lf 1130517865746268182) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 6493992586751244533782) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900803498022609028) (lf 3440987) (lf 6789194546121779052586) (lf 900803498022609028)) (node (lf 12416589961) (lf 1026904285441196056) (lf 12416589961) (lf 12416589961)) (node (lf 126458200129730) (lf 9150548943038434689100) (lf 126458200129730) (lf 126458200129730)) (node (lf 2040039) (lf 1130514569493037112) (lf 2040039) (lf 2040039))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 7822230229749414133804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 8456634458) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 792708307113869320) (lf 2007251) (lf 2007251))) (node (node (lf 48932092846103) (lf 116557561593940) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802505322663) (lf 963869282344288308) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 1130493675819008012) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 7674674273965792755724) (lf 3219847) (lf 3219847))) (node (node (lf 123155772539024) (lf 8412526029114077249560) (lf 123155772539024) (lf 123155772539024)) (node (lf 11732696719070564040734) (lf 8633995063081749282874) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105784551419033653416149022) (lf 1130517866014703642) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 8781505945485701529622) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 8781415875692177211418) (lf 1335429)) (node (lf 10773132750418740527108) (lf 8633913979596758794264) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 1116994970223247418) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130496976098770982) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552835717) (lf 3506539) (lf 882806687940509752) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 8486313007608072929308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490495625) (lf 9150593983432754987092) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234498250) (lf 1130525565414785092) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 83418980840614172431630340) (lf 819754097556504628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840803) (lf 9150485875051465343020) (lf 3959840803) (lf 3959840803)) (node (lf 16040845519) (lf 1117018060370149476) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 1117015860944044043) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974297) (lf 98964503134260) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426882133) (lf 1130488178797658132) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 6272631656766815633428) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 792723700276658212) (lf 4630618117)) (node (lf 125906229436549) (lf 9150503878454858579992) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904068) (lf 8634040106774604464200) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 195719848542244) (lf 1103478677137915946) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 999913472794493008) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 9150503880653881835548) (lf 130303739076749) (lf 130303739076749)) (node (lf 927853687049044106) (lf 1117010363385856086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324327) (lf 1130534363252768862) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822122132367603810436) (lf 1053942375476805643) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363446580124630417428) (lf 1053936878321745964) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123709085556881) (lf 1103472077786349576) (lf 123709085556881) (lf 123709085556881)) (node (lf 8120901689) (lf 8191029985643268849676) (lf 8120901689) (lf 8120901689))) (node (node (lf 156132597465100) (lf 136347495825419) (lf 156132597465100) (lf 156132597465100)) (node (lf 32439015923739) (lf 8486457137089800208438) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769369) (lf 1130525562193559572) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162395) (lf 7674674278363839266836) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3424597) (lf 855775194571587622) (lf 188423)) (node (lf 1368229) (lf 963853891597418520) (lf 1368229) (lf 1368229)) (node (lf 8412670170696942895236) (lf 1035937872975020104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 1103489672657010736) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187981) (lf 1008889888743620632) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 1026906484464451612) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849541) (lf 1035951066443415642) (lf 121509793849541) (lf 121509793849541)) (node (lf 7583965233) (lf 7010456377123196321800) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782145171) (lf 1008916277022687304) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 9150485879449511854132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 1130517864806744072) (lf 14430150867) (lf 14430150867)) (node (lf 8523735103) (lf 8781397853597086302220) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228112407) (lf 702645113209454616) (lf 4228112407) (lf 4228112407)) (node (lf 12685107357) (lf 9150611981338590085174) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 1130534358420930582) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 8781397859094644441110) (lf 3260711) (lf 3260711)))) (node (node (node (lf 614411) (lf 3277151) (lf 828755795830571050) (lf 614411)) (node (lf 828759099600830600) (lf 9150620972045170425880) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852101) (lf 9150639015030982262860) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040009) (lf 138001058037816) (lf 2040009) (lf 2040009))) (node (node (lf 10403094675) (lf 837764092583575559) (lf 10403094675) (lf 10403094675)) (node (lf 1369155862660497452) (lf 9150395803058917769260) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1695823) (lf 9150612004428334268512) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 8781478916191355863048) (lf 2023635) (lf 2023635))) (node (node (lf 48932092846089) (lf 1117010363385823243) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 1008905279020679220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1130496974353940492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 7674728317161321299980) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 9150395792063801491480) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 8634031091878768312378) (lf 12819292335) (lf 12819292335)) (node (lf 123710025162959) (lf 1103473179177041956) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 8781532967083465801750) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 8781587010278994346006) (lf 548869)) (node (lf 15235063971) (lf 819738701105381400) (lf 15235063971) (lf 15235063971)) (node (lf 12819308721) (lf 1053944574500356154) (lf 12819308721) (lf 12819308721)) (node (lf 14967029966) (lf 1130500274499485732) (lf 14967029966) (lf 14967029966))) (node (node (lf 1155085) (lf 3391845) (lf 7674674293757002055728) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1116976278525575192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1477229061188648968) (lf 8265105231896812109908) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1630363545429098570) (lf 1130511271360757822) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161207443) (lf 94567328858156) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8633895976193365557292) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 9150639026026098540640) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 7674755336560062316552) (lf 1859795) (lf 1859795))) (node (node (lf 10268893321) (lf 128649974726667) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 1008905280094470196) (lf 1515577) (lf 1515577)) (node (lf 12618104422856315822162) (lf 1103486371706159116) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3260681) (lf 6272568606372032331796) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3211583) (lf 8191291202118238208026) (lf 1335443)) (node (lf 99517413499043) (lf 7822320290746845429784) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 918844282663174216) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 1103486373450989606) (lf 15772459235) (lf 15772459235))) (node (node (lf 7527046286980976582794) (lf 3309935) (lf 8191291218610912624696) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 9150404801462079504412) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081278531) (lf 8634112170965712289876) (lf 50033081278531) (lf 50033081278531)) (node (lf 15906726117) (lf 138002265997386) (lf 15906726117) (lf 15906726117))) (node (node (lf 117110136283283) (lf 98963563118603) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 7896161321232462676012) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 1117021358502314090) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 7674512144379207122956) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 1117018059967332363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 837769593765707830) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 1130496974890811412) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 6789149498030877360148) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 7010528451209908797478) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 8486457120597125791768) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747322053) (lf 1053952271081750600) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 1130511270018580522) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 3416479) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 954848890426392604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1008923972731666518) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 7231754255613330292744) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8412535051706494795828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322190992) (lf 1130496974085505032) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 6789095450437302304780) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 136347898544139) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559979) (lf 963870383332311094) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 1130496975025029142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7674755343157132083220) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 8191264187117543702566) (lf 9740205138888510980100)) (node (lf 1368201) (lf 8412724187497681911832) (lf 1368201) (lf 1368201)) (node (lf 15503843529) (lf 1117002666804641864) (lf 15503843529) (lf 15503843529)) (node (lf 16040911075) (lf 134701986283568) (lf 16040911075) (lf 16040911075))) (node (node (lf 14026940553) (lf 810733704162213916) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 1053928082228723740) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 1117018059967332442) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 6789149491433807593480) (lf 811091) (lf 811091))) (node (node (lf 117659959222418) (lf 1053954472319729740) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015777091735) (lf 954862083089530932) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 1040481) (lf 6789194529629104635916) (lf 1040481) (lf 1040481))) (node (node (lf 1286289) (lf 8412490000317058220056) (lf 1286289) (lf 1286289)) (node (lf 12685058205) (lf 1053942375879884854) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701911) (lf 1130500273828397082) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 8781415873493153955862) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 6272640667264605274138) (lf 286731)) (node (lf 12013887651) (lf 819738702581776408) (lf 12013887651) (lf 12013887651)) (node (lf 1548465) (lf 1008908578629353530) (lf 1548465) (lf 1548465)) (node (lf 15101321437) (lf 1103489671851704356) (lf 15101321437) (lf 15101321437))) (node (node (lf 80999653353768227677749252) (lf 3539301) (lf 909823887658270768) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 7822194192156302082076) (lf 129204227498147) (lf 129204227498147)) (node (lf 1646789) (lf 9150548947436481200212) (lf 1646789) (lf 1646789)) (node (lf 130307900334283) (lf 134702925807678) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1220629) (lf 1053936880133685292) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 7379535393577343860780) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 1117015861346893920) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 999873890375893000) (lf 2040053) (lf 2040053))) (node (node (lf 101715094446217) (lf 8456454151) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279119897) (lf 9150611980239078457396) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577716439) (lf 1103496267310956556) (lf 16577716439) (lf 16577716439)) (node (lf 3195149) (lf 675621313871790100) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3547567) (lf 6789167521225479897124) (lf 1089541)) (node (lf 15369347237) (lf 8633977029991542095896) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 8265096218100487585864) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 1103496269055787046) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 3391859) (lf 8781650079365475319864) (lf 253969)) (node (lf 1351104630041640972) (lf 837755298638151708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291179273090748661770) (lf 9150639019429028773972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 138002668650576) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235077) (lf 98964502642699) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 1008900882047959084) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298487312) (lf 1103458883646619656) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130775) (lf 5682272791614206427148) (lf 16712130775) (lf 16712130775))) (node (node (lf 102264984453258) (lf 128650377510919) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416622745) (lf 8265042165009354391606) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769429) (lf 1130504671472320532) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 6789194534027151147028) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 7010591501604692099110) (lf 11074117765)) (node (lf 12282355879) (lf 954846692342661144) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 1008916275210747976) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 134701583630378) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1140957193) (lf 810731505138958360) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 963856089681149980) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 1035945569556414550) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 6789068426640514777096) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517438318590189256710) (lf 1008908580441292858) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 7822257255745224917044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1130504670667014152) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 7010501415318493364236) (lf 2007261) (lf 2007261))) (node (node (lf 12684861581) (lf 6862891440528599253016) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150620029098) (lf 1053942375477100598) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224209946) (lf 1130504671606538262) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 6272586621870053474326) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490004101) (lf 3342681) (lf 8781587019075087368230) (lf 13490004101)) (node (lf 12416491657) (lf 9150593950447406153752) (lf 12416491657) (lf 12416491657)) (node (lf 15503909071) (lf 954875277229064268) (lf 15503909071) (lf 15503909071)) (node (lf 16577781927) (lf 1130534360165761072) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 1053928084040663068) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 85770363600924) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 1117021358502264922) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 8191102041038283653128) (lf 2023669) (lf 2023669))) (node (node (lf 48929945346069) (lf 1117004867103031372) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841239) (lf 954862084565925940) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522515988) (lf 1130485979237498892) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162371) (lf 7010591487311040937996) (lf 3162371) (lf 3162371))) (node (node (lf 15100747921) (lf 7379508360984463310872) (lf 15100747921) (lf 15100747921)) (node (lf 69823216705567) (lf 100064014762038) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451415) (lf 1130511268944838682) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 8781478923887937257494) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 6494019610548032061466) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 7896044216647034552344) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 1053944574903140410) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 134701180977188) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3359083) (lf 8781505964177399201848) (lf 95118293082253)) (node (lf 8633913991695816810658) (lf 7379508363183486566428) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1646729) (lf 8486511196778003169364) (lf 1646729) (lf 1646729)) (node (lf 131407411962027) (lf 1130514570298343492) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801187861) (lf 94566456066055) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 837764097147093036) (lf 3959857203) (lf 3959857203)) (node (lf 16040714443) (lf 1053967665586847844) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 1053965467436007520) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405189058262892568) (lf 1053941276368257076) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1108007568553951382) (lf 1130534357749841932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326221) (lf 6789095454835348815892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 6789194542823244169252) (lf 4630585349)) (node (lf 99517413499013) (lf 7822338305145354944536) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 954873080621727816) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 1130525563401519142) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253959) (lf 3252619) (lf 8781587038866296668234) (lf 253959)) (node (lf 95119232770189) (lf 9150485866255372320796) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509478091) (lf 1117009264277127252) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929895) (lf 138003608223832) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136348821) (lf 100064886997046) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 1026915281496997932) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573321) (lf 1103464381204840456) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577650871) (lf 7231799293808627335180) (lf 16577650871) (lf 16577650871))) (node (node (lf 156132597514260) (lf 1117021359777448042) (lf 156132597514260) (lf 156132597514260)) (node (lf 16711622809) (lf 9150503894947532996662) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 1103496267847827476) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 7010591491709087449108) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 828753596807315494) (lf 13221798021)) (node (lf 11879637157) (lf 8634040080386325397528) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 9150611991234194735176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65428391780391) (lf 1103483075587145776) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 5435957257) (lf 954846689523597323) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 8486511165991677591580) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301387) (lf 1117010363386036310) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211025) (lf 7674521149379438624776) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615582834835) (lf 1116994970222805003) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 7822320306140008218676) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151123) (lf 1103492968507588616) (lf 5839151123) (lf 5839151123)) (node (lf 1810621) (lf 6272640659568023879692) (lf 1810621) (lf 1810621))) (node (node (lf 2080595991) (lf 8486204919017992585240) (lf 2080595991) (lf 2080595991)) (node (lf 1548475) (lf 1008906379606097974) (lf 1548475) (lf 1548475)) (node (lf 15101304989) (lf 134700241453078) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 6789149499130388987926) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106507) (lf 3490139) (lf 7010555475006696325162) (lf 106507)) (node (lf 1515697) (lf 9150611964845915668504) (lf 1515697) (lf 1515697)) (node (lf 126458200178888) (lf 1117004865827717196) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892553) (lf 1103496270263746616) (lf 1892553) (lf 1892553))) (node (node (lf 3422773267) (lf 85771236130844) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 8412526040109193527340) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 136347898544218) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 7674674271766769500168) (lf 2007219) (lf 2007219))) (node (node (lf 31337759285257) (lf 1117009263874179083) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322647) (lf 8265105214304626065460) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 1103473177566429196) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 828739303156154380) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 8486313005409049673752) (lf 1335331) (lf 1335331)) (node (lf 96114251522628260181950494) (lf 9150503897146556252218) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424664121374) (lf 137999044771866) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 7010591495007622332442) (lf 1597573)) (node (lf 10773348923200854310916) (lf 837753101091291160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 102263038017594) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1103478676869480486) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 3539307) (lf 8781532985775163473976) (lf 112711552966797)) (node (lf 8633913991695749628042) (lf 810733702350274588) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399305) (lf 1008922873220038740) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234498218) (lf 1103512763743715396) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 99516071190675) (lf 837768496066019380) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 900814491930394668) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 9150639029324633423974) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 6789068428839538032652) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 1117015862219309152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 1116991672091082804) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106603545) (lf 1103472078591655956) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 828752497295687716) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7896161310237346398232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 963880278936961096) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603336999258325028) (lf 1130500274902138922) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187979) (lf 3473785) (lf 1071971067906162768) (lf 1187979)) (node (lf 6936768500368374268044) (lf 954848888949997596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634004080183119200394) (lf 117656200626262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 5460866824533992112136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7822230220957885309074) (lf 1053942377691824182) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1387137825643986964) (lf 1053936879261270060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085524113) (lf 1130493675550572552) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264353848) (lf 6051225687487578062860) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10537361557) (lf 136348770959472) (lf 10537361557) (lf 10537361557)) (node (lf 1414164371814629418) (lf 954863184077553718) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426767385) (lf 1130534358286712852) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 828743701202665492) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3473749) (lf 8191210143922015158310) (lf 319495)) (node (lf 11879637129) (lf 1008889885857890328) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 1035937873914544200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958119) (lf 1130511270421233712) (lf 1958119) (lf 1958119))) (node (node (lf 11879456909) (lf 83570400100363) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 9150611967044938924060) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 1053965465221333082) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792661942320) (lf 7231817306008113594376) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 100065759912082) (lf 109959619084299) (lf 100065759912082) (lf 100065759912082)) (node (lf 93696104703966975552176150) (lf 900818889976905780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916739) (lf 134699301928968) (lf 14295916739) (lf 14295916739)) (node (lf 8523604031) (lf 6494019602851450667020) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375596055) (lf 6641602569237720039448) (lf 6375596055) (lf 6375596055)) (node (lf 1548469) (lf 1026920779055136822) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 1130493676758532122) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 6494019608349008805910) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155211) (lf 3318163) (lf 8781478934883053535274) (lf 1155211)) (node (lf 1400875) (lf 1035911485635477528) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1117004865827897420) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354878750920) (lf 1103503966845255736) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 12013707411) (lf 918828891312324652) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 810742499382820908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465227) (lf 1026943868799320160) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 10330573028832560988180) (lf 117657073336406) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 1053941275965472820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1103478675124649996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 882782498684698636) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 810731504266543128) (lf 3422871587) (lf 3422871587)) (node (lf 105015911309487) (lf 954865384040333370) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160269340878) (lf 1130494776941264932) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326257) (lf 7674755344256643710998) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p36721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5e4618780816f23143d3403f966e39543a2803f16261d0c5968285120a02dc03d8297122e03041728e6f230a3acc8708ebd2302462c06880d51b2e359c8d1c045030e2c3624a80749607131c25642979bba0a5c48bcb371caa1d1401f8b130e862cb41428907120a02dc03d840b1cde46148d08eb2852f00fc17783fd1c762c0c1ab84091d0900fe05b8b371caa01ec3a28743007e245c58b8b3f050a468c17782e507fa38ec7378b0d230a3acc87084091d7a3a1414b83571bb9469646488aca3472cdc72a803f08162cdc72a8745162e1d0c59f8285122e01ec05b8e6f230a3acc48d91a181d6465628680ca966f1d143a18a9381062a4a01fc03f016e01ec8d08ebd232a0b2c17782e51c7639bc02f8b36a32b01ec05b874508020d441b98e3b00be07f416a82430fae1dc43fb840b1cde465417d51a180f600fc05b874523020a5c200835106e638ec02f81fd05aa090c3ed87770f3a02f42059195819a39bc8c280d101aa3acc6cb8d6700fe01140c38075019614cc0524297a3021d0c06280c905960bbc172918d1c7639bc6fd805f2316171c8c280d1052e3aaa8bcc4db09810a5e2608eb309b6365a01fc03f1d7a377402e80b7052e0b2c17282eb1cde395403d8b37a30a2a568708eb2852f00fc75e8ddd016e45e459b87450e861c1437c840106a20e847428381049a0a5c72a91951bf603d48d191a1082a2a547559109810a442254ac7430956243c54a51a18f621dd43b987af0ee21e3407a807b00ba4684017801703f6386c029804f04b636fc6cb8d67019e06cc04751a380ba05340ba8ebaa34301743d787b10ee21dd44088773234a08fc8d091a31c36085c00b51a58e0a0ccc894839104b605c46b351a3847e468410d8e1a952b37ec3a2874309562c540cd8519152a079c06551a18ec60e4a8cace8500ba1d2c3a287050de202040d7801b01de03f46df834902da08fc0a68e1b0f5e0cdc3b88811072100fe6ee805d016e45e43a587450e0a1bc48c085ef233201f42e38dfb010206bc8ca801b004e03bc07e8e551b7e468420083510742055474283490f5e08fc3b88e1b0fa607ec19b803f043946860408745035602dc16582e51cde462c06881c11b2d467e3db81fd233b090c8cdc77d0fbd46663a1917e9133231c44c51978fbe02f43be87a0a31b1d148c651958e8a1d0c549c2eb0535065e8708ebc816f102c7378745032e10041a880b9016a02bc3a182fb0fee1fe43b887750fae1e3c54980c70536463c72a8ebd0a1e14547598eab016e38ec1b98ddd03ae37ec0d581bf038236fc6cb84cb0072024a05bc0b9016e464e0fe824295272a4c6fd81d703b6377475e91918b22181a549c0812322463c3018ebc832f031406482ef05ca0bac8c78e3b1cde395475e81fd0c0602e405a80af23220bec6fd87f70ee21f8c0f58287033a065c54951918e8a07ac0d5518f8e8a077c0ed8ddd1bf6463608181aea3170bec05e91898fee461e4618798a30b1d0c06c82fb0fee1dc43cc80bd09fe45fa8c1c04d014146063a1850522ff44ac755517d8e8a45ee0608400a2f319e48bbd16b22eb2d143b28b40a2e71d2438186f1089615e28b8c233225145be3a2916d810206ba8b5c7630ed22d0a8b4c7030df211cc23a85190b2d459e38984470bb215e28aad155103145963898740a2c7082c106870ca2c3056c1c0515f833606da401c8c71005457638a83210691456e398870f07461d028acc20500592036464880ca2af1c4c2ae85db025615ea8aac8c91001454e2a8856ea2a3052c1ae48b191621bb23e5c7cb10bb22f442e487190e223243e44b37966e1d9459a514f90ee220c410514d919221c22c3c58710b32164432c8c910c9452e3a283d107a60cbc14c51498676451e3e58805917a20128a2c5530b99450e01380290c6d450639585a50296162289fc3e30eb144f617582948ab70ba414c454b8aa2156c21c80171062230c3b745418a82030c2a5513b8b3644e62a7856ca26f006c0148458a26b0f4489091338106080c1758298856b080c15a8294a26316442c5810ca25f174c0fa512d868603fc09d50ef884243ba895c0850a26108426251298e2a0ea41ef8346a24f0604892c0fb0275448e3eb88c30fed0f563a283db07a944863a283d4a23f14642c885fe904b230c412511d87c21d6288dc0c303e94466239873308e1445e071818b00e9445645287b4a22711cc888c65b0cc61c32887c3d906460d1a103c0c70059081610282070e1944362898470a21702143a18d632213145426251078e5e1802882c51d0195440e2ea84f6a2031bec38385968a5f13fc29750ff81c6061c0fa50fda1c243aa87dc18121f303ec09e50f78baa13ea87ac6110a1e1522879c7430e8a306a878c2e70da543be0428513097943b63098758a1d735642e38d62a1d307d43078758a1cf165c39990e4a1bb021420d90dca1cb143424690e3883211ca86cc50d21b14386308850f0c05437e286849508e5126e073849b00e9437626a850b0979436e286849508e1436624a8548a1af08f4114802ca1ab17741f48758a1a717743ac50d184120a52867c4a50d15221e4638886a19b1c0c37a86b1219717543ac50c98cda430a29fc5370a7e032a863c10b035143162af85610059430e10482e904a912162d0852309092ebe2d185a7175d4306292852918f5) (ReplayFast.packedGroup 6 0x14648c844b586a2388402f8dcb23ba077c8b791b11cd603bc07e91b31b56160c0a8816f1cd1096e01f87490e8e1d143a182ef096a06948fa825b08020e841b982531672360472c8dcb23ba077c8d881bf1cd6078c0f58dab21c2180c0b68e650a2a398427b8683099628e259cc0af05b201ec8d082a523f20bec3fb87f90ee21dd43f1878f167243840758da1019646c40df850b0362023c002803905121a0c6da4b3996721b6c6ea81d704ba37d470a91b1036247aa59cc743167247ec59e51a18e8636146b781d703be35c46ca91b1037e43840f18d6b1b2205b436d8a7b15121af4540425b807e47d416c807b096a069459b82ef0e8a1024200835106e6094c8ea91fd1b0a35bc8d082a31aea096c69891ef0a0614246c890e11b2946866b7805d05b201ec8fc87fd234236428fec2a5001213f4281850923f2032c07581f30c063ac28fcc7431236243c35e890ca3ab0b6403d8d811cb2372c8fc90e11cca140c8ea51fb8d7a2d0a8fccdcb1cb20b6403d8e6b0a1247568ea91f780ba00c4067817123a5002603d82a501a200228fac4b5034a2cdc01f8e3f1afa47dc068807705a60bbc3a2840923ea1004721835106e6371c00491ef0552351c12d8e02a3ef12d40d28b371afa38fc177803f0e921d1c3a2840107420dcc7218dc723b2077c8d881bf1ca6078c0f58da721c2180c0b68e4d0a2a1b6c27b8e49099628ea8fac5030a1239348708e52a3e703bc07a916f1bc547c68958df0a3df017406a8171017a1e643ce87710eee1e043d991ed80c6000c0a647fd81b2140c3fe4301860202f28f5c0d1007647a604782fb23cf1e3c8f2c8c50ff1478e04291e18a16032a584c7450e862e9c584828317cd477e45b87b2a37b1ecc8d3c8b70f3912d612e84b48ffb02f436d83018f420c043bec77d0ff936866d08df903be37026d0c1d703b6376a004c2d30e860bec8c587f7001201743b88dc70fc644ac14486831ba52bfe03c807b1bc52be606c80d51ab912d6177807f236a00fc3a587470e8a1c1437882c1237a10041a8836506e60d1c06e80cb2392460c6d084b515f2469c19b8e431b9e39646f582d915fd469e6d58d9b1b3a0b4c57fc1d7234d2be63a18aff15f6094c35e8af8a34f01e427e805d01ea462c06c91a70722143473c51a78a1a36e225acddf234e12d26d0cda1234e476415191dd9bce075c6e551d99bc6075c6e351a79b86075c6ef4da18e961d1c16091830e0a1bc41a391a71b42377c25ac0790969469e6f38e071b9639646d580f50721460e03f81c923050e4602e833702da0e440a691d71021368603f82a31bc6371c721805d01ea3684050802f009a01146d391a71a8d36863a181c903c6369c19b816d13f227ec35c89fe896b13f43a58747058201fc38287031c0e370c6ef8e031c16017407a91d9014a028426381c9021a3684103816d082a12d40a68e110f621a0c3ba91db908212ba8ecc05d005e01340228da11a7e469e0b691a6a3af230c3d751d584ce352a8e9c063230f02f48c38780a38722943e151bd85de1d141268400a36b1d143a191d2807f1d2c3a387450e8600fc8de807f238646d4177840b0582474e104829ea36b470c70d8e3b03f2017c01f82a10e961d1c3a291b5015e02e42058e6f05820bac20091d186a24702891d12305f546d68da840b1cdd46d68e18e3b237a01fc8da803f05421d2c3a387450e860bdc16082eb053e009c8b78dfb00f247448e780d9232a3aca8e8c2eb237a01fc8da84fd0195473e16791cd80be462a14bc2970fad472e0eb814ca38f0bbc1c051c3a37a47246fd91c306a200fc15c8e6f04e6359c06a805b056e3954166807b00fe46d415083fd238e032c3b884fd0fae462c8c981d71c760dcc6ee51c9838246c28e3c0d5238b1fdc17d51c3a37a00fc15c8e6f04e6359c06a805b056e395416682a10e8a100420482ef1d0a38ec0fe82fb0fee1fec3b887770fae1e1412183571bba470c0af80fb1b7e00cc0bb8062a387016c0b4818100c600cc6df51c185f6448c12151bf91861f5a8dec03f081606928dbc8c50f7d06963a587470e8a1d0c16282c901060bac0d251b5807e1d2c3a387450e8602fc060830f01ba0b1416481a584060a7a01fcb371caa00fc2058e6f054a365c06e8b371caa102c737803f054a365c03f82a31c36013c2048e85014207246df81c11bf646d40d881a4a36b05ec75d41a5807e2cdc72a840b1cde0a946cb807f0546386c02780a1039236fc166807b01e646dc0d28ddd00ba075c8da814d0f661ddc3ce80bd22fe460475591bb9d7a46e627f8a94834b46dc01f8b371caa102c73782a51b2e01fc1518e1b009e028405281a522fe3aac2e38ebd0b2246ce0f58600a2ff1d0c89541a58e8606948bf518f817a1efc422c8c50f35069673782a51b2e07246df80f3098e0b3403f807b0e8646cc75984ff2372463c75e91bb108a1dec3e181a50506078c53051bb80f61d1425882831432079488f51b983421efc3e187750ef61e6c42280bd001612b28d9c4c721c2139c75e8ea12302076c8d951b7881600fc59b8e551cde0a8c06a8e1b04e6359a8dac4091d0a1d141a8835708020bbc71d51b3882e068425687c3114a21128cec0bd233a1e828d8c745235f02040d551ad8ee21e0403151ab81f6057a8d4c7b5114a1f728d3c0d5122f053403189058f5e)) (q (ReplayFast.packedGroup 6 0x37dc25784811092019c3bf878a8caf01fc15086db1bea124c070850d11410bf659c81fd05a61d0c14487e30ee21fdc17e82fb0db61aec06a8df5167e34ec249898485f300fc8d1825b05f21a0c3a19209147238da17cc03f23461a0c28384a116722bfc2f584b505a6017c0fe920b077a0be432b91b30ee21fdc36c8302a3671e643f180bd033a0a2a60cc7631831195e3a1920285f30a8459c8743019a036406a80d105f2195c90691b319d9483651c8eb0a36746cc87e4657947236521dec6550cae07f434182d30e961d1c3a182890fc61dc43fb82fd0d762cfc67890f3058208bc2e483bd042a345c31e91a58dda4694442520b807e468c34187432413171c3adc75b19e1468e59c8aff0bd600fc25a82d304b61d0c70e8de300be44ac51c91a31c92394c28381db0b8e02f43cc87710fee481e18192018d761adc67851ff81c2475602780a08bd72ce401f84b505a6096c3a1912b147217ac6238e1d1ca6378c724850900fa468c02f8a391ca6076c8ea918aa347033406c80d501a239346a391a31af9475651c8e530b8e076c03e805f16720a848ea80bd019a036406a80d11c9a351c6be91b3a3ba12548d951d5854201f402f87450f361e743ba87770f7e21043ed8247048a0d44008801522fa10040d084ad018a06c4263808d014e35f2623c7450e86020c175829b188e125c4c2c1a5008a47522f5ca39167200fc25a82d304b617ac8d0868323b637844c28e36a3b701ec02f81fd0ef60a248d3c7d919d323143f24985807e096c25a85eb23421a0c283827f00f60b4c3a587470e86076c2e3898519d22cb433a82c1045609c4677827316fe462c3a18989019a035457c8d4f0a1a0e2c06583fd179d468603d8a390e8644ac59c8df11c5a3aa40ed8509239e033406c80d501a23a8c6ac91a31b1926be0228b0c8bd701ec51c874322562ce416982a105460a944d786db05f217ac6f88e2d1d52076c02f877b0a12465a74ed1a70fb517ae3a185070d063a742f5805f240226122f5c5070d063a7403d91a100fe17ac3bb87db0ef638c46ff80e10a1a013c24988a1a3b615222f5c07f0e861e7445080bd0d8a076c2f585f31bbe37d466f804f01c2476e0f580a09d3b01ec6ca8e191c6e3ac403f804f00be0384052877b098e139c3ec8e9d0eea105c8ed49af94722ce416991ff0a0e1a0c36088a10eee1f6c4d78e37240b017c3bd49af8e8626bc676877b2403171c6f051ff854a0a8c150807b14721d0c8958b3905a636346f88e2d1c223aa402f877b009e14240ed87d90fb61dd43bb87bf0f3a228405e86c101b20a0c751807f0e8644ac59c8df101c21434050919103623aa40ed819f01e6460c6da51a180f635e46b88d9523421dea8fec79911861e32623c7450e86020c175829b188e06928eac0db23a947e606882a905fd477603f8045014146ce8d991d5830e01d28d9c74b0e92011402381d4967b142c59e51a18fb6076c3bb91798f3a02f2623c07f0e8a1d0c175829b08020adc1b3827c964307dc14f477b83fa091225ac25b007e12d459080cd0ef6311c02291fc988f38848ff8e3f03fa2ce46f380cd01560b7402f87431a96035c732840921c209f4735804f22f21dd43ec82450ca644ac24990e51cc2397c34185c7188e1204734517980fe46843f288410a1a2cf473086830b8e0a2425882a1098e029259ec07f0e8645e23bdcb21015e12d401f825b1c420b7402f8dcb23fe38fc0fe91b31a9647248ea8de7048603d43ee877b0f6a05340b88b3ca367096c710803f096a47fc71f81fd1b962c8405782dd00be09ec72c83572392090c6f387dd01ea1dec3da814d02ea39a2590c4b500fe096c710803f23f247fc71f9201019246cc59091dca36707f416e805f0e862ce46f391b3048a44ac7308683232239ac2e3920399e21aec67651b39672379c8d082dd00be1f6c3bb879d236602f2900c25b1c4200fc25a91ff1c7e07f403f91f923420b7402f87450e0a1be420083a106a203741c0824301962ce43ed8de70eee1e7405e81db0a3239aa8ffc07f0e8a1d0c38286f905d60a6c15b8401053e0e8400e80dd070209f48fec18723f7125c03a51f98e8a1d0c03c807b1bce38fc8b782eb23eb009c14f51dd9b96468416e805f017a1e743bb87db23aa017c3a287430486464c0fb8e3f05d60a7a8eac357167b102472c4b21a392477225ac03f2342096c71082dd00be1d140d28d81166e01dc71f84b516422cf405e8401019247546e591dd03be46c473591eb83d6180a8eacb391bce46ce0ed91911cd52cf60fe807705ba017c3a187990f361dc43ba87810fca44ac730868305120a9c703827104e639646a5803100c605f47344b21896a45f43a281a5166e38fc6c0803f01a6033c7328d4b0802032459e82731b02381c1538d810e921d1c3a1912b21ca398472f84f90d0613345904b3d8e921d1c3a18677225643642a281f109f2012c03a44b584b638840d28b371c7e07f46c08077007e468416e805f0e860d4412187d90fb61f743ba87770ef61f943ce87b5167a399425a80bd019e44ac6a58e6104e61a0c70382a7051146863a18507231b44ac73044b5896a2ce46f381db21c239aa59ece21034a2cdc71f81fd05ba017c1a882430fba1dec3da87db0eee1e746c0807701a6140c05e84b51672379c0ed8a391cd52ce6040918c9473) (q (ReplayFast.packedGroup 6 0xdfc3b28b08a3d72ce43d38743074227e61da876317d11e9e38286f90e862fac18fc3a106fd0a063a586f10e0a1d0c1e083c3063e0c6c18b82810f4e2fac5cc839b06920d1c8ec8ded13f248a469d49f9854209ac6f382a5230635c23d3c27f05421e9c91992271a7627e48f58d71054e0a946ef826b1bcd27e607182a10816379c1528d7123ba1d2c37887050e8610248c1834903c627e28f5c07f01b64774912874b0de21c143a192351b8247ac065840b230607ac0048349170a14745bf85e31bf148d691a9237a306367291ac16d081237aa919c2a11bda354c9168d8901b607048ee522d854e0a94706826b1cb51e9e3a2922d1bda020459c8dd1035e472407e8d891b66033c0b5923100b6018c3c08783118623143eb87a7232638a408c8d89054e0a9470682571cb504660408745245e36cc08c81b1035548be0408745245d48c60408745006200cc6c48db3245f03f40e381aca45b09fc91392298e8648ac20582a11bce0a941518d711bbe013c914522b87420ea45a4522980fe1d2c37887050e8637ac06e9183014236741a481e302ee27e2913c74b0de21c143a187450102476459c81ab244210241a4840b03c636ac6e58e5902da27e2912c2f305ca0022911d1c91b01488659c87050df21d1417b800905e6102420083812392097465c518381ba460a90fc74305e6487628886d0a4371e9c4628782a433378c3418df0a1d743ac69d45f389fa145c288851d0be6462c06c8eb11d46171c6fa45f3833a17cc6fc521785ee002490ac2f324271d0c908c51b0da1483e3a186d0a41714440655209859a0b3c70e52038a3a180a8fbc2f700120bcc3a187450802094c8f9c51b0da9228628288a0a3d71d141b38400a3b7036c8ee51d981fa45ba6bac36702bd311e18b8c46908b02f442287e48fc7230c3f14cb9997235d46be51c58e8644ac72451b381060bac3a2874305360a848e751a3817a3a748c951a1916e1f6a8becdc71b4e351c87ec16b0299373e06a80d11a6132e615482a51c051e1645b878495f7017c8d947758d0638b23b8c7430a0e228217cc05d017a46f40aa400985f2096c004917f1c590be63a1912b05f112d606c80bc85f3096c17c840905fa0bac37c8705070245f402f8775001200fc25a82d30e961d1c6e98e7515f60d5c0fe82430fae1dc43fb8cb901aa03446ac8d8d04e60b048d14cb985a61d1417d830305061ae45d54c47867245541e04be191922062596c1731d4d1dd63ba800905f2096c3a1912b15f7311c724477580120be401f84b505a6096c3a187050df201ec204838122fa0bf4062917f1ba638b473a805d03fa0d5c8c987d90eea1f9414482a105460a947088d8d2306013c0508db503c62832004c40900112986144877f8fc61dc48e2477784e20b021dec7e523ca0bfa004cafb007e141c17c84b504b61d0c38286f9070245f417e80c501920bac3bb8dc71b9e1a0c3bf80091ade47246e083bd05420a8c6e1804f014207ac3018ddb0b8e29845e743bd8d0601f416983bd23b529863a587430e0a1bc40f181c914c20d241c48b7e8eff00fc17c825b05fa0bac3bb8dc70d06032425a87430efe46c48e481eb034a35bc30182a51bb62cfc2f98b2c8eff02bc01f82f904b60bf417587771b8e1a0c57d850700fa12d41698dc11b4243843bf8dd48eef096c17c82fd05d6032437c870507022bec25a803f0e861ddc0eb81df17c20d5c65c91d91b421a0c8708df50db62f9a65cc74322de46c407e81eb03c6180c7298dbd0d0628360b68a0c97c337ac8d08e808eef096c17c82fd05d61be401f8507096a1d0c38187771c861a0c0048d85239237ac5f090e11d02171c73e85970b0a32e25f0c03f04b60be417e82eb1c861a0c57d850700fa12d41698e7901b21dfe36d877e8eef096c17c82fd05d61be4382838115f6017c01f8507094201f425a82d30e860d5c8f78be11a8e1a0c0049193179e34c43ed91c90eee34ec3ce90fd15f202f25f0c2fd05d61be4382838122fa141c3a587470e8609cc16091a317c2445c8f5868300122c1c6bac2a31ae9445e023911697c309cc03e82d30cee127c5f086831c0635f472682a90ff947ae8f98e030722369a8d1c04523ba078c8fd4be18e862fac5f386bb17c12bee01f850700fa0be425a82d304b61c1437c8dc5188e38743418409070238948be82fd01922bec8d191eb04e6350a8f5c05d01aa05c405e918b23ee1e641508d790ee2460c3c08da5236700cc03151a383ae077c6f08e37234347ac8d84afb9c4a38743a587470e861c1437882c11bfe09f41a382a315f62c1c1c4833713d2062c6d24c4785d60bf24c2c27b1a850bf63a287050df210241c0840085f3096c623825b0e860be417e88a1a25638b22f5c8c50f1d0bf601f825b167217ac17c82fd23462bfc25a82d30e86017c8958a3923423aa415082a3054a14240ed8e111b1a09cc138807f009e356473a80d5017a1e643ce87710eee1fdc3ed919306a245f4050918303c60c0c6da86bb0d6e05dc542477f83fa017c3a18ced23661dc43fb83028caf0d448c942fd8e8647c217cd1a316722bfc2f58653096a096c01f87490e86141c34182f91bc2017c51c8df905fa0a8415182a51bbe35c4139804f1a76035432b877f19da34a42f186151a091dfe03f849301c214348728473014a37bc20a84c7006e) (ReplayFast.packedGroup 6 0x20c158829ca3d71d8c68d51d980b6033c047806523ab1e143c851b581ea05328b7c3bb050d43ce3b58c529cb301ec1434d1782f205cc6cd4beb8e961d1c3a1874505920b1c59fc2e1053d216e3a1874510b5206e463881a927b22943f448738fd621fc3ca42b980fe037c15c91d490b70824174829e908f063420947fd918e21ca3fcc4930a891f5e3d080bc8eff37b459c8dd08eef231c42d43ef862e0cea0d5c3170781046608c831d108e06ac1f745f384f6354a0d5c7770be6396c3a18745035e06ac8e4802701fa06c46c48db300ee034401c808f0f1e23143fc82fb05960b3414f8e448be72ce43a587470be61f5c20991c904e20b222f9c7050df20c7a1f7c119108e37b472c87d7063a379c168874b0e8e104c1f78de315fe2cfc1608de104de07f469d828901aa1dfa1f7c74b063a211c6f68e5908260ecc1d485f31bce04643a486f10e861c0c17482ed1bc237ec02f8d1707de2e645428beb06b637040af80fb1b3a04542bd8cb087df0b443a183ed07de1d8449e8df90ffa43846fa4e598be6211c38286f9049e36161d0837c9a2f37ec6f387430e8a43cc3b08df921c237d460cc6db182d17ce423831d023230642f98de098331ddc3a591b5167e30361d08412967f37b43a587470fae0b04590c25908251f5e3a18745181a2c522f9c119063a1ddc423874b08260e841d985f28eef1d2c3a38743010601fc162890e8be7017c18e8de7108e37b416881190e8630643bb8beb127a2f3c59087d711861fdc17d80cd01b2032c6fa85f321c237ec3b08df88eef306418e88471bda04643a587470e861d141f6835b0eee2cfa60cc31d108e37b408c874b0e8e1d0c3a28b15174a0d6c3bbcdc102be009c14f87769643017c3a187452326090c5908de2908f0c7408c8847242e379a4f4c7db0485211e912874b0e0a1be43a387430e8a020459c884723b245bc0d58409004e0e0414f91c903c647dc16289e91b9636ac0b68e58863b0464205831c97eb09841c0431d86160c72583c27706f90c765fa8ded063a1c1437c8743167e0fb458383a123d5303659f83ed160d2fd613b8b3901020c7438286f90e861d141bf830b167e2c1c1f681af0356374473880fd03c636cc0b689e8863b1d0c3a2830b1629046608c840b06392d4e45b87db2325046618e811916a609dc6f687430e8a254c1508deb06120a6c6f18bf51b0a0d4c6ef8d171bc12fd63a182a10e8a254c184829b1bc61c1437c8ba52452095c1be4b5384ee1d0c3a287050df22ce41bf8ba512a6301c879874b0e921bc43a383090622305c0d781ab2392032c07e81eb03c60d246068a1d16a6178c1c48e810a1e145427b8e790a4e2fd218ec119063a48cc3a1874521e60ed460c522185161f9c45b87db0ef62c2632986ca863b0a8459b831d1bc6379c15182a51bbe35c402784090e861d144a980dd014237ac0f1923514390c761508b370e861d144a98b3923b248840d584091b9636ac72c816d03c6287208cc2a10e0a1be408c8b37063a2c2459c884724420e0413092231c7e0a9c12e8e06a46b460c6ce817b1bed48ae3b48d289a2f0a8c1308de69693102c6f34b098232102c1508b371bc648940048de7054a35c403f881981ba146c06547a784ba0e0218ec40902310a0618b833882330c741408e5b04ee0c7408c8ded054228343d38e4485030c746f682a1141a39141528b4882330c7414088191192200418d8b091a2e0d4442382a1141a391459c8dd106ae04641538b489c873a242838e94941b02043a1874514190466738808105421d0c3a28e0d067209bc1348d531cb604646c482a51c8a080c14e411981aa48c459c8dd1245e36cc078816b15f6486c08c4d1786a2211c7148d1704ba383268bd16f06a2211c04082a10e861d14013829d1c8a0a8c1308e5a969347246c448478e8a211a584c351063a1d146f68847a44a100218ec2a10e961d0c3a283eb16120c741a883ed1376211c6f1829d0536009c10482e11bc2104c1ad83b302be3702423c74313760a843a28b39108e283614e802722dd211e6e3835b06aa38741328e42863b2c241f582a10e961c1437c87430e8a0c74423808116720dfc2098309035e06ac14d80fd03c6371c7218a0d1b4d211e15087430e8a378c423808313f307dc14e431d87421d0c4fc8bea85031d0c14083eb16120f1418e831b062e211c9158b3901021d2c37887050df21d0c3a2837f16920d2407e81ae908f0a843a187451bc6020c14e829b003a00ac10182090182032416582e105da13146ef8de11bce37ec6f882a900be090c03e85071ae21f7c052887f098e1e8442384af082e37bc2738df501b21b6c05e83ef1a512c261f58b091a2e48a4138922904da48ce3a58412a4530a843a586f10e0a1be46ef82a3054e379c6b88277068e47ac6f5874316920cdc91b51eb84c20df2705c37d04ae104a68bcb0907da345c1388d8587d61d2c2098deb04ae0d4c6f04d178e0a1d0c6ef912905462e646f382191a2e09dc33c8deb071634aa584c3eb0e0a1d0c58483ed23d644a45cc8d8504fe10448e48cb91b020a9c7034d8581021d0c3a281ab2392078c54283891b0a0a9c70551eb8e9647ac913c26d082547ae04087430e8a0ed469581ab03d61dac6844b0987d647aa3d3cb390f4e0a8438286f9161147ae59c87a705421c1437c91eb1613)))) (q (q (ReplayFast.packedGroup 6 0x5e46da43f780b60fdc4f48828a4433a048c0807903b6473c165805b0b8e0b8473080d5017a1e6446187811d560bac74487612516488432990e51d2e00dc03384811d4d488605e87a110fe229c36c86c2a39f4a2c74085c71d5646040ed807900b6488472482d925464abc74491cf017a1e743cf88b7114a1f6c41592a724bd473e06a91cea55f39243a283bb0ec2256c955c0eb01954a8e286928aa4433a042e38eab2302076c03c92a32442498a951c0d5019e398491d8d8ca5173a042e3918103b601e402d8ea301ae4a8c16580bd0f3e229441592ab1c924a2c956d2251d114aae8c0807903b63a8c06b805b059602f43cc88c30fee3aac1708e61254b1b6c18152a38b8e3a8c06b8e811d5646040ed807900b64a949318e4905b202f43ce879f116e22943ed882b24be4a8c74492a78816096a951cea31d561d141dd876112b6032c0748e610db6307a92fc2d90e8a38b492f8e8908020d44951526380b61d0c3a2808310b60a7c716802b03ee080c16e8e11017a00d43cc91971186194c93152a58b8e3a8c06b8e811d5646040ed807900b61d149108e4905b202f43ce879f116e22943d987db10564a2c949840106a24a8c716837306ca4a5c73a80f502e20532951c05b23254a2e2e38eab24bf0eec0ed82d90ec20fca910c0c71d02171c755918103b601e402d87430e8a216c14f8e2d004e07dc10182dd1c2202f401a87990f3a230c45b87810fb6018c121816906a2057c200929706b63a22740c74322563a02909c7850fcd3a0692f8e8100f2016c3a18ea92426144494582cb05ce0bc417982ed1cd638dc7498e5301aa07f40ec92a309524882951c51123df016c3a191eea5174874909d25f1d5201e402d87431d62035c27f921301920b2c17882f305da38dc7498e5303fa07648f74e1980b61d0c3a2885b053e38dc10182db2516386292fd21305e64a4c90985c703b63a0403c87432256497a93cc0d5019e360292fc2ed05e20b9c16580c900b639247308e2d01aa07f43a186cb0ca609148cb87db0be222dc41483f2a46f214429651ef9612465a8e7c40b1cc1468e3a587470e861d14041829b053e032c10192a69d0306748d191cf1d020bcc9528e929d03376c03c87430e8a4a94749840106a2497c2058409244639ac7408e53059a47bc27e86d0a39f066c0ce807900b64a8c8e7851f25560b2c17382f305da49e472292731cb6033c01882a5246e023a955d1cf243b144490751cfa546473c1799292a39f473c28b920ea39f4a8c2e391a3033a01e43a292971d123a8c17984010a020d4417e840b0812488c7308e751c920b348f751a3833a1d0c3a291cf254a3a4c179840106e638dc90e82f30e8a10041a8805b0e921d1c3a18eb101ae468c9568ea8a3473ac403c84ff2556468c72952ab9d6213fc03c87430e8a020c14d91b3061639aa952c0790e861d141dd8e530106216c17692a5053e38dc75481f705b64aac90e8eb0a557016c3a180d709fe465c32991f2a39f4a8c949921f25464a4c17985c7033a01e43a487470e86473c95592ad810a145c26084c50196106c06e84faa5573a8c28092aaa39f4a8c2e3819d239e4a4428092a51d454aae02d87451d123a8c17980d708020d441b98e2d23470b548d151cf8e921d1c3a191cf010a145c26092a5098a391420d82f309f64aa606e80caa39f01e43a187451c923a24751808305d6216c14d80d71c5a0a848e7830b1cc14a8e2e3819d00f21d0c3a283bb2522020c42d82ed053e07dc952921d25454a9e07082c8a54b1d14041874305da0a7c015851709894a8e02d87431d4638b428d80d70a020b6c36a92a18ca6465a945c0bd006a4a2a93cce931d1a36242e39278a53f1d6c744529d9bba3a5407a83bb034d4a6e6e88dd3253349fc94352518ec249423d1c7a301794a0e1dd87430e8a4a0a94bcddb0b8e374a94acddd0a0e374a940d29505ae0b649408e94a52b488c7229281249d4a3e927928ea5271d0c749912b0b8e3a22948d1c50b8e394a947ce4505b23a52946c0bd25171e64461878100cd4a2608c92191bf54a1e34184b2a49f0b5c92752858f0a2152941c6830eba306a940c743249549fe16b83bb002600540d384ab051549f615182faa4f71e6405e5279967a3a2293bd25305a2391293ac7430a0a47c28c4d189060549ce3a1850524e344ac744526fa4de0b7416f8e28a4df38ec16d8e94a4db44ac75452638f02498a935c683180d49a62cb8478a32f465c122475b8d061d6a933c6831c89499635a8008a4c711cc23d8066a4c3231c457c8af0dd9497e17e8e9293d322dc4f4525780b6495a92ec3bb07e1461e3c287fa80d7461c035525b89023a4292cc05b00d5495e01a8062a4ab39548fb8e1aa35b016c8d6525385ae0b3472d52518d063aa2917c031006635e49178da491431d0c450524f85be3952926ce8906aa39d2925c6610da9245e02d91ed10fe1f7c1218011000a245a8f6c05b0f121edc8f651818a12460274ece9d048d492605e83f50f3e229441551ada35a1e62923c7430a0a44ac6e952459cb60d6c6e552438e8a0b9420052418f420a1c3f5c87f0fd548fe91f8dfaa3ef080c8fb523f8776395241ac8b7106948f61708e1ca47701fc3a1874505660a6a91cc2e70da148de8fe80bca46b1e6c05e52299c7e0eec72d52238106216a8fbc7430e8a) (ReplayFast.packedGroup 6 0x17dc3058e5105c2498c256852719e94b8e02d80bd0f32230c3c08067000a465a932c0e903e92876035807900b61d0c06380c909fa287474981db2256146c744926f1d2a02f43cc879b118623143c688411c32001c932875b8eb63912932c7430e8a48ec14d8d890542132c0494e19a50e12b472284cb2476362250ec4fd00d601e402d87430e8a076428d926f017a1e6c3cf88c5114a210443e912b143a38649328c7907764a1c60592cf8ec23aa263cc51f0e921d1c94587610bee148c2568c79238a48ec27b528b9d52394c256923b09963652932c05b00d6146c27e807903b249bc05e8e190f3e229443e9265143a120c23d879d116e1f6c20a80152516160c23a865304894a2e0ec84fd0bf63ada70cc79b118a1f943df81d900f2466492a927f1c3149960ec84fd1c6e183471d4a1d8e8644ac3cf88a510fa1e6c462884103b213f403584a31c322874306c7610c1a17da50ec1d909fa0324063806b00f2287270cc79b118a21043df81d909fa030c063806b00f2466492a84ad0776131c26484cb03463a846cb81b100a2028a50ece191d524a1c72945fb8ec217ea251c79911861e0495f41999b1248ec722406b8332287403580d501ae4b6c20592ca80d71d0c967926500d6128c177924b04b5499697192e524ca01ae0358199143a4a2a972d2e30d6a28743a192e51c8744ac72152e3a59e287474a92df09454a0690f8e948947066450e92db00d74b3c50e806b259a3a5428184a304b6396c16992e2894701ac171840b143a4b3c03592cd1d2a140c94092e280d728740358e950a06128c972d26f25c7066496786070b06287403c805b1d2328e46e88e9101ea075c0b992e1817a46f40a7406ba59e1d0c03582cb0da101ae50e92cf0e864b7c035912b09fe3a2296fc74325bb0bcc368406b8332287403c805b1472374474881d702e6120c03552dba1c23a3296cc37308014a2e870928aa5af1d0c969c08509894b3e28c8198943b066450e80cd01aa033c06b92cb25720eec967807f0a324b448bf90e125a54b561ad868317494b4e28c83eb0bbe1c1437c87430e8a3a8c90692c51c620e141ad8e81174a1a0c75952d185c6032a967d0e11b214b2e8708e64a5734384958cd9124763932757ce552476365a6e1c7430a064ac48cc4a1da2fe2872596c47f0a5528766e181d903322cb427e8a1d1472374c75381731d5e4b34755850325713abe6e982d7254e38b250ec1991b862cb41dd84ff095213f430185df0e861d140f890e1143a4b140b98eae965b370c16b81d9033201e402d80bd0f3a22dc3d992cb250628e428c8dd30c0e03d42c18b2d029d4b2e6e182d700f2076402d80bd0f3a22dc3d981990a324b0496592cd8e864ac2960c5190c0e160c02d92c101ea053c0b98ebaa597066428c86070b06370c16b807903b2016c05e879d116e1ecc3a18e3503fa0fdc96092c9a5861b2a963d0e1258b48346ea52c380b64a82960ca391bb90fde0ec807907ed4afe02d800700cd4aee3048530a373143c28e8eb29b871d0c89581992372370c2818507257343847514dc3a3720b7c0ec819900f2016c05e879d116e1ecc6e19223147214646e3860701ea160c0a781731ca1370e8dc819925664ae40cc81d905be01e402d80bd0f3a22dc3d98dc31c6b016c51c85191b8a181c07a8583029e05cc71a4dc381060b7c02d80bd0f3a22dc3d9879911861fdc1f587430e8a4aec06486070b0628e495e8dc324bf0a7415082fa9b871e7445b87db0f32230c3c0805b005607dc10182450486194c1ad91691b8611ec92f52bd80b649147348dcb02e6054a95dc0830e961d1c3a1874505360a7c10182c90a324aa295cc08303320b8428c92b781d2032a959c2df00f2076470e8a390a324acc6e352b58a1e181a8dcc199255e3aac8dc8e550106216c71d83eb24de076403c8a390a323774959c60701ea0d6c2c182f8a4ab1e7445b87db0f32230c3c08e550106216c71d83eb24de016c3a1874524aa0b840fc9257053e090c0b4802706a20d6c0af8ddca55f1d0c28e92af25630bc492552af8a3a076491c92a314724a5c70e8e511b8e4ab60b992a786b6245a951c2d105b6388294bc74305da1b4291cc51d1d031d0c91c43f781ea0d6c17c41998e8644ac74083f71d7a01e4754819901aa033c7358d9508163a4c91d8e530d060eec13087430e8a306c06a8e6b019e365491d8e5301623af471b81fd05161f9c45b87db252e1aec60b52978162016c3bd523b85c248ea0ccc3f71d5206647498e810947102c00441999d020fdc75e819924464a0c72941999d020fdc75e850700f2076402d82df017a1e6c46287e51c6e06647298683077607f4145419987ee3a0475e850700f2076402d82df017a066473586d905be462405e419981061e6c46287730f32230c3c683f700f2016c3a1874505c248ec14d829f1b2a0a840fb80311cea023c2518199002d4a2e2058e8ca4bf00d403351cf810a473a910c41b01be13ea8e7c50b01da032a742c2771d093a5601f8e9487ef1d0c89583f69ceb00c404943f78b8e473c95685c7244239248e782cb1d023aac8c081db00f2016c1dd876107ee0b8c73080d5017a1e7c452882b07e527a630485f887ef3a042e38eab0ec2488472483bb239e0b2c0ed87451c5a07f41fb835106b60d4c94b8e750312288c0af80fb1d4e)) (q (ReplayFast.packedGroup 6 0x39bc0ec806b1c4248a473592630ec238fc2fb91a3115f1824060850d0926152207bc06b0e0a1be43a1874501ee13f428184ff18f246646e192df225628e47448e2d255e0e146e983bb06b62e8a306c743231903de10e80f7001203dc035807900b61d1450e860d115e488c94792bf03b202f43ce88b70f6627e436d8e4718123a741dd923d0c0d27e607b88af24464a3c03c805b00d6287495f81d9017a1e6c46288410fca1efc3cc88c30f0206543a29190915f183445780f724de2874035807900b61d0c3a2923f1d2a38a495f86db259e020c3298301232e0a844fc523f81ee49bc03c805b017a1e6446187f7143a4a9491f808301ee49bc03c805b017a1e644618781143a466493f806709063aea93fc07900b602f43cd88c510821efc035802f000e000c01884ad034249fc6cb84c703620a84054523f81ee49bc03c805b017a1e7445b87b30f36231442087e50f7e1d0c0358a1d2256183491f86071c6a4b0495985910b060fdc94d460d943a03dc03592bd24464a3c95f81d90c194afe3a18e951c8a1b6c89592c68c1b01e402d80bd0f3e229443e879b118a21043f287bf0f32230c3c0922301ee01ac0ca87450a323a743069190a57b1464748874300d603dc50e912b24de0324063807900b61d1495e8e951d121b6c67683010d060a8414d8e44a57b146406480c70e861d1491f829b252b0a8493fc0792317016c8c5523f80f2016c05e879b118a21043f287bf0f32230c3c080f700d606543a28e9d1c8e46468cc8e55247e49fc95f8c090a4a12b2723c6db0ec233d250ec21d01ee01ac03c805b0e86396c737929503b244ac16f808310b6398405e8e210f3a22dc3d99191245239ac3b08e47143948a630385910b064af250ec1d900f2016c16f80bd0f4221fc453879f114a21f43cd88c510821e64461878100d61d842fb86c30a52149c50e5191843a020c42d8e2105be0764035807900b61d0c3a280c90a320a7c73581f70ec2465c723ccf10d6e33d207bd21501ee301628d92cc81ef146c07b88af83b2075c74891911ba103de342851b00f21d0c07b8e29252e0b3c72280f983fa4b2207bc6850d6a01ac03c805b0e861d1416880bd0f3623143df88af0776301c60581a701f203dc32f8c050c3e1c84463c65924c2224a457c68505a2146c94b8b090cbe11ec23f84730832391a342c6b5043a01ac03c805b0e861d1472d81d92256146c94b8e61259a38fc9148e21254607f46038c0b258602f43428c050f361c8446286590f7e224c0d388c701f203dc45752cf8db633aa584c0790e86387458492e2a58f3a243418ceca57f01ac03c805b25c94a563a18745245239bc6038c0b24d71ae46044ceb8e8633d467686bd19d5498e72d92671cdd494628c851b24a2498c3b88e9d24cf1d141dd87611815498e28d850d1d6549462868e4c9d6314742888eb0a47b160c02d85911b8e394407a8173029d3a763a187451ca63af489583bb24d63aa210ec26104393a460ec81db1d250876205821c8eb73a7405e44a385aa464a10ec4a3043a1d6c3e9d2db1d251d6e251821d1d1a03b403587430fa63a0474a912b1d122a5406582e10eb52a563a1808324ce26223e9c4a3043a1dc62868e8c843b128c03587050df21d0c10e84fd0fa63a048958a39070a4a5454a877106b62f4c35f8bce8fa71d0c3e991811d7a141c93647d389fa3a0210ec1d900f2016c10e85191d0249bc05e879d116e1ecc71a821d09461464740926f0c0e160c2ef83f7258d0876251806b0e8a087474087d31c6e38c471d876101da302c4c880cb077648f23e9c1d900f2016c251821d1d0249bc05e879f114a21f43cd88c510821e64461878100d61d0c3a2912b0fa63a441dd8c0724a2302a748c7432256076403c92551d2247141709262a4ab3ac472980ed25413a460ec806b0ec226442fb860901d2032c1708e4d1d2211ec2a44e918c1201ac03c92bf095a131c2a347d383b201e402d80bd0f36231442087e50f7e01ac3a28eb324aa466407683bb03fa49fc256894d03460a1c263808d03620a840538d96843b0764251806b00f2016c3a18745018e032428d926f017a1e64461878d0f021f4c2868eb11d661d8460583bb1c9a4ac48fb829f053600c470a801d004e07dc1509257043a023c0b48333022206c409d8db89c330eec3af8c0a89474b3c70c84a300f2016c28c86071d02160c9378e90a5cf23144204e199c324b3e27e850309fe3a048cc4e1983b2128c035807900b61d0c70c86070b063a0493780bd0f361e7446288b70f7e1f9442087b3258238d48958a3907ee4a6c95980e92543020c17080caa51702142604e198a32128a50ed2bf0959128e035807900b61d0c50e8c7909463a4c71481db22563a24740926f1d2a02f43cc879b118623143c088411c32105400a92bf08f64a2a63cc7430a0213fc93644a3943a01ac3a28e8124de128c71b8e3b0ec2302c4c883bb1c3a0b8495b44a38e8644ac03c81d900b602f43cd88c5108201ac3a284a309064a8463c83bb18164b3c75d4c798f3e229443e879b118a21040ec806b00f231e492a52a188f601e40ec805b082a0054945d2a108e5128e3cd88c50f7e1e64461878103b201ac03c805b09464a2c1dd92e5834e000c03352cfa50e4b3a945c74322561e7c452887d0f36231442081d900d601e492a928b0ec2) (q (ReplayFast.packedGroup 6 0x1f4c6da4a1980b637746df87d31c75065e27e80c9018e016c03081971c3a371c03e835b017a46f48be49f981ae13f406480c700d6046402d87430e8a37ec89592191be247dc91d829b00fa377c6b882a1017a00d426591fd012522be0ee8ddd1ba621063418dc68fa70d6c87e4771a392365a35fc2db1c39183604092b68bd3146c74042f580d6033c06b8d91239237d20d1c03302d6018a0ccc5111d0103e603587430e8a37b4722808101f1065e03587430e8a37c472480f9a3ea06ba07bc1dd03c2376c59c8df880d703dc06680d501ae01ac07c92791cca01fc00482f3241503e6205806b81ee035c06a806b01f206640cb92cb24c639aa0cbc19900d603dc06a80cf01ae03e40cb874303464b6c6c48e951d262cf494f41a381ee03343a2806b03320eec4a680d701f2035406781970a1a08720ccc0f701aa066472d80f91cde035c9658e6b0ec201ac067819724f2143406684930a8a312c2738e690902397a0ccc0f7019e066407b80cf01ae4ae407c8eaf00d603340d192550ec2264410ec3090195068e03580f701aa033c06b80f90a1a065e3a187451cca3a3475992b10776301c341860c81f303dc06b80d5019a01ac3a5874501f2144474081a324f2396c03f83bb01960bc471081971746104c92283b31432057c07d8e6902f236aa0cbc0f90a223a0407b80cd24f201fc06582f1115d03e607b80d7019e03540358e651d1a4ac41dd82611d1a1c1437c87451c6209dc1be8e7906a62e8a07bc21d01ee002407c80f70e8613f496e40f781f201ac3a1874505ea03dc8c087710bd20eec6038c0b0d7e065a2f4c0f901ee1d0c72140f7908203dc178921c81ef03e407b85e924e61f4a2f4c84121c217a43a2806b05ea0eec10e874b1c6e22bc5d1835b0826376c1d98a1902be03ec75b81791b7917a68bf82f507761d140358c0b01f217a46018505114208743a588af17460d6c20981eb03e20ea49238aaf14322d440af811101f636d2457c7050df2361242dc2a51625210617a80f909fa03dc03587050df21d0c3a28e8d259a0eec718912b1d461414962920d06b60e145d142f581f20bd48c08771032e141c87087a18e8649b23bac3a506f91dc607c80f70e863acc283860da2563a8a17ac0f905ea39148e28505255e394a17ac4fd252d068e7328e3f05da468a07cc21d01f2002407c80f70346487c6028e30834718340d182cd01f21d14179840106a203dc03c805b0e86464c3ef887f0f4202f40ed8eb10da1068e07c82f30c1a03dc90f874508020d4402d87431c9a020c42d8b37053e38c415081f7059e470207cc60d01ee0874035807900b61d0c50e80f9244649dc05e879b118a1efc3f2884105ea1dc40d18e8d1d2a44ac7448a950d064a1c2588013002a131c0d0828903620a841528d8901c2029a0d1d277143a01e43a283bb129a069c0d18775002203cc07a81b1050e0a8415282a322fe22bc94d926714723a72457cdbf1b2e386c02989f88eeb1d146058743180e49ac759477185ea03dc50e807900b6183410e80f9244649dc05e879f114a21f43ce88b70f6601ac7228e4d24a21dc4249866508ed1dc672a806b0b0648f42fd8e9c85eb03dc50e807900b6183410e80f9244649dc05e879b118a1f943df874305e21dc43ba82f51d191dd617880f700d601e43a283bb129a069c0d1801101e606c414382a1054a0a8c90e8db91b2238549668053018602823b8c2f124461d0c72682f58a22492a07cc0f7143a1834035807900b61d0c07c926f017a1e643cd879d1186231445b87810fee1efc42087db05ea1dc47468e291d2a44ac744877b250e194c20b90e51d0d1dc6035926f0e861d141dd8c0722fe1dc43ba8e3a8ee303dc50e807900d60eec0d3800301de1d14605805b23261dec03183511af205a40af929c85eb03dc50e807900b603e493780bd0f32230c3c0821d00d61d0c17a8e8d0ee238a4722912b23463a2406088af21ca3a1c01b925b00cd22be05e879b118a2104329919709262c0a2fbc4c70a890bd607b8a1d00f2016c07c926f017a1e7c452887d0f3a22dc3d9821d00d60bd471d8e1d1c6a38c42868e3723461d8445785f685eb03dc50e807900b603e493780bd0f32230c3fb860d00d61d0c60482f501062c24329920719d535e635d830299d7183403c805b017a1e644618781233249fc87280671d42120475d42f581f203dc10e806b05ea395492892b31d3a1d844c892aa98131d0c7268eb31612194c9008cea9613020c05e879911861fdc3a18745232e07dc92f49f981c20282342c29d05420c0207cc0f7143a087403c87430a361a149298b0913f203e471449f980f2016c05e879b118a1f943df851b0c1a01ac3a283bb129a069c0d1801103620a1c15082a5054647bc4fc4b0981ee287403c821d0d0a494c28d874301f238c2342c51b0d0a4a5c72246858d0a03dc50e851b0c1a0b4494b91c51c3a2c2423d807900b602f43cd88c51082146c03587430da21b2c06092c31607151400a8b02943b076496d8e9093f335e48ff8dfe8d0b183407b87430e8a38c47268e8d05b6020c176829b03b24a52306c21d0c1a002430683eb01ee087473286b52501183607b821d1cca01ac03c805b1cb607643428e6f05be02f43cd879d0f3e231445b88a50f7e1f9442087b310fa18344fc9223253238fa4fcc50d1cb6) (ReplayFast.packedGroup 6 0x38b42e38e3680d702d420582f5016a485c03580b501f2096c306808105de46c43a2840103ce032c28e83730346372c0ef8e6a8c1b02d4035874505de10041b99223034636843b88a1c80d703e403582f5816a002405a874305e6145c368406b80d603e405a82f50011130645287aa80d703e40d180af017202d4035805b0e861d146f08de70982020c59b82eb053e0a8420081f723a1130605a8743143a0bcc90841a3a2fe02d40d180f904b6485405a41a3816a1c1437c81a30c1a2ce42609243080e0e02306c0d5016a01ac5a441a3816a068c165860d16720bf2306c0b500d637841678b4885eb02d459c82f305f9068e05a81a3244a2ce417e80b4834703e405a83eb00d6379c6f88de10346141c27f92811be9068e0358df100fa02d402d8745017a46cc3ce8a1d1bc622dc17987db0cae100207cc40b016b1d0c05a927100d602d43bf8ded0e8a02040d780fd1b6605ac07c84c12462046403e81a31c52488c72282f50d063a54306868503be3a4c3b8c51d25991a1602d91d28c1b13f496641a380fa01ac05a877f1bda1d1404081af01fa36cc0b591b1036203e4260923115f61e0c462878f0346077c74992db239236242658090834703e405a8e5b00d61dfc6f68745010206bc07e8db302d6130457d878111861ebc3cc82cf00fa03bc02d80bd029e13f428285830c0e3a4a05ac743225602d20cbc6db0a5902d60358119016a065c9118a1d167222bc05a8197244628743a28081035e03f407c84c11672493c02d81a31ba636d4724803302d601ec8d680bd09fa370c8c08ea321c23aa20d1c0b5032e488c50e8745010206bc07e80f909822ce4927805b00fa068c3bd80bc834701ac08c9223098a016c3cc88c30f02183434181a31b4d18363cc88c30f02016c0d18dbe832f02d407c806b0e921d1c3a2926f0c1a020459c91b1035e03f40cb81dd01ee372c6ee8dd30a32180c87091c903ca375427b8d6f1bb21b6c2658d171475065e07c80b524de18343a28081035e03f42608b390ee202d493780f90c1a1a140cb877b8a0a141c8dd4197941a01f43a28081035e03f407784c11672016c05e879d116e1ecc3bd807d032d1dee02d8dcb1b561f4c71046858e8a02040d780fd01de2ce455787a08c1b01ac6fd8a1d1bce37c46f0807d0a0e18340ee80f714723702306c0d5010601ac08c805b0e861d1405e87990f3a1e7c46188b7114a1e043ed887d0c1a37041ad875b04861adc0fb86848c1b03540358a391bf21d8430680fb1b3a2bec0bc8df68c1b020c035805b0c1a495c0318ddf005e00dc101802d083237ba306c06b147237e402d816902be05841a88583048617e46fb80050b76019a262c8411bb9065e150918a816b146c966851b01f201ac3a289f901022ce48d881af036203f490782ed032e02d40ee81e101ee372c6cd8dc7006647248708dd91ade4b1468b82a5090647620cbc0f90a3627e40408b3909821d140d780fd241e0bb407792a300b618343038583098a38746e28da51c5a01ec0b5814f0f5e1ed446188a50f021e7c0cb80bc898b146c3a186cb0a361834303858301f227e40408b3909821d140d780fd241e0bb407792a300b6194c262877b00f607f43ef92c310fe1e243db81971ba60d6c0aa419789fe43840cb460d81f2146c4fc8081167213043a281af01fa483c17692a300b6183470e922f1b8a369471b807b02d622848e9460d81f2146c4fc8081167213043a281af01fa483c17680292546131454a8a190c192a5637c870324d128660fe807b00b6194c961877b0a0a1f7c6ed8dbd10fe0d6c0b591ec898b369c2628dc693f34a8c0358de71be2378406a89f90c0e16446e08df703ba4ab24fcc06b252e378c0fe807d1bce03543a180f71bf249d496447719c5a18366e98db5098b0d6c0b589168983472493c42f5a4a649dc71f419785ea38c46ea8db902d62bea07cc06b02321d0c2f481971d2a03e4341927081f3065c07c82e11c89065e2f487490e8e1d0c0cb877124460b8c30689f9143a147c04284c1098a488496847718e8644ac2f4926f032e01ac08c805b0e0a1be43a28a9501022ce48d881af0c1a0e140d8802901de03f417087710c0e160c3d08a190d0638b46e98db503fa0d6c019816b1d4e05443d787b5118622943d287dd023609242b586531d2e2c0e247847294332ce47248dc703ba2aba3d0c05b1bba395471d81dd06b6467c50c477185c21d1404081af01fa03bc59c806b0232016c07b8771155e47143d08e2d1ba636d40fe876106b605ac0a687b5114a1f745f786b704912abe3a28081035e03f40778b3900d6046402d807d0a0e1a0c70e8da71b8e05ac1ad814d0f6a22943cf80bd019e47246be477180d603dc3a28081035e03f40778b3900b6395475e8a1900f646043da88a50f3e1dc405e4a958e861d1450e808305c20a6c18680ca8ee3033c3b84a1d80d64a220cbc261032d27e603581191bea37ec8e79218832f01ac4fc8a1d01ee032406385e90e861d149378a95167206bc01380ef01fa0a7c89581970a1a0bd254ac50d1be9287606480c700d604643a187450a1e46e428a8df51d4606bc3418027053e39324fcc26100d6146407b85e924de035c06480c70e861d144fc8b39035e009c07780fd053e44ac0cbc4fd00d6046402d819700f602f43ce88b70f6628643418e2d1ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e548e491b11b1a06c403b80d1055200ec04740bd84f601ac6a9807d236206fc0d891c9167201ac6a58d391b9e34c469a82d100ba077401c81af011e1e3c462879b096a02f46ae850521c2358a0d7c06b05420a945068d46823302240ca8119063a097c08c922300d635646a384c50d06359a0ccc02908bd04660448b39032a0204035874b0de21c1437c8745070a47248d881af037e009c1c881190efe354c7148d891b66391413a826b245a39c41a48e0d17d60d5c19b411981021d140d78027072246c40df91c9032a046459c841104f2066219bc33715e50e463a18745167d066603587490e8e350c6ac8d391a6a351c6a7835b0d06078c0b68d67140e066425284f714010a1e0788390811301ac044828704ce34ea143c08900d6126c04482670a420eec255808924461d2c14384a9164201ac6a5874b0e8e1d1469f82c107ed17c61b4815e895301ac3b890ea850f01ac6a58d591ace12a487082868a430224911806b04ce351a255c0890a4212ac12f806b1ab24a0c6b345218112131617187430cc21b32255c089244601ac12f8d468937099c6a941a382ae043205ac8450515022605a808900d6131469d40b5811202d43a581a30825096e025849a834701ac2f940b580f202240ec92a3016a068c870825b1c5a39847558ea300be140c06c86db017a1e6446187f70606398212dc0b50112068c87092a303b201e43a5841304b6141c255827b00d6350c57c8d5d00be143e05e86db23110a1e03587430e8a351c6ae83bb0d06306212dd0e100d6359c7378e3b1d66038c13784ff01b2386c28782871b2e0a8415191dd1caa07ac12d8602895301ac6a390eb24ce358a0d1c08900d61d2c20981a304f635620d1c0890e96104c05a806b09522614290805f0be209ec03590eb1ac61d841d081a303122994041806b0e961d2437887050e861d14381815f004e03ec14e8d350af60adc64a834d022a2e0a2f8c50709564a8c0ec807904f601ac8758d631b9e1d8405e879f114a20ac43e83f50bf60d442c181a303120592290c06b04f6359a287ce1b01a20aa414344ab80d609ec6a544a981121d2c20980b50e0a1be4254838504f6068a254c0b5011212a4262860c895301ac2628d4687ef0a8c5894287a39a38ea12dc05f01061d0c3a280c923720a6c1509184848b017c12240b58e8e1d2c0448743016a020c176874505360a7c1018819059106460c3867700e902d604492a303b201e4035874b0e8e096c6ac8e2d1c92017c0fe83bb050e02d428e860321c2195a05ac06b1ab201141dd8e2d00be398495181d900f23aa405a88c50f361ec41fb8ea3095205a40c381911ba649348da44a981c62c321fbc0d90a0202f205ac06b1ab2038c03c87bf0fca02d415091dd230606c42878db4850f3924730806b1ab21d2c3a487470e8a0b146c682a501a22c4c1438b170fca23143cd80bd0be23aa48708ea309ee2c4429084cf161e124474b425b81120fdc87080eb0d7e1de4254825b008a48cc0c88b0c84b74384035825b1ac512a61dd80892546076403c874b0e8e1d0c3a282c50ef612ac15280d1162623f458a85c7095238dc05e81fd24811dee035874521d6216c6984779877603ac870806b0e961d1c3a287031a9639ac2e39233129a064413782c11c0e2c4c1538d81008a02948c180750936459c6d58e5f1cd215ac5fd46bf81d6438495181d900d6351c71f8e1d1ca6017c28285c7246606444d7806b1a8e06448708e5301d601e46be80d1017a1e643cd879f11862314452878d0f7e21f435f81f50c1217d472885830b0a371c0b0802921b51afe06880790362068413780031972023a342c79f0179195e32b82c104de104a1fbc089098a0fda25ac4ff0969195e022807f01c61d243a391dd014a079427885e9893a01d2287c0f3033d131613d923289571d2c3a382c50e8a36046ca85c7162632e4137923287ef4a8c0ec807900d6350c6ae8d471a96017c06c84ff077607f405e879b118a1efc3f2828705420a941518d311a7e01fc027918301ba34d405080f30362067a0d1c06b1a8634e46b390eb1ac60d6c34240f981da465207bc0ed0a1e032a044c0890e8a1d0c04182e106160a6a044c08901ee4a240ec81d71d2228e46e840f781f237b491c80f681f348e4748408981f22bfc03587050df2068c1c285e925121afc0448d531d1238a474a8dd10d06195c07a805f0e862f3c94985190c0e160c8cf815481131c1437c838501f21d0c3a283bb011238b46e98eab00be07f407a835b17562e943b086bd1d52092428c86070fbe160c43f87b702a9022638286f9070a03e41dd877b01ca02243ce835b25063772044c3bb0e861d14499893517462e9425485c7098a1a0c25580f51c763af428c81fd0c0e160c1fb81550f6a1ecc45288b70ef21fa43e08017050e067c0178089054206c40508d968f3b4a0c71d477b80d61d0c3a28d431a724b546b346bf8bd24a2438286f903460e1407c806b1a8e391470e8dc71caa017c07a835b0d7e1464303858302aa1ed445287dd04d6380c0fc82428d7f394c94886858ec22f4a32bc35704ea39c20d1c1a30bd24a2413c860d80d61d0c3a28d531ab2359c1dd8683180e28e487542f596a620a212dc5c700d61d1470c8d52834701ac13c8d4681f303e416b82d51c5103e635f8e44816b0a1c00881fd034e) (ReplayFast.packedGroup 6 0xf6c3ac4dc3826e0d326e0c12b0af506ee08b81ba9b7f1fd415747c997c21f226dec2910d3d36e614883ce9b6b0c5c1e24db385da36ae10182989b4b01f403b8da49b4301f403d8da09b4f0c2c2094da58a4e13426d0c61b0d1936762a885d09b3701f4283883e9b2f01fc9544d9580a2028a6c8c0d7019e03547b54d8d8a32162c3e181e90bfd36268eb878c9b0318b434e4d7d808a028a6bcc103035935c61aa814c930b035416a81fd130935be07e81bf03592e8e20c859117452f3e3538bce877b0a8c0fd83bc9acf1e040334d6380f2017c16d81d92339358601a80668ee318d43b8466b805203fc08084790ccf199c335870c9abb18dc3864d598bb61d62212c42508461c326a9c13d1a9f0f9c1a340b580f60b5c1dd80b49a970a5c12244e989d20744051440f881e1d626a3c50d08e5220e2ae857890eb220c43a85ca9a870c841a34d3f8a3211e269dc76d137d34e6018847f099e019469ad1d5012134c63c588490a61345e35486a299d70c2c8ed4cb986a60bd260cc0cf0062018a605c13d028a03fc1a34c098da61b4431686a2980f15748b34c0582c2300e014847097f7107422e481986ae20625f5c51d16190dde1bb836f0e192bce28c8af297a70bcc8824bcf8c4e1a8a5d5d259250a14aa5d2c49308ed2e8e28c847096a742ec28490b896a30c5c1df4b49899e024259fc5d90af52cf62a78a0c967314342384b378a1a150a306c0dd0c19074e07081d309d2028a596c02b08b52c862419258962f1c3c3ac4b15a3ae1e92589c83f246d2c46013823e961f15ac08d4b0d85e61b4a584c6a30c4e18d411f4aff883211e24c2c2a50062261257dc58d22252be6249847295e7164423c4aaf8b06194c23c4a958bb21d62530c205047d28ee0338297094528763c280669433146c87148c381aa120c4614a0d8ee62002161c0c908010afe1618755057d281e0809166877b0b341de828885771064247845c839f013c06e82bb039e0282500c2f30195219e433882893f31e1492c49af883211724c2c2892426018a49ec6ab05891dfe03d82a30efd24ce3c4877d05f5245e482806291fb484c03348a780f61dfe0fd88a6883f073c0e88758883b107c20e870c857b0af43bf48c983b620fa462c063120a2062461c6db0a0614b245ec2cd05f522de4068800916b0b3c452c0d100760aa445248b381d6150a458c38302c122be06891bf0fee0b3c456c2a905f522ae3f391a1094518362a4860d0a890e0e39b837c86f70dec37f8382817b017c05e48a7859a2982452c07723d1228602f91968eb7017c3ad454b8ab2152a44dc07b22dd225e06b8b2c8bf714242fd489580ee4762448c5db225d222e3a29134911301dc73a406780b6019a031c05b00c501a602d806880cb016c032419f80f2067a121c05f0485024e03b8092851301ec14441a180f206820d3c079034d023e03b808e895f01f4257424980be0922123c05f048d055602e8154829f01740a7415180ba05420a9c05d02a5053602e814c895b01f425644b180fa12c2048c07701210a2e03d828a896701f425945f1831217c2441c8bd1161203e45e880e910322f4444486b916e21aa40ac8b710291f5645b87d48f5322dc3d4483f918649ea3b7c8c30edd20be461883e904720bc411480b905e202a3fac82f0fe91f4641787d08f7720bc3dd4877910621da433c88310cd21864418860909b220c426483d910620f23e7c8830f9d21fe455889a90fb22ac44a484b9156212a41dc8ab107521be455888a8ee723243b9486d9192225a42dc8c9112120b6416888090af20b44374849905a215a41cc82d1071211643f88a69083229443e4833914a21b240bc8a5102d005e46280169057231441946ed916a1bb2414c8b30dd91dce45686ec802f1dcc00b476f8ede005a251c05f0945206607a805d23951fc639791648ab7020c2ad47e9810644f23f2c05322590ad604182b48fbf039c86c47db81d643d225ec085097902a603f80a8814b01fc052434b8e2a0d2a1a6c715069912fe04284be89870214261469f8e861a7a14fc083053d0a5604182948533020c14c429b81060a6a3e9c08321a10a76041829c87a31d141e8457b8e2615ea351c7430d45028e03f80a2814301fc05040a780fe029a328c7110ca1160638985808afb1c4c2be45798e2615e22bfc7130afd1a863a186a08d4b1d0c352469d8e861a721a4c71506910d3e38a834e868f1c541a347418e1e1d021e9c74507a50f3e3a283ce8f87020486341a9810206a20d6c0810359046625081188723020c1c847c18e2a443a3dfc42122191ef60358d628f6b01ac6b047b380d635723d7c06b1ab11eae0358d4e8f4301ac6a5479f80d6350a3cec06b1a611e6e0358d3a8f3301ac6a9478f89d61d623bfc2bb0eb11dee0c4815e8ef306048d547718c6600b2378c6a90eb11afe403865791561fc2306c4eb21d917ce3ac86ad075208fa290c6b107c20b02262c6ad0eb112d60c3815e89570f94254c6b10581126e8f287e487ef1ac4278433780f2069c145893d0f850c76075854485eb0b6c02f81d905ea497213ac757082509ae0b881d704c70d5c48b425f905a21220d7c8c30f7904662058088817b464c14191228113022408c9232811304640448b3900d602f46ac8e891cc2374c131826f254601747168e1106b607e412187df10fe)) (q (ReplayFast.packedGroup 6 0x1a92134c361076a170c13488cf11da23ec1d488f90766233418d83870b12240448f85b71d51162648e8907075223e41d988cd010223942c4811103363e140a589030ed6236c485492389f213dc29c845c923f1544483491d83d63fea476c30b07c20e1c03f8083058a0afc3a986b10d561abc10a8769128626944d9896b0e3e0c6c30d83a912520a04403880110de1dcc31f854d085610dc2bc897491d318f4468c86f100d233e1da8eb30b85219618a8111067517ce18a833a8b13008400c83b3075204ea134c3b50b860d842f989350e3e0e1c04280210032020c1d983a911a6247c18a88cf027623a4088833b1002202443288610ed6253c4688949129a236c4a585ab0296154c2c48f871f1a171c13448db8ba6377a468c5b70ade15444a648cf83d63ac22f9c3b50b8624e41b088cf03d63af41d48411081207ac468807f010617cc46d826511da0aa4799835b1ead23b67ef835b2085236e03f808320ee0aa47b145f38752104420481eb11a2020c2f9826511d917ce3b5808501060a8400c8023047e2f3c388825907c607ac204891d0be6236a48ec5dd11b7248c4b148d18542021403f80190106008c14188db07763da44688f3e91b70a0c15080850032020c0118f45133623467a7823e919f0ea41d982a1076a170c49c8361017e021403f80210032020c011808102761044204840d03ea3ecc467828311a2236c1348f451196266c38985d304b208fc2f98f41179e02344b348db8042006409d807f03360eec46d8f21054a3ec2468c2830542021403f80190106008c48e88d1127e04445e78269047e24ec1dd82191e7d233e20484110042006409d80830102233c48e88d102223e4c0cd8936919f008400c813b00fe020c0408f8b03363d7c46d8f1b0552233a46dc8db02222492467c8cf1f5a3e741ad82591f493e2e7a18fcf202e406c1ad82a9201e0964805426980fe020478a82a5054e3e541348f909e833cbc7a0835b1e913d7e03f80831ebe06cc7d44f69854e0a8c7b44f4f979e407a7a2c07f01020a9c1518f449e7f3d3c1529038932f186c31e4939818a0214200808892470214041893913063cfc4cb48eda0623f4c1ad902a91cf186c1418688919f3f8c2048f8a9197232c47388cf022e2362473c1130222248a465c8cb11ce04544764fe39f0e0eec7c24f998e56454276ec54f0b3e15ba2e1c9590b863b7487188f490b31cac0a5859f0226162442c856e9e7f0a0c25290811fc60d6c8244edd83d6267a75dc4a50d193abe2a885b11d530454623c56f101f0cec40588628b870ea4496880f0b862454208808500fe020c040899b043226a45e789b705063d0c1549016933701fc04180811e7e402c152900c901f0ea44968947070e08548688c468b8701fc0418411057d0d860628eaf1d76266c86c84010042057c0b381891d5623d44a3831b1d52438c1e0881d101e1de404089470042057c0b481670b06051c7cc84b5204a3b742e183610e4a27222e1c07f01023d2406780390106406c063802505aa07f403187810f0e46fc40b8833048a0e5c32981170b8611ec23950e383362632754c7791d514366757802102ce057c4cd90d89a7721fc40f499f9a76267a86cc3b7128e43461f689c8876f0edc75550c790de18ea85dc99107da24da4cdc02102be07c44cd4ea980fe0204754501f8ed6265a7fdc76b1215266e3b5876913353ece3b188f69bbb1c546ee4f6f8a9213da7b5c03100ca47544444ebd8ed624e245bc71f06360e2c19d835d916e0d7275dc02103c6057a757c02102ce3abc7558eb792b23ace3b489549d631dac4a74eaf80421dea755c72f0e813aa680f8f6f03663eda753cfbf204206cc7bb4ea380a20292750c20f04221c3274ec07b059a1f5a74bcdfb07d2028a3b7c05f03f21dba581c41916053a5603e8505107d3a4e16d81e122f117e630585f89d230f340d64e8da13a11fc8524e899f7a11fc7dc4e878a3611da740c50d0a8939e610182949ceb012403a4e718ed21d8c6344e6f8ec6293a735c61b0c7d39a626584c91e4539967d98fb50d063ea2730cf2902e63c4a72fc6a50d5212f272dc0eb01ba3c9a1dec6830779396601884cb012139562e384ac9c9b0a947264e53890611fc7fd4e5180a60502726c08f10e63962724c66d04a90b6634184ae8017141c34182d901a6132c048878d0fc620bc25784b1001600546cd819d0515391e8ea808e961f01045874e4581060bac0654e43a25643bc71fc6a90d3d38ee240856b00ca486c08d4e3780ba4b8271ac2a503fa3962718c057005938b631787350e190c3e18783e10d620264162449b859a0bec24d8e589c530b340fd82a30511388608181669c3b146423b44618a26118270dc32107ce0d2270cc3cd0fd10e7e398839f0e8138561fc8329079d384682b83551fb1383630c863c90b7216c4424e0782620eac1a44e038ba615e20a2c0fd035904fe0a2801b027d37fe1db874088c31084239445788ae007c2304dfb81c202926fcc80b067137de38486509beb0c8c8904df18eee221c31d86e70ad937be1d5834e9bdb1cdc1bf4de78aba15f26f1c44b0b0137861ef8233069d377e2ae857a9bbb0f7c3ac434b86420d2a6edc3df0691376622786509bab0a441ea4dd38d721a2a6e8c85d1039373e313869c9b971cdc0ad85969b8f18ac314802c9b8b) (q (ReplayFast.packedGroup 6 0x1a9c03b807d09a613446d2868b0d2607c435584c7027e07cc05386d9129210dc475811111ad1a4e03e80771222134c21584d11b4a1a2c355875300f201ec2c08e0323063ea47a586931e85213603b807b123226ac3f6c219055d1b6603e807700f63c6c3498f248d1724443a9807d00ee01ec4ca86ab0d4e24244c98219055e1fb43f9914d109a134c215843712e615e403c807d0a9a17444c044d192221a2c03e807b09a236846e989190d5e26aa268c91100fa01dc44e884d09a21da43b28525138e19f44af468b80fa01dc03d86d90d16227c44e87f5109a407c15646d980ee01ec4b086d90559258603e80770fe6213436b84d09223244435689690eca25c2488c91113461d944d5491180ee01ec4b0902b12d21aa44d889111b7f368410c8dbf113d40ae3588968a04b0ca41be4987822a3b724b0c961130d23e63a988f8930f1d9448c86b112e1258603c807d00ee01ec10c82af0fde1fb4440914d10da18f46d086e70ba22584354898691f323e42bc492f8856380a493c92f124d407e36e84d0a03701f403d86d90d1524be3b2892ea0330f641e750178ad6047272fce5f0d3d403e3858380a01b145c17686990d9d258e0fe8962a017014c0a14ffb8ba615ea766c7270e3a1c8c692417b82f63b3262fcc5b18be1adc6324c5b8d761ae462d4fad80623eb27fcd1a902a535f60fc82db0485036e06d8d7c9feb011c07d818302793fce386841d1fcb18c40164fe388322ce27f0ca1313fe0e2c5454fdd882e13242564fd188020f5c8904fb38cbe26322adc2090ab53ec616d83530eb53eb60678e4700c53ea60df87c29f4b040c6ba4df787ca37da4bac6a90c6612e434e46cd803e106c4ba832114391b2e36580c90d993e5614882c09f1f01440504ed19da205c47c74f938b3e16942d58c9c8fab012c2f4421f8f221f5410f4f8d8bb215fa2b6c5510ad90f1e3ec8242856b0f1c15a4f8b89de116a7c3c73707093e160e081a89ed300e40d9811a9ec71c1c2bf4f5f8d5a19fa049c2a9012520b62fa882d0f713d5e0fc82429e9f1aec32c4f4983fa22827a3c8d10c811ebe16a9204823304643d74ecb9e0e13347654f458ce211727a0c80306813cfe2ec8dde9e7b1ac488e4df983f237e279dc2190c813cde30c863a9e5f1db42964ebd8d5e1d6275bca0d06713ace4808e0c9d63461c17f4ea9905610e2726c2492352055270dc3e303e937de35782391bee0d1a70ac737084937e616788a084c705c41314d4b8e0e1c2c1094c4786522dae1ed83d0958707e416e8244943b050409d89c58bb615e24ddc52b1367287442a49a1808a036c03a499ba18a15f24c8c20708e5263628d847292ff0bbc96c47eb89be1f1620d84bc833f0b4c068917880070eec15287c5033e000c008897e8f8b1f148e187eb0f26226c002808e93130f7486949838b8e069a4bfc2cd1c9925ee02e81df0fad25e606e81c1014125d62b184290e19259e0c0816092c70b54124495b83ba05524aac45500a619424a9c53f0c2925464368800929f0f5c70a494d9016252e460873e929325244a589d5022a2b0a4a5c111022e29124a4c9f51536044c5b5494790e206e2487c08d121d250e3a283d70eb124fe2ae87370e190cf6219857310be218c437880b0c7e1ba419e493b886624e630d863a926b1cdc2cb46e38dc61b94623439d873a386a494c4310c7500fe3a1803f05e61b32492c4331be1246e426888c921f06f43e585708333006c0cc490d80a202a2485d04520a61a0c82d49078c3618f4480cdf9111d23ee03f80830d5e08e416348f780fe020c18588ef84560afa469cd4b00cd0d864778eb711de0d844a7876d12a90d861348eab1296240449a8361018e03143a0872d1276254436a840112b6254c35e88f7029607c446948f79fea3fbc1a98fdc91df09a447d890b124a240447787411276243c3408361018e0314396890d0daa100448d86bd07da3fd484b835720c123be134890103d60d840628083120e24fc4778283080223dc1f68928920f09a44808eab06c2031c06280811272066c3a0893b0802181c4838943050625ec2f789ba9287020c0409019201e0d4c80d493984d242ec49c8283131224fe3a0893b818e031404280830df61cb42c4493992020d840628083080224a249bc1131db924a68238fe106ae41ea492c90b03d623ec476826906c2245447a8925131a24544df81eb11ea031404180230102066c49489b7050640647e78357201e09543308261203a1b6480b4929810a01fc0418bcf0d52440c35185390c5a19fa492c361018a01fc040896f011a26340cd8f2f1e8e0d542008f48921723b4485899e923b0f7c1a3490b84d23aac48589790ece25fa485c91d1215248e4918f3b09923cda491c4cb099a3fe2485c90b11f6160c134890106c2031c06284010c0a078c0418081120e247c1f683bb11c6052c7f2490b8b0623ec1348361018e031401180810bfe242c396825508022474483891f07da42ec0cd88f6923f42547f9835720bd247648e89830bce264248ec5e10bde2682485c2690e81241e8118fd106ae404a481cf791e7a0d5c7ad4901818a008c33a825491f723b44a38269018e009475587410e5a11e247cc6fd0e8123b63b18769138923960428083179e01fc01280190d52248a467c8610ad92336141907c8b87177427b45898da6) (ReplayFast.packedGroup 6 0x4502588c053162149566ff86fd1b81494e2ed88829977178c2f38cba94a3178c2f38a50a4a3186c344524f84320abc35f8340a49b0ed43f8453b8432241a299c5330a753abe18a83891d5d46d61c482192369491e2128478a48b442c32052438cf244f2920c5970a32180a91fca6d0eca29c2672cce50eca338291cc323075a48e291ec04d028128fe51f8c2d0b4a289a91bd2371876167c515523b8b7630d291cc88b068d48de2cd85b514a528fe2d085bb147d48ce2cc85ad0b6230fc1db8a308eeb04543ba52318d6e340a917c515097d3e1e0ad8f86a45b0074015845897132e2484050e78b5e16cc2db8a2a971316c42da8c5096d3327c2de8a4e96bb1de487349b193622d745c485ad16e126c65b489b10b722d5a5b4cb590b662da2840ca6f146616b45264f6f80fe021405f80c71edd37869178de1210248b2197c32f079d48be9199231245d48ce6438c9d0b4e30ba918c59d0b6630ea917cc510b363312916cc8f0b4230d2915c7190e3e1c6c5f25229864604dc1d68348a44b187c35b868896eb2dd45c185e116f52dd62f385e316e948861e883d301060cba90ec08101060f4a514c5bd0b4616e4514521ba43616ac2df8c3aa43728ac2d38a52865f0cbc198802ca433020403f81d4a42b18ac109517fa2fe13e2909c2e105314846535838917a93f861c78fe0a39b09fc8e652058bb6481231fc7350c7d483e28d84709fe71d14016832f1fe523a64a783f911d148361da8fec9203106c26146e58dca2402903c04d014148160958580a063044481851ef8e8a47ba900c44f0af1344e30f8d12a3ff1ba419f51fd8e6a18c438651f78bde178c66251f5a2420f448f8c2eb0531282e1c5838f141547be194893ea3db10ac2bc51e98e661c32467c8cf12714796219893b119f233c44651dd8ed633fa4c4c74513114766635876718a1474602b845c9be310dc6f8519384a6464a8e6c19507a5472e06e80a0a393044c4ff4903811a240a19ec5b50679203e4078572a38b045c3758e6aa313462444651c18652253c1fc87310746156c1be51bd8e620e8c1be51bb862a1ca43b951b98c3e1af432c51b5862a0ce28d9c8d10681274639a8380923704544e848e98ab640923ddc61b11d11dd6407898682ff218c3dd817e8c7f094c3ba44d389a6246c31f51ad862a0e2c19c51a3968a1d9c598519f811a134a5a4c76b169146763b18b90a3331d8c6584adb8ed62b6a8cbcd1d0ece33f28cac3d706520fe41e851938e6a40928c8c04f01454636468833e8dd72234447880b10c21bac19f518b845e0b02375c6eb0ae1462643085729a7334e43b3876b196d461621b863aa3032e7c3b38b8890e321c46ce4dc58e8a3712891c3e1224545fe969850b09f545f61c58bdaa2df0e841bd516581fa04ea8aad13503d644ea8a8d1510eca1d8c6595151996a1da465b5149a2921d943b38c9aa29332d43b68c9ea27b44d489dd13b0eca1d8c685513ba26a34343b48d0ea26b1d9c3b6876b1a593da67b4912f8ece1db46944b87a25e2e1c3b28b8aa25f1d9c3b68b9ca25b00a400f81408a7714ec065512386160b22887c563005944368aa8b50a217218444651058b5e16cc62750fd86fe43d608181a8a1d7085432850e39176200c3bb833b21b31bac2b750d381d61522868c30b045e0b22653cca7195942ee7e186db1f793a267448ece994f1aec6534c5d8d721af462e48598bde216284bc6b90d7a340284ac6b90d7a32a2642c5e30bce32124eec117022a27726e7c5b11b9d42062d185b9185941ee2b2870c962703645894e8d9d1a3be2438c871037541de3778758a0c31adc655505f8eca32c2824cb730eca2dba823c4332275316e62d8c60a0870e1c3a050398b5a166461e5031871617ca815c453047708ec328501f9f6e3f0c3b08fc0a0332bb408b8cb2a02f405c3b287631a4d405e9158d2a9fbb1d8c3b48b9c9f532e7c3b28b9a9f2b3a4c3b28769173d33ee67f876519f53da668487651a092ade2d685af156d315e2d685af18ad3d3e8a383409d2f1684645420984120ba414f4e93973a1d8c5cd4e81803606b2703c0fd028537862d685af0b3231026e7c5ad0b3228a26d2c5a3147d35c618682c89a7332743b18c9e95b71d8c56d4b498ec62e2a4ddc76313fd26e638c871f169926c62d685af16b926ae06b89ba80070b4400140b583b202d24d1c041202d26663908f4e833f01dc0cf499581b24a924c9c05f1d2517e628085f88cd7146c33549838d563e524c0c0f31ed1024e01d809292e7076c4c1493f8e2624fa4b8c0d3169125a60768e8092c30b9495b48598a9e21624afc1dd1ae125060698d388323038c0c8489b85ae226a2fdc1e10bf522560188894924f13fc7ee48e58baa239248cc3df1c0d24461788e489213038474b48fb87523782274c0dd09d12226067888891e301ac88548eb80f21d0c03e91f091bf0c8c80c48d78d4e373a15ac2eb05690e761f288fa825304a41ce41d3809a074a3e9c2e90fa5213e027823e8d1701e403d8db489a3249c268868a909b147436cc2ed01951a4e28a928a8d171a2c4de807900ee1a4c4cc915b03d607c44a088f111be06e618a8389037204448a446938ece270a345c76313851346493868b09a21d944dc468b8d4e1aac493868b109e1fd43b2884c8d17249c26889111b4a1a2c0f589271222)))) (q (q (ReplayFast.packedGroup 6 0x5dc3f452e586ae128a970c1df0b0a4a2214dc08305d2032a108c29b052a084434e52df831207d271dc0331c7510162028758a5b7038428584db01464b6600f84bca5ab189c34f509386b6424a968c0d500cd4b3e150808ea59b1e1c03252cb86ae2312964c6810d9d4b1e1aa83531fb54b1618b87729acf0c84894476f806a1dbc6b352c381460b226dcc3db1b714b063578f630ca136f63558dbca1a30f84868499585a626526e0c5db1b8140ae358902a9bb31ab46ec498387b6260a049c0d10125259e249896882ef0f640bb46cd81f6259a27ac4270d9902f614280bc89e713d43a984f2a57f0d4c6be52bd88fe00dc03252b98fba1e1c959c063000a0912958c04700e94abe1f2822b068d4ab608b83eea5570f943ac52a982ce4a8e1938348a53f03ac905529da2be451e8a383ee8f971544089856f0f96457a6b8c2e7256d05ae0b68fbf1df205ac7f5430785920b1c183829e812f025c6b85291a11240fc7bb88b520ad485e03f808509f148362308d4709e147de0ae927b0b2d435e0ae8380a0f72cc4936495d82ae0e0246ec6fd0dfe0432001c0d10005235646e85b90b7a235246ec8dd0b7e25721bfc7090df60dfa83cc24d042541d6906876324993b36285854299c701540a04c85a3ee3214671471b9d9a1c6a11ec23d21ad31c62de8c70a07b0a0c155495192a21a2281dd2170f4140d6222855f0afd40ce399907aa05f020404191209ea33d4481d82a520653d8683a902f05523d827b6d07d21120a947bb4f65810a4a427aacf5520f23db4153903c9eab3d5415182a91ec93d567aa82a520694a6e3d0921701114a66170829aa52f0b8414a529585060efa4b8c03d12e13b46101829c82ef0c8c1a4416d9da205dc0b68ed8a527040c0af5291883600b2947c4c30c52106c328528981e2053a943c2eb053d4a0e96b8088a50305841c050d787ce435a93fc2f30da949ee28c8472a4df49bc5a2412982520c84458c8b106f549de84990ab0ec242b286bd0d7210249da93cc73516621c3293bc1230691486e20c9080945328a490d5275870249ce083870ca4e3422481f82a320f949be6958283184149b639b907aa477048c0165081864a0c9c0164b318656420258ecb1d166216b45945081865a00b265eccbd144e16f46174cbd8b6e16bc5154c858bce32f2529cc8514a532762f08c9097132e24840923b193949ae09b834ea2c31cdc2b2832d0e19373e2ed90c5005a04942bd4c938e6e458252fc15b06f5294e64385ef192529465288a5f0bde294a51fcdcf147d299653285e114b949a664d8cc30b36313a933c5d7162d498e07f81010e19497e35587430eb14976196837c816b07f405a471b8e36334292dc5d70eb149561fd80caa49b495492685b50b36297292acc91149e16a461b524d9886167c51a523f876a3aaa908ccd90b4e31a252bc5ab1495292652b8a48a41b484490685b50b3e310291cccb3150e167c66b49e1a47216cc2db89e0a4732c642df89e299bf008466f4c8b89b21d6252bcc8b14ae166c5174c6b951616d46354c8b8b6a167c61e4a49991629242d48c30a4631d9451a52298eca310a908cc8f149a16a461a520d9466166c52d4f479e8e0ce28e0c763142546d65a6838d13fd450638c871d19b144ee38c871f17dd44d62eb84470a72459c2c0855f0bae18540e4910909e53f961548fac9ed3106423a4eb78c361a1a759c73b202d3abe45d873e9c43052c7f54cfb862a14ea672c863068d337e00c8141243133763b28b5e97ab1adc32c4b85968208645cd4b4798d61d946334b2f965e33da1d3c3a71d552cce0f5833c965f1d946794b2b8a7a14d40654a0b8bb615ea4faca0b168e0e344fa4a6b8432463473546e58dca18f2506c7330e1a18be3178fe4930f11042bf488d84fe3aea433d0c50af5218e1118231005920a639b83a522c10cf619e913b067a44d23c6c82f0f1919ce2db859d14a50f761ee8cfa867b0cf49218cfb067a490c1eec7670eda346a19ec33d249a0cf466e888d10ce47041ee8e210c0219cc6608b8517aa29ac9088cdf1a12052c2f7920c8ce70cf444691c119ba219c30d8b87247e3394414821910c6154c3398bd9119f1d945eb4673862a0e243398eb690c73abc663482996661d9459746738e4a1cac663433d9ed220a41db914110ce470430d833d22922e1c91f8551022a19cc3b28b2f17ae08643928315141a0cfa339cb3317b2233c10c8389062a314c75986731a050cf619e8b2a9053219c8e08f692292186c67285512282078c5c3923f130e218c430880b10521d9459791b517ad20a66638bd90e560c544144987970e452491f9239130e3abe3b28cc290cf3abc9268eaf19ba22348e08866a25f15348f648678eda1d9c5c3912f19b22fbc5448cf50c361cac2f08553062a219a757d1c1245245041db876d0ece2e1c65a8bef15123abc67a5229a38245049144775862a0e243ba52298eda1d9c5c3912f19b232d45a18bef04320c5430d872b0a9e48c266ec3dd24512f3634288410be90cf65be8bcd14be0cf410c831507123acc3398cdc867b2df45e68a5f188a324c10c8389022a0cf2467c4330b6a233a91ccc9f198e2e2c4c38a70a4631dcc4428996a12f425c9188d0c911b176c92a483d907a22328a0c3dd06460eb491c81bf069138867108163004e0cc48fa486790ce) (ReplayFast.packedGroup 6 0x160c23486c31e2601740ee8e4d1e320ba43348f1b1d3a211436086831c863c92726c1dd00ba0d6c726917905f2468400882489c9b00340078e4c8d8711b43614b138db62c4a72fcf2d0192141c792846d225618b472f53979e260dcc7905273820a49ca9cac1fb05aa091214bc29700cd4aee95d8604a727057c7895391859a0a8c499538fa3ae43241a8837306ca3c4c78f817102a54e2e2c88f2a85ff1b6c17f53899e4e0364953426f84de3c7a5d2c15b27163c9c27e8ba502b64e2c793865f1e5a141c792815b27123cac27e938d8c2218129c4c50927114e2e27f85031e4a4e2679693878cbe4c229c2c493167138c620e8e30a70735ac6b4925700c63c5c0178201006e00b420e8f22a58f099c75f52a784f23c728fac2671e313d2606b8066884f0a8c17f43c98a2a109a180c07b1e910ad6167805f11421f5c6fc830103ee07f44228f1705423c6c36082b51c321fa434083c923e9234e000800f11a5439e7898e61254d3f563058f289147102479046c385be140c23884730b0616443298f2b1e521d840f086c30bf2210445149e98b06164479585490a121d840f089e89e6b140c06b86db1a62496265ec48f1f652e265c48cbd21ce16fc2dc8a429e630d1c8ae8053027937b62c5858f22c52bd657a82a705463cd257acf31054a3f52547c9dd149d2a362ca870c93bf2cc46f649cb9396277c54781151519277e088811315e9272e4f189cb022e277a7e3d2c71f8e133479352c7899e132479249b381ae26cc963538183924d727b5c0cf1ed54d76026814290a71324963868310a64b9c25752fd80aa050a963c4c925f9472606b84830a624a140324ac580a24d7254ec387258e247a4ebc9d7158a045454e49dd93ba472455140e781ce4ac29bfcddd07c604fa9bec4dd26314dee2ae91e8a6f304dc1f385db24314dde2a7859d0add434635690d0a1ab1544089856ea1a317642279216a07b112c4414de38ba6378a7cfc6af21a126b63b189ac84d3031420082689de301fc041893c9dcb0a9c1528f9e9d8b0f5c81748f78d624352395c3d911ee0d821aec72b02960d72761c55323751afe35f903c88931ab47b78449242d3b064df8765139137d67618df51d820a8c7624df5854a0a9c772426984d237d2771c7651359162606380c5010a020c2c44df59bea4c0c1b04df5810602046fa4269810602041d082691beb0f5c1e943d9810602041ec8df49d873b0c77182a91de14dd62308d4709ed3d8e2ec844f1ec637629b9c083010a2f3a11dc6af08aa08ea4c1c29107b6260c06fc2c701be028a5ebc76b0ed22f5a8ead1d511114dc60718e74a6df094c33f536d88ca032a9b5c76317394da63b18a88a6cf24140a8535981ae03547315187a30e0c0a0ffc1f903fe0ce2564c6e9067127363b18aca93772b249b189cd137604549ac876315924d8c4e689bb022a4c8c9acc70f26b21c3c0f58a6e9f53136c070850b0a8926ee38787151f5216dc4dd4e6f93f61d944ff4ac98e262b243878d38959307ac4e641e983d24da24e6c70f0e2627349b39150939b4d8c4dd9363139a1c4c08b8e6f1591273638987150e1e274c4ed89cd0ec627728d2d1a50c754da63a79357a6ae032a4ddc7150e1e26ec4fe53678e1e1c542db811502262a829b2c49713414d8e0f8870f22793a6624084831d314d860fc935f859e091267ec4e71b29328e2f5809098af035c95e4b1d899626aa4d8c7150e1e1c4c4d88711163a08646518c5719f94d763888713135d4d6e68c87651a394d663b38a8aa6af17f44a94ac98e1e1c4c38a8b71149a04445645355959204545504a658b5e16dc5364a5194a22994538450f81b2143a9a9c31705060f126d3c3b51b4d356638983e91ab1109e21392d2a6a31c4c1c09275127e0582596c01d16594d3e07181f4a4031764900507ba0f600b26b8c51d1ae14d3628e85151b014d2e388841f09de1abc75149339266495a9a4c5d703514d1e3a9875705894bd62ed92f4a68b013c6fd5343a506106c0444dcb8aba372a9a0c8db0ba644e602a85788b0f44e42a78586a5bb147496e533f8bb615fa94fc08305da4a7a99ec76515154cee16d8246a6730f8c20953378fd20a640bb88d7047d4cd60678066a667143423b53318bb21602997c0eb0c2926a64d48915043224b210fc03b0552087c049532d806a0192995c02702754ca6012845aa64f1d8c53c53258ec64c8e3b48a88a6431d8c98fc76915dd03d607a814ea63b498c09d531b9d420a5298cc5150f8922f615288bca5f7193497d5317a3621e6a98ac48d1fc54c4e0188064a6232a2c3b28a86a61f006c98743c186360f02287c2d30a1d126e0fd82a309351dfe78e8f170efe3c6a987c02908b54c3641c8796a617040c0b05125808e4492984c513084211e2983c41b245d4b5635392d4a60b0ecc981c3e11b4d4c064d0827ca5ff03ec0b148df87ae495446f92a108251b9608b85f28dc31b843724eb181aa3ac403352fd89fe14b297dc057047d4be6840802d023e0d2297bc3d9069921ee38586ff0b2d17d62fa81a1236e21ea58bc7430d522c5a97ad0c50af14bce1ef823325dd4bc61cc915ca5df0e646a1514f80ae3d922e6d14f0b9942de28285010a1242da976c5c72021478604080eb23c1065e06c8196a51b016c94652eb8cca2c0a3ffc0d905fe14b442487fea5d3)) (q (ReplayFast.packedGroup 6 0x840a380cb019a02d479083791e32040c78a80b101de00a423c8653066e4eba25fc1470da612ce6b48d6b020a041c333433780be01e40ed875b0d0a0d448e18401077225ca0a3c3791e32164c25f8f1b03fa13f405a8f2100be040c78a8079028e02c407785190a26146c7958f251e5a076c2e38d9b0d061f5c3d185330f020cdc8cd825f094612cc47d867916fe22dc6774593816a3c841208ebf01aa102c78e44bf82063c542c981db097d164e28981031e2a01e405884fd06f23c6402f86852386146c05a8f2101de009c7928533053e0ee44b984be8a673c9427e80790162017c3d1825f22f21e1434088d70966171c25fc5191e5512ce27e8029003612cc2588417098e3c8c22d847b09223afc9d29258816b12fc28d84bf020e04146b58d690cce00a425f85f90a66040c78a83791e32041408388450daa017c6b58d690d02164c38686970169164e2c986068bf312fc29981031e2a0de478c8029020a041c42285f923860fac07780271ad635a479589111e4a25cc1dd8f1b118a1a5c38685950d85244678a92d300be1a0434c80b5816a3c6a422cd6b1ad217ec79585051e4a19a636193a9151917ee2c886c28bf312fc29981031e2a07641bc8f1900be01e40838105016200846b58d690d0a13f406585f91e5617ec27f8f250b22199c98445fb897e040c78a81d900f202c41bc8f1900be14cc342802109fa19a22fcc5011cb514ce01080cd254e032c2888f26897f008425f80cd254e032c2868f26897f3cb40818f1503b20de478c805f00f202c425f86c50d0a2104422858302063c540ec8029004216447958f290ec217ec2fc85c71e4e3c946a3853321dd21160818f1500f202c40ec83791e32017c36287a304be00a44228f2b261211d49c28f25091e3c9c2e389271e4521160148d3e8d8b041408185090a0e3cac7929131261112fe79683791e32017c08180290042194c48886fb0e661cd40b284bf0d8a13f428485031e563c9c302853f16711b1634086531e5a3c540ec83eb00f202c4014801b004e1f5c42286c50ec23cac4bd8515269a1a943aa86ab24420a524bdc021019607bc30244bf82063c540ec83eb06f23c6402f81050162009c25f49118ca63cb40818f1503b20fac1bc8f1900be041c08280b1004e35ac6b4870d0c5a12fe4628f1b03fa0eec488828b0d063c941808105020600a401084fd0a12140c25f8f2b1e4e14cc8988b38922301e40588ce9246a141c4bd48c5853e2dac14c46699cb6032a1bcc1031e2a23141b98f2103b204140838d6b1ad20de4386815d06a201e405880290cd21b0c98484791e5a3c9427e850d0a323c9c79592a70b8e1d844c79248918b041c08280271ad635a412a866f8cd219bc38644b59222474a058c2cb096a3cb401393ad1c920cb41a884b51e5a492c9d680b11ad635a41308f1d059a0b4478d8f210d2e0dcc1ba83650e1a3c4c78f810b1e2a4b1c0b888c5122300d45d746958052009c488866d0d2a0cb49364917806a245c0a6526da4da1b0a25ac4b527594ec63328254a4974eb49258f2d096b0b4c25a524b8a364eb4165924aa75f181c79553ad9e320b3c78e82db2757102c79053a98a2e4e9e34a92d2a74b3ca49d1c17d2743102478f539f88f6182c28092a7239321249ce852a9f4b118475f860b0a024a9c2478f23257a1e2c424939d112d2c3623d860b254e077c0ed81e11e263c54790808102063e9495e878b10924e6c210851312c23c749cf846916193e960b4817d1f4a3c7a586c513006e182c28091c90db62c34796539f88f2058432f81691e6a3cb2428c05b0c161404953883f10a2225c9cd939d898e43ba8e7c5030a0e3c9c8e78f2485bf140c16f9178a7374a9c28f8f251f8e13fc295520b85ce482a99dc6651e313fe61ad8ff926754e662418f28a713007c03a52a781ae3a7293ecb031e4535f61ad8d7ca4af124c2108fb2920b241492c51f59d420a7a8f9ce611d7d403606a8e9d84823afa721c2cd24f9301606a92569267099478f43f181aa0b4449983f105420a8c78d83b90fa52ebe12e8f168fbb174c2bf46d98b0a3ca2361c51b08f10e5601a86610a3e146c58183951e461a0423f8f490f021f8c4178e291e3640347928fc70bcb13fc20b84ae896b098478e439585e247ca120d1f501c6125c1398f17048212d479082db04f609e478f8f1d06a64afc3ee91a1222a205c3fd85e51e5a1b0c7d98f1b003e0a8c8fd82fb030e3ca49c483951e25179624b82731e2e12d4790827b1e3e4afc8d087fb0fba205c88a82791e3a0d4c12089951e4e179478983951e511796071849704e63c5c25a8f2104f63c7c95f91a10ff609e478e89951e4e14343ee8841030e27a460243959e3e3c840a3817503ba0dec1ca81530b0a2ebc3088f2a896b125c2f284b48d87146c07180830db112d60718e451e3609cc78b82791e3a0b540fc827b048212d412187d919d238a434086c31e5a1a0c4bdd12b1e4917968fa85130a1a146427e80e3092e1b0c79692a705ba09cc78b81f90482017c792807d1e563c9c06c86db12f63c8c734827b096a090c3ec87e123424b9c4249179124e1794297497b9e2e07e412080e30faa09ec0c384b51e26090c8cd897a8d870bcc7d9851b004a032a25ac35101c63c6478f83571e2612d40c3801b23f51b0679686db0a06036432982cb0192) (q (ReplayFast.packedGroup 6 0x3cac792807d0a67123c7918f2908f6090475f8b0d10a10b7e16f80ca85f3194c28680f909260b7e0128472852f00d414b42b582d2057a124d38b1e2505560ef81e1272d054e1308f290906146402d8d6b1ad23c7417c84790b0616446f68f131cc20ad43c0878b0f0a475c42482df04aa0d440a980bb03ba3c84124815525d63c8a16fd2a705de0ba41788f211e363cb40ee807b05bd0be620c8f23006e10847928f2909061464953806713661b6c79682f105f114b63028f2a829b0b3c80680010f0a468492c814d02d239841a8815e897f106480685310db632f479644b39e4600dc241824913663c9424dc78b0f121df4167900d08c24c249cf8f2b0b220de4790824906050de678981dd21cd0be63c588490f0220bc27f8b031e4639a420b8197095e4b2479642e38902439479141518c4e1942085c2f91e3a042c0a8429b9e363a4478a410b9e5203ac8068511253e0b8c78d87810fc6042c78c82f105350b8e1208ebf01d614440008d6b1ad20b8c92c806702d239840178037006a1dec0b08f231e2e0dac1b184990c9a2fec46d854885c71204791865f1605042e00091bf09460d443bd810b1e250a6e330829b04ba1b3c78d8f170d0238a20a8c2f902a2147c72d41519e3e3c742888f290936032c0418f1b05c6054478c42e39e3e3ca424d900d0a220b8c8df878104820de224dd00d05960bcc17682f11e423c6c78c8353094646848df87fb0f020bec1518f1704e60de675f817d24b212047918355883232f217cc65f0a2243c2173d16d1e290b8e3d786530da509be00080230032009432f84931321054633086d2815f0d544994001800202bc99d40b5a7423c82057c0b51e2602bc1ab8f1f02170d6c45140b19e42391478d40018052042c239849b0052042c239847b016a3c4c010851f254e000479580b11d7e39840a880bb03ba3c844b08f1d091e3c8c95e878b1092092429684c721de3f1a124c6db17d63cb20aac037254e26cc296939d1e490546014810b08f202d40588ebf1cc24a9c239847b0b063c4c0778905029d02c6014810b097d00069538029021611cc05a8f1303be140400084971d7d0006014810b08e611ec23c8583016a3c4c05880ef02a2053c71b911500024b320a8c0b51cc1042e05a8f13016203bc27e85190a2614347958f251e4e077c03e92a702160b8471b410b816a3c4c28c86d91e5502be05a8f13016203bc05784fd0a32144c2868f2b1e4a3c9c0ef807d254e1b6417c40af9d3a042c78e900d005202bc239865308e202d40588e6102a2445495c933a8217042c7938029015e11cc238802102aa03b407c920b2542397a085c029015e11cc3298471016a02c49538f2904823afc08581511cc2120c78e87b7222a09bc8cd87871e3201940028248821700a405784711e5202d40a891151cc2120c3c382b4815f02d423d80af222a1e1c1208ebf02163c641378f1d1cc20ad6806925884df00846b58d6902aa0b8c07c91cf04de3c9a085c2411d7e02bc88a87870f6e466c23d80b1029a042c78e80b302a9042e23d80b10216019a0a6d2d10217001412140af88f602d478982e71e42053405780bb03be075c7958f15048204240858ebf056a3c640a883790937124c7934151816a3c4c07785831cc205421bcc1551e3a02c40148d6b1ad211e43298667048e3cb43f086db10924aea15ac0af05de0ad20a6c0b51e2603bc0a642e7816a3c4c07781dd029b0534170c24123e5055605a8f1300ba02c4077802905ce0b8c17282e11e323c8478d81dd00f605548bc92a71e4e124c23884730b06194c4ad91a912c50b9e01092b6856b008406580b51e2603bc0148d6b1ad2077c0eb8f2b1e2a09046c681091d7e19bc23c84730b0611ec730936724b109be27f8f2d1e4a19b434a86ce82ab477c8d08155155e258a0a3c35b048502d605880ef005235ac6b48103020a041c78a8079016a051c1378f2d05ce0bcc17682f11e3a3c8478d8f19201a0eec02f82b50bf63cac3348f2512e614148c742b584de12cc796426f816a09bc78e82e105c63c6c78c82b50fb20de432987ae86f302d41378f1d05c63c6402f814702063c5403c80b1056a1b1491a92a71e4e03240148af8856b040c78a80b504de3c741728f2105c23c6c1dd82e31e3207f406480b1005233a414586810d064b4c792426f84de3c640818f15016a0bbc79082e91e360eec806849b175d09be8068147016a03240818f1500f202c401482b51e5614241bc8ebf04de194c25fc49708e509be8068df906023c5c78d82eb1e423ec41374379828e040c78a8079016202d40648107020a00a46b58d69066e11ec8894337a5c64a34329803724f90ad601482b50a063c9c2c89384856b403474e814702063c5403c80b1016a0324014859108f211c4329847b25c5051e05a80c902063c5408381050052076c7958d6b1ad20ad205ac1031e2a041c08280291ad635a40a380b503b63cac15ac591222211e205ac021028e032c72d84bf1e5a4adc78e86db0a06033405a8f2106f23c640818f1500f20ad419b8f25028e040c78a8079020a02c40148653261211cc898847b1606124c24b8f291e563c8c79388511d7d0cde25f8f2d0a0e00840a380cb019a02d479083791e32017c0818f1500f2041405880ef066e057489884011e560ee40ed918f12e50cde25f8f2d0a0e) (ReplayFast.packedGroup 6 0xb8407cc0b101d23ca41208ebf016203e42418e5a81f303e42c88f2b1e52090475f8f1d02923c6405880cd029a21540aa8f270a02182c2958531097e39a436d8f231e4a3cb4085865f0935055607580b08293090475f8f1d000205240af83691e3e0dcc790837101f21cdc1a880b1019a02fc2c88f291e5605f40aa93830f0220941f88bae829303e405880c11ad635a40ad858d0b2a458c9d840f98162396c05880f901d23c7207cc1491e5a090475f8f29090600040b38161174a05a405880cd018607bc92c878b109203e425f8f230cbe4c249cd41499e5206740a48f1c833b03a4058414984823afc241800102c205a405880c303de3cd407cc60b0a5902c61208ebf01f202c4793819d0a32146c7958f2d02923ca4241860b1e6905260a4819d0a323cac0f08f2104824e9475f419d84823afc0ce8e6101f20ba478c8149033a3c4c0ee8f2103ae3c5404081df1e562f4c79680b11e4e1b6c7228f1b059e403412487810f1246fc3be92e5084e3c7c1388f16833b06740588f2704de03e41748f19059e090475f800102ce05841a8816904921e048df84a30486091c78d80050ca6020c9848aff01963c9479182ed0a663cb2124c19d01623c9c1208ebf01f2403408592591e4611ec20c8470833b02c479382411d7e03e41748f19201a06747908e451e36092432987af237e1e0479493a3164109260ce8f21029202c479382411d7e03e41748f19201a092478981df1e563ca4730848324b22c0c2594249833a3c840588f2704de0ba478c80f9201a090475f85911e523cac9d184830c163e940a68f2510aa14ac25f8e68833b05240ee81e1049105260588f2704de03e41748f19059e090475f900d0002067478d81491e4600dc23f810b251a1e0403e800f237e3c94121851306a23914790835306b63c7c3bd8f128293067478d808301623c9c13780f905d23c6416782411d7e403402d8419029245e403e8f250a2639140658f2105da0ad432986c111a611ec3df42b580fa3c942898b028293067478d808301623c9c07c8149056a11cc72280cb08e23c8417686c0856b090475f805b01f240341748f19059e144c79285191e563a543fb80b11e4e146c9528f2c833b02c4793826f01f20ba478c82cf04823afc806805b00f60c048bc86530f0a042c7918419029226342878f2c8293090475f80f905d23c6423d814c821700dc23f8f488163042c28682411d7e03e41748f19201a02c41ca8e451e36067432990e51e4600dc15a88430f0a4684031814909450ad6249850d033a194c239841505e63c9479680b1072a391478d868304de17dc257419d85e63c94796850d092602c41ca8e451e361a0c1748f1903fa09bc07c82cf00021ebc3ec8ce925ce0a2c1dc8545098e12c40ce82e681630bcc792807d0a1a09bc07c82e91e320b3c80682e306020ad405842e381f20ba478c82cf201a0bcc792807d04823afc137850d066e194c1718f28856b09bc07c82e91e320b3c1208ebf201a016c00088a10eb600141a8835b23a60ad478943959e4214340ee81e11e263cac2c8938c85e70e5432984931e5a0bcc79087bf04de03e480682e91e320b3c2c18e4d1e263ca42c684210a1a090475f8d6b1ad2444c2c992b9108227a22c9c2411d7e00040b4817d02be0d8c78f42f38a1a090475f80f905d23c647228f1b0926118432982f90f5e3c8c8df80370f024b442408f2884df0bcc793826f0b263cb42838f25072b124c23042f385e63cac07c82e91e320b3c80682411d7e0e541bc8f210a0613fc7968f25010a2f4a2c9c26f1e5a141c79291e309fa03e41748f19059e40341208ebf072a0de47908e451cbe0f2e24987be84df0bcc79580f905d23c64167900d04823afc1ca83791e4209bc5e942f381f20ba478c82cf201a090475f839506f23c8428085090a0a3c9c7968f2505e6478a1cac00107960e540b043cb80022e940b383958b223cac2808509072a3c9a0a4c351000205a40a49392872b042c79642e985d20e5479342e989260f2c1748f1b05e23cb407c866508c23c9480682f70d0609743bf43cb872a3c9c28680cb004a19942498d46872b03e480682411d7e199412e81531e2e3cac01a8501072a3cb436d85f8872b03e41208ebf04ba0e5478b42df806e11fc4d940f981f23c9c78e82df04da098478b8f1907961e048df939515863c6c796851b25410f2e1208ebf006a4e647a440f99e3a098478c850d25423c6c13b83091e3e03e40408f1519724eaa17cc49909aa151216fc2f904ee194c16f8f270926259c872933308c213e47558f5e85bf0be41208ebf04da3c5c01a82611e32194c16f84fd0a32144c28d8f2b1e4a3cb416e85930a663c8c20c8475273201f495382411d7e00046b58d69251a077c0ed81e11e263c5479085950b1a3f548b683cb0af626ac38684c70c86115a299c51f08fe3f1c4d984171e921adc3c0882f095d0b7e1208ebf04da3c5c01a82611e3207e413b8f1f0ca6000458192a11e463c6c23f807b05aa3d243c091bf257e090c9728f2106a23c4c17281670b220b7c2998f2a85f309b478b82771e3e098478c86530eae0d3c184830b05f23c9c2fd8b0305be032c791867b010a3f1c27988ff12ca086449045fba54e13f428c85131e563c9403e840b1e42264c8d092be8bf33ca4241860b1a623d222c9c5190a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27764ee8a8f159604445b94cef804204ea674c13f15f204ea5e6c029003e050a086c15d0219277e3ab87510e961d5488e45cd833615442e683c0818b03140ad8af911b633840c6841913bd2d3e06289df9662277a520c0570c9a0aea4f9c0790b8e14145e649eda26e4bf24efc737238e277a171c2e31482045c4f949cf969e273c4f64b4f8222044c5a74ce18aba380a65ec7cf22bd2dc665e9355022604445b84cbd949a276c08b89fc85b30b645434cb983ba3fe2638c5b718e12aae68585b11965273e65c8aab022a273a65cc11702222852643c26104120afa625c2db05ae411261cd0c304aa0bc496a4c2f8dfe1bdc382870b23e92fee3b5876919851c6638f871917952ebe6428cf6974b0484097802c973348748a549898f6e262218fc32d063d2e5e1678e34828f0b6c0a342f98a160be25bfc71326f522f606888bc96db0f846d341978a06065a04bc3e3012d000e0ec800296d713242f244278de6109a1bcc5d506f1261e2ec898696cf060c8924b5d819e4c4a590c03126692c360b792e08e371cec38d44b3839212ca57fc1bf09692be62ae934095eb038467e4ac98ba6160227ac73709e92b1e19692748e371c6438d4abf865647f2557cc391896179c622482d905a4a2254cc7bf1fc613da546c0dd1b29290e2468b36947f014c8ac40f583ae03d23ebc05d03ba1f5a4fbc0510836137c22d49e988061d624ebc2ed0d3236aa4d9c6fd201d263e2e98614884f1bec3848701084d20f609a81250c5d121641e848493130cf4358898892cf259c5cb495b92b6411a4bdc43f0af11b4628e86d092eb094c8b749738e5a37fa4b3c765173125963588dc492c716ac710495f90a2380a4add0c710bd243e21b854f0226243a499c6af07c20c2c8c54917a65e151430a48d18c7a2344420491199ea066c5774905a0fe3dec152908c91ff23fc69086bd1a4d23fe35c86bb1a3d23ee6928d2d0d6e34aa469c8b102bd231664885b714b922de351869d114b0bb436948a3947e48dc6178a430b52321a450c5d90af11a5e34b8af51e6521465ae8614908b18948f44841862e0cfa41fd1b31c191f8613e82ef04a91f1e1ef83ad068e1bfc3a047b78d5226220a8c6a702a11ebe18d92608f4700f421c930d01211e4e8ff863c8eff086444388030ddb2b2431e46d98e7644f236ac2e90c6e450c00e813a8d9f186439386ec8d8b0c5c7a340b18a0e02c2361cf0109963bfa360c9231fed1a5e0438af51fa60aa47ef4695810e0a947b04685884a11c2341c01d004e04f2339c133024618ba336c3451ca119a64eb86690226045c4fb4669948e04445b6466781ba029a302c3ab123917ee0718e448bf3142c25e45f789262cda2c9c0f31c7514ce2828e548a5b0a0c91244bf8202443a1dfc6891a760efa1d8c3b1255d12d607e81a88967037424dc04d0145109e212847487e31a8c16385170fd50e566428d0e86f31bbc37c8f3c86e300ac14a829d05da25d21b6c6ab05220f6c16343698852130a18fc3f9232a040c18f436588a23e3219bc3df1bdd0c061ef8d6700a64bc2179c3df0642359c1cc8e0a85d300a400f813a85cf0b9c0898115153d0b9e563811116dd0b8e1718abf02222d9a171c113022a2a62137cf9304de16dc2de8c8685c3021428a80ca85b32bb40888b9a856b1d54209426f9f2609bc662429b8a7243da137cf930b62323a131c5e119b1097e6708cbb19e9096612c8a6f149a166452d424386f60984121837b04c24ce20b5c16b0176097c7c481791da9097e0b9816f1d9d096612c8673148509662d78da484931c4475e4243a35e0f5c209424185a622920f7d1bd04c2104a0cec6b10a8905ee18b821926a60a0c3f681b3067d05b638a92aa82ab111c99841538d5e19420a6c3e71b850526354869c81f306546da40e98d560a4435140cd8e121bec1be40bb82da05d40be817a8173137c48040078a02034c26585c703421f1c8e1825f0f2612b40038090816b0f7c97840b1882e0b62057c6cb0da6145c3514011896e00363548d80800302c40748f1d001a0b4479082cd1e360b4c79682cf1e3202e407c8f130162033406180bf04823afc0008d6b1ad219b4864836506da0dd478f924702e2160c9c1938f0f01003607c8f13016203341208ebf001a02ec72d80111e32098c1bc80b48023090475f85010a063cac796866d02a5003e19192f6801b0524058801101f23c4c0eb8f15001a003c78c819d1e3a03341208ebf000202bc78d9391175d02be0f38e90802300340078f19002202c406682411d7e016c25a4011800201ec03c8f1b1e2a0f348b6400f81f2090475f8e61001a003c3c091bf23ae03e478980b1000210240f38f1f25ca206414d400f8162396c06682411d7e4e6492c400d816203341208ebf00b603e47898f2103ba00348bc91a123be20fc3c080c3029a3c8c0078f1906b61d6c0a386530022256c2c18afe801f03e47898f2103ba090475f805b01620334006883f0f0205340aa8f22801b3c8407c8f1304823afc000807b00fa00340078f1b1e4a02bc78b8203229e3c8c0a6878123ae46fc0a38f1904b23c7c0b8895e829b02c41208ebf0216396a057c0f91e4202c406682411d7e02bc1bc8f18815f3c841208ebf01f23c4c0a682411d7e003407c8f1303ba02c406680af122d055605880c325d505360b889328293) (ReplayFast.packedGroup 6 0x186c18d838d0e7e22ec45c88870f5e265c49c855700860b6a488c73b05aa19dc5a346738e560ea43b4873b0ce611a47388763227a2a245f788db0b7e0e340f58910924b24946e843e787ce49aa8c2c5b30b7e292a506c7350736094c2368a0ca2fb0f7c1d4872b243633920a6d379026e05328bdcfb110c60d3a8bcc3251f620d948404623875e42048bc455587520f7c38585610abe33921afc44d087e3ec48628ffa85b720340a58f9906be07e416d82450fb2005c31185550ee531b651b85ab18d945e697c802719c9258e1c68962a2c7058c97f85611ff50cde118812d066d295e52b8c8d0b6e29625e2c71d0e3e2f125d3c315174d458622384fa92f743144bd813b005a10fc137497b8af625ec5d24cbfa2a64ddc65f5159803a0884961488b896a222a790c1151425353e099823104463c822d7cbd90b5e2f0a099c3e71a9e0d3c09990809e430f9c790908106910d36192834c865f0f5c1974f4d843202347a6514f86363aba407c117101d37066e085a4a297236c1748fd2a27f1ac454a5139888a0c947d84f158e263c52898cba51bbd44962368fd2a21f04fc0005101a2fa2e3287ed263027943ce2b2908ca1e3158486a50e78e76454280ec5d7227d326e141819b203929969798f948b7b299464d85bd1495435611a8225005943261fe837aa0f704046714ecf888641ea2dcc5b91d9d151e0758546a18f147430a41198232022284cc7110e86189c8b0508d8e6e47da843c4551b8d41fe3148e34a0f310fc6e7500fa1ca220a108c2110d4140367ef83809fff1c4c38687490af5046608c903a9ff3011c2bf4ff7809a0b227f4c37d07ff0ffc0654fe387c20b1a7efc32106ce058407d83489f6304e47d84fd5a27215ea7e9caf908b63382462c5bf18851676462859d0b56293a488c145183e24448104fc786520fe487e91949f63049c016495d865a25727d2c76923d53e4e1fc83a12325283619080b5141a03ec1c04ac7958e4a02506c8631acd19ce1d48177064644a411182311ee21c543a284bf1f262834339862d024e047c7c74f93897e47a22b1c56314193e3e19183d722520ea4118888b02ee3e2607e813c9ef7248c852432fa4aa0cba7b8c32307524aba0a6c14d0af53d7e46d810f036d3d2e8bd81f492bf15742e9895f11b530ee3b190f28bc72abc2f185ef18753d1e12884009e7b1d9c6274f3986164c048914f35875228ca0b6c5d502d92d1e7388b469beb1b1c36480ca929b04444a64947928e174234bc69702e637d236bcfef0dae3fa278ac55d141908de3858e02844f0f942bf8f150ac2157c11b8227005914ee18b853a9d971b0436181711d933cd476484cb09923dc2764d099099e3dca361c6c31d9613242678ec89e6b3dd485084cd21353cce8b681d49e4b0fa47924f2d81ca01d248dc9ef12350d36341834c843b0c4410e4f2b83e6032a449c899112527be08b811313dd3ca621b8a2496670c8c1d792ae82db1ac40b647b792ca1edc5994eaf85060efa6f8cdf11d5d3c9e40586ce9ba30e3475743c1833643546e883c09e4b1ac404f82c692ab11544aa857e988302a4486804f02a11dc63b8870c8b4b16946204f238eaa4dfa503c6ad21ed226e03f935d005a4314439c4411141023e25981c90276281c09f403b80760a9c0fd808f10e6226a5cbc5950e6a11e2455c8ab172d3c86099923a9e3f03ec0b04ec7a4e60582361c6c31d8d2f5630f8bd49e371ab478d4f1d8d523c6e2ea8ddc9e2b3c541a64f19811a1f3c0de495b886618644ad4f17a37e1e049684f158e1615fa789c3e9013e1ac41644da78e160d224ccc54f0e4e186421991a48feb186431d885b133105ee442888f17c21fd4405817a92330f7c09883ab22ba1cac098833712321c2c6d3857c9e031a7435182ed26353bfe2ed85809dcb1d8c8ee4b7d81b6476c2ea83f696ef02040654b7596ea2ddc5be450f8a06143a76aced51eea03647b34ed581a2034c8434ecf9a16441464d4ebf8af61d243374ebd85463d3274ec76318cd3a5603b807d1e953a464e48765137f23b44df49c991da2722734c6b919051c6638e871884df43142bf425984de0962730cba50af9397e3b187691901248e85686db21111b0649186c11e72133c7ff4e5b8d620a6a298c5030db614c272ad00b25fa19426dec0e90a2e36f20a9c62702a50b562df85a714b107f60fe82d5051139361ed82911279295e2ce8a56909b020c42648c980f22322724c58501e92dde5c585ef16ed38ee2f185e118852a563898a94879f0f5c1e74e35a4f64402705c7530d4127ee3b28aa493b30b9c4ec811713f537e6578876515d937be66b8ded8eca336a5e4cded179228442ce8a049793167c2db8bc89bdb280c5dd85ab17812c4e2818b129b8b3b940004d0f996e16c46874dc3809e472a6d3c057243528ce1f2822b069d23fe3868349020238c2076c0ed0a9116962c18a2918a2169451948fb91fe23ea0a6c70b0abe1584431814c9b4b10dc8c49184988328a452d8c410b7633126cdc4f71f1e13c26c6c09f0d6245fa0a9c22f02a524a630c89289ad70a3c31a907880e301c413e4d698ac204ea69dd2010e0e37620d1c32d0345349e2ae8d26929b25341f74d278af2349c6e54d318126479c8fc4d27883249ea68fc55d1bbe2e9420c857899fb00649944acb8a2e12f2547c07f057d)) (q (ReplayFast.packedGroup 6 0x224e13987c690bf3c2477a89951e21211e3b28c828f4f39d403a8139069d16ee88b834e8b431e9c2dd85a114b51e9e53785a9198915ee2ec83df0aaa22842bd8441024e3c8c672472383f222bc9af452d92320eb41cf87c70e821be437f917b12320f7c66942638eda2f6212fc26304bd0bce661876719b105fe7d88348825b0f7c096817f20ea1f1c1d687410dfe1cb4882834882ff05fc5a383a905e512ae3b28bf085e712ac0bf884707be19c429683210e6a0bcc129900c8a5b23bc7f586830a5a323c0a58bc08d07217c526452d8d06052c2964683954e1c8c5ee452d95a21c8c66544ab82fe0ea44238cb3150e2bb40898fbf0d060f7c2558f8f1682307414e88cc82ff19d4296817f075a1e9c47786cb18be3fbc918887d029648a243ec765176514b6296817e90bf217c2a791e50eca29e242fc76514b91af630f86b7118d14b633a8679075a1e9c47788ed1f1e1af442f887d0a5a1d94666487d8cf2153c71091e50eca2f7a42fc87d14ba24dc50283ed142d1af61d688ed1f1e19d43d388ef10be27044498bbb19222fe41f6831b0d79224e0a5889293831b2c61e90611fdd217e1d688ed1f1e293c5018a1507da0c6c42f452d927622144368723159a2a442968aac8e47044c391493794aa27945028a170c3e1adc8a7487d8a9e47948c589e714e621f450d46bd875a19d44768c890d7a2c9a449cbbd17422c044e0887d912614b242fc3ad0cea23b452389e30d7b187c35b8eae82ff1e9c35e8a31156a2ec461f8c33126e044c0a5817e8d7b1e9c62686bd159e2964089867919921c8e219918912751af63d38c4d075a23bc62e8723154a052c33a8aef0d962b8c35e8fee8e471e9c6268c5d126e217c43e86750cf2153c8f28d1b1a221c8c8dc4c5d8a9e19e48f28a74989b323465a8a4b075a23bc5df814b0cea30f636590951fdd30c662e8c68825b07c4096456f8ade217c32b876519062d14937808d0559148e2a78dec825b04b489e43ab8a4631fa096c3ab07be37fc4b986ff0d960d240c5812d212e42b477e9269186212047b4909e825b25cc365876d07be0eac3e38dff0dfe0d240c5812d12e630f46348c3318ba48cc8564c3d875605a461e81ed045609b412e80a105b930f62d685a119190b768568ef92112415c7bb82dd01aa461c60c42bb80ae0aea12fccc31a1a17bc12f42639976098c12f4c318eca314a488c76718d10ec64b38911076126161a3834900a643e2488c67d202d211e47d907a876324441d8901712320edc0f88599908e30f461885991899211e42390390b363302423ce9719310ec680b83df075637fc37f8349025a1f1c0b481ed076209b412e827304460284844884720ae3be47bb898523e241f2294c5291982326467c8a0d88664914823491198ca3dc45418c630b6a16a42dd8caf19aa341c1d489b711b633848c9867f141a24428c9c64d227224727b8c3df075a456c3e38eab0e82292437c86ff22f6334e1a483e704da104c0fa80c11b562bfc7e84c6598ca405a11bc237123931966328a81075a456c75588ef17ce38846694d059a0a1d9c6944c6598ca0eb43e387410e5a1b2c1368f7b2236434a79ac7310642359c1d683df05e609748064925924a0d3a476c3df06163cd47b8822b11da302a632c3ad07be3aac3e38e7d0e821bfc396834922f6441262dcc5b18c945ee1ef83ad0e821bfc1a486fd0f8e456c2e98e03024e3774326872b07ce088c8bd84410d654416029813d005211d2542c765150933c63b28a8515d6306c3e58cf08f4f0eb41ef8d67016a0c843988b1301f61e9a6d2c6191b49155e88285571865463e6e38b31127d462e53a89c114e518be716862f24f143ae30b90eaa2fb08541574121a1a23d8c6ec8121025e371a163c08300fe0b1a897c55d114118ee30d863b225e1dca8bcc4b5224141fe8c28a308ad315a449c49d9826a04946e342e793b20b9c525507b8d9642b27efc009011127be2319080923727bc48d8a969e6315344504f238e1645e278ec62520fd1ede2ee87b68a6303642984e958e963c8a738cee5232d37462ba907a985f1d0c78e4865871221925eac0791d29261e2af898687231d2c3a382c907220b1a599c203266d0fc61f8869e83df0e8c0f7485389fe214a27ac02909e92c4e1908f30946f0b4c58948df87b2237a2fac1db0be91a5617b86948b2705e42c9400783b6001a214c429274d260e3558982946703749a549c18e4e2f5211ec23d0265244646d8af919c2049c488492580aa302a488c46d22f923be97f8163064e376a255cf7106160ea4519822b0cee23b460583e7875228cc09c8f71061624441f343af875e28cc599822b061612ac104818b04f90b6e1cd82db1ee20b6c115867707523cd418588ef11db01340238c8704f90f9e1858f35075208ac1f3813911da321c06e80a2922308ac255820911d923be33288eda55e08ac13e89a100ea23bc0608c2e9117107422fc05508bd1ebe2198431146d0b6e33882da8ce70d7c70145b98b6616fc527459d8ec616722abc73b0b710b6e16d839b83e21b6216dc2db06421cd41cd825306fa0e041ef8fdf11da283216dc2db0ed219dc738918522761cec3b1915115122fbc4928d1a85b70ea41ef82db064605dc3e0813711150b6e33987692276194c39d89110ec6405c5448cd9183e27045f78d1b1386) (q (ReplayFast.packedGroup 6 0x4e63e380bb0cea24641158231044604e434290c51c060f9e88d8476846f1efc74388d68273246479a411981760f7c1f384270ba604646b3891d069e1a143828325027237740bf8237088244e4359438d8ec62a241c68bee87831da41e0452d89e614b21e0c76315123b2c64042378176109c08c823684531b0455e8bf7164631dc141819b1f9d04661f380bb07be0f0402b86c30d0a08a41f386c30d0a02ec21383c100ae174c1ef82230af605fc359841b02323772361c3c10c9a02ec1cf89190b490f0605d842707ce380c1e085550d0b0f641b043c19c061bf43a0855f0e0e1c0c1ef85d307820d0c093813912321c545638201040e181c48b8f1b0b491a0e14c829d0182032446f40bd817a22aa311ca5b14c617bc54545a58cfe097452a442787be02ec213891d064a0d3c09c83e71ace1f041b0817f0e0a169489c857708821acc6ee45a5884e1f1c05d8919069a247438588a10a8215e43a987090ca2359c3df83df069e04e41f380a911de19fc16d866504fa102c1d8852d976e3b2c48f44278b4a14b421345a58b4a0f7c05d82230462246412e8a550e56181620c817e8b4b02ec48c8675069a088c11887b507be1c540f6812706861a121a6c34d0b4916863df929b0d0908a6114844502fd0f9e05d891907cd14b629680ba8977285c62d417fa10205fa1e0cda70afd0d3651485a083db369c2be419f8bb213e208fc5d3223902ee05d83a907be16ec13980bb833e047c1d480bb07be07b41e08d67069a24941cb81510cfd0f060f6819f0752047c05d823104560f02213c2330cfd05f60be905702e63f5a0bec17d02e23f621e0c7bf08ea11dc74384270052032434e86a5027a2ccc15a43378eca32320f6c19f075207b415dc66504f90946355912283db08ac1118231023e02ec0cf83a90f7e18b43a187150cbe198c6c086a521fa4ba415a419f8752047c05d83df061609b41a6891d0f820d3c38492971816007c3df920f0d49047e19b811f1ace1cac3029081064a0ea43e080bb07be0aec13e839703da067c61c867e833f09440cf80cb05860ad21cbc6750fc10aee05d8337023e18143848327064a0ea43e0830b252e0aec1cb867f0f7e197c3524397823e1f1a15dc1511eca2f3a0cfcdf504a2360425d80ca823f088c1198337075202ec3a183df033e19fc08f8682833f0f7c1d4826d03e20974115822304660cdc05d8333142a19d48ad81ed08261cac31182bb0052059c319841501421cec0b4868105ba1efc23b8e1d1d0e13cc27e86a51c32204c2f18937146e017c0cf83970d863bec1e08eda872f364492c419f8f0e1e1440b839720463de47f690af2116075c0cf4a3797aa41348338eef1eb6404c7ed90730996016c0eb8a36926f41b478590b1204e40148538d91006e4b2a409cbd5102a017c409848308fa3b7c7828f031de6076c287481390260e5c77b84812135204e409881725ce1e1c49b86c3095e3c1a49bcc1909023df240ac8151dd612048314815890611f477442dd8e763a1c40a83971ef60b7240ac815102e1fec3c38936941b02bc34f497380aa43f24b1c05508b9247e8e08a1091db135c7664893923a0c943f0485f987647622ccc5991dd91a0e8ae86828b33419423f906a8a5340b47ac82a720890f061ab8bac87630ec41e090931fd50f061ab83531fe10ec6708905c875f2a7448f8fed06b6416205dc3af0176224c80b43af875e02ec3e39016875f0ea405d83df045609b41d78413202e0fac7c780bb14920e7c1d8852915ce2f9c6568c17078233b2294ccf120bd0ec65428a80875f08cc16d821501760ebc68a8cd5195e283463143af866602ec11982db076205a41cb88170f0e20543fd826d03e216641158231042a28544b981ed0d96028442f83af183234142948f828d074aa40c9411f8e2a0d0c08f86848a4702d41808f89232902ee05d868305b60ea49798523119b1da43b18bef19b2258c54446bd9eaa45aa341c39b017515be06a82cf05f61fec3c291a125650b6e39d82db0cfd148e1ef88ef06422612096c50d01d902ee466812d070e0f7c05d891d1a860d3c1898a47181641d447780470a4619c42b786cb11f640240b88f108adf2a1c52d8a4d14fa1c9c2a786bc8a4704b41c383df01760d3c5238c0b009a011c02a801f1a8623bc466907511da043c3e0867f168e1a0c291827d1e8e104a291c2f716721efc76584f318e631fc291856e81772334096838707be09b4119823104ba09cc115867f148e3e3c83a8a5511de2d1c341841301760b0c601813c94ab0f7c190873514aa0df2341c683150d295619087352019291e4668a1b83e244f2342c663084a081c342456f98e631fc2b78abc8bc7178c5578e3b18a509ae786906f2052401c6c8826a942f317c6184a158cea4cca1d7c33302d20cdc0f68397102e1e1c5ae806924b200d450a80a3075e028250ac0d71b2209b47a94a059e1205d476b4a03984e1d9461548cd87be04b41c388cd03e219d44768f8f073e1f1c136841313cf0b0c23b47e18fc2104a4f2c3df0e2a04f460583270202450c136870d138340ec209499580aa015c1a748cd825a0e1c1ef8995073e1f1c47688cc932b04b41ef8675070e0e7c6ff87c70dfe09b41158349082644cc23b80c9096a3f4249bc85f1b22306403180371efd23367c7826d1e96104a457c6751ed1) (ReplayFast.packedGroup 6 0x17f4004867709e6450c47f8375033245d447d8905072620448df832724724c443b2817524de3f9a193d071094642120ccc59d0ed21d8c8a88cbf22160c9a045c3df0752001c12b8b13004202ec099806f0686261411483fd03e6032c33e823304460d7c1158465011616740cc4257826601bc111800706be09ac119822b0176174c1928257010a0e346ee86b3088e14e4278438d8ac602221afc3d9064a148a135c133000e01bc1a1822b04460f7c1d481f3017609ac5898985004208a41fe87e9019614fc28c851b0a26382c30a426b826601bc05d867d04463a4419242578cee02ea045d1752622022c3b28c7f19662bb468c890f19ad06663b4819926d108a6209825706f5001e09981eb00de09cc00341998ec6307c5778cf50f9632d2045ccdb1906347465b890f15e1001e099806f04461cac192822b000e3e3c118813d01fa0f7c1d481f306860f4492a8233185e066405d9121052614fc3a29183130a1c5433b867d04ba43bc04590e9045245d4296846504d6276c3118903147909ae7658c75157a31cc63b88591905022e348808b24c617f439c4229817604cc037823104461cac192813d000e0f7c07e8343075207cc1e89255130a1194466408b8ea6254a003c0bb091e0f7c1d4813303e60d7c209806f0456460c81d8715000e43a416186070c22177c05d823104461cac192813d068619f433b83eb02022614119858f13ca1c34617868f071a14b40458ecb072a276a045cabd18e631dc2e68bf6800f02ec24980bb07520d7c1ef8133082601bc11882230e560c9409e80fd068608ac3f48fd105de19f433b82cb03e60b0c50080ef0052460c4c282330c1211ec30a87530baa066425e86a108f2160c1e091750a5a23ec80b8229120a0174135835720d2405451b8f5d000e075c04589f2871b4c941d48ecb1cbd0d7e136806e864b02ec2e9835f0aaa15e2037c13307be02ec1d4871522524bbc3e0870b0e0a1bfc384832504d219cc0f590fd00de0ebc185838c875f0f7c97780bb075219dc330438d81761c54894870902661c2c19283a90f820f7c97782690ce61bfc38281eb21fa01bc026801f12e619ec33e8309252e1694477840b07190e563028a62871b0c24134810f03e635bc065853f0cee098469f851b0a261a941c68bc9075e0e544668622872b2f242798ecb072a405c3428228872b16dc636438d89e60ec448f8ecb071a320c3b283948d0b3b2c0a58c748c8f276c3118a631422181652685cd144116ee75b8d130d0d0e36915876922a21d8c1c691eb1be232022d2c1f326da02ea2b1c7430d9609b400444b98972345a235c76b0b6e29c21cecd0f15150e5e5558a86872b31fc68c8d211b4a32ca1a3c43719650c9e6918e0d1a350c063b38c96847b1d9c53f4201990a0e545d785e119b504ce05d81278cfa44f205dc3a90175048e15f82c90d5647d205dc0bb04e602ec1ef85ba817704cc1d48d67017609b41ef89c0817704cc979813301760ea41908d670e2a048c06380250e6e097457d8380824704cc18083210176049c1d480b502460d1a099c1270752080411e82391bee0e7420c8132847b1cac100812707520f7c6a7822b061600ac19342018d0a049c1d48201047a00ac1ef80bb08da0e5c11987e0872f02ec09383a904021a141ef81e30b4a079c18491710196146443d43479d561c5433f85631a9d08063428127075202ec1008d4e864f0e5c13e86650cfd0b6e3b38a7884033aac361412787be0ea409389c1024e0f7c1d48705068d049e1938d6701761cdc1d483210c0a0b6c1c0820107be02d40f8830104a6049c58983ad805243ca093c71519c2049c20e899085b70f7c05d81f11ace1cdc1908eab0e2a05744c2855d19c224fc1028e310c8e33f461782db1d810c9e235822b08d60ea41ef8685075a0d2419383a901763aac11988630d8711b433f43ad8d861a1423583a901763aac11983ad0cfd1b0e136846b875202ec235872b07be0d3c1d6866088d70c241d483df069e247430281f30e5602ec3bc80cb08de11ac93d887a875b1c5415d80530686088c32d83ac8d8311bc10e434784da0d1a330c3df112513c627884f30d62460a302c3a9227a3aac05d4599902a16622d2c7792546057a2d0ca750866292a2bdc7430c5a0eb6819856300590e7e230898d11ad0b7e3e288b685bb1d0c3168b7e82e3278459485b513d50536014845c827315e43a98650817705341d4813901760f7c1a781e326e1053688b813985be19e405d82df075a07ac1ef839f0f8e19d438a826d082604e44c489e682730b7c1d687410f8e19d413683df0dfe0d2405d81c9037e0e7c12e81eb03c604dc45188ef066605342a082dd0f7e3a1c5ea8ecb14063a342cc805f0a4e05c409c8a048a4f400c7298ed885bf455405d414d85be053422b450f98ce30a42938c5085bf176c2ee8456848b42cc85c82df217902ee1d480ba82332b0c12282cf212102ee05d891907be046407187a6888346541fc817fa6160dea08cc3df023226540bf8d67123a1cac90d44278cc209f20bfc3df0232265405d817f123208cc2d2872b044618120bfc8af023104e60ba8ef51dc23c440eb850e8233046405d813902fe24740a8870b0cfe15e43a981ed8f7e197c6c0417f827202ec48c83df0e2a08cc118822304da169433f872b02fe00a40f683430b41)))) (q (q (ReplayFast.packedGroup 6 0x2d7a40bcb3b102e2c7a40ad22b0e7e22ec40187631029205e4948b2485ab16c48a582d48b9b1d8c2e68ca4902b29e45708b9110ca2f7a408d151066610dc320888f10162042074c0e91b7a12f2291c73b0ed244ec29148138e261d0c355811e89e313c4544481186821f2e0f889dc8ee3458c466471b886e19022e6cae10d862e422dcc5b322a1169e3b482e68aaf01342e644bb8aba39821b9c5d31a4e1caa18fc31f0b56169c51a431f918a297216fc553258908a611485b3097508ce38389d9267d05fe39b817e83cf19ec0f3830b063e079c1b9873b03d60b7c2dc833d2532155c2ed81e311aa08cc22a84451662373c130921486e70c7c1b987cb0ec61dac61d85bf14e1196622a8445231d04e62ae8dcb02b649ec78e844502710dce18f87cb0b72196438d41e78e360dcc2ed831f05be16e439d81e303d6235451482331bbe11542228125231e1d1c947929b03ce01d21b9c71b063e16e400387710f9628a42ae8737074219c4378827511224904071837304f91f2e003831f0ee21c6c2dc82d50ce21caa3d3c5d3232a1f0c7fd8fd522c91dc638d831f0b7207c432cc7710cb11c6e39d913d063e07c42d846a18bb6006c09a8f32863f1cec8aa8671063d18ae3b1873b0f950c7e18f830b0e7644f416f85b90736001c350872b0c56203c38d873b0ec64c7c3b48a650f4e4c8a407c32907ae0fe44a7855b02fd1a862dc839b000e4c9439d876914ca4544173838f0d411f2e3b48f9522a21b0c57747c78e761ed63b187691f2a307c577929d19e90c7e338831f0d1f1cec8aa431f863e0b7c2dc868f0d5e0f8416480db05821ed410484028f6b1abc1f082c907f20e8413a8a8d09664b02347c73b227a0e6c315831f05be16e4003872b0e361a3c3b4876315122bbc5ce87a7983e0e3c4a647718aba1cdc39ec15b24811bc62ae8ddf1faa1bc2395c8db15f21574378c2e9211a04ea35ec3f9250d0c7e18f86d88d1f0ca41eb83f9129e156c0bf838d04f918ae1d085b888070e8413e431f83d60b7c2dc831f0d5e1cac1d082b51526199c35e431f88060b7c2dc87110ca21c2437d862b063e1a3c1f082c104124a1c6c2468f8e2216e420186510df60c7c33382df0ca218ac347431f863e1bc2201c1eb08061abc39e472b87f20e8415a468f853a1af2201c64905be16e4365890d000e27b489b922d0e221cec37881f1053a4a3c3b18769202e45ac72f82e70d1e33d42528e6505523d421c6c18722dd0b7e36c85b90e560e84353867102a211549b9844516621c442e989430e861d6408f862706ea0e3416f8027080607c445842df87420dd416f827d018607c43ea472b8d4e1d0c388901d02a21cac185873d87c22a34164472b8d4e1c4431381510b7219ec33891370de248b41c646f192864d248ca45b98e7644f40f585b88da30c2c004449989321852361c1170d431b8c871873e81cb039416446738d5e0b222dcc6a10ce61abc89180db061619c449990c30cf609f41d98387000e1da417385b922761cfc45d88030eee1b0c2f9833b21b22efa361cb6f22a62e02350c6730db20c2c33886af0e22047c3a1928f0d963f7a339c67b0ce51a460038fdc8d1f04fc17380008ce71a3c339873b21ce16cc5a3468f8ce6001c3b48763196a32045778bef173a31a421783150716203a339c73b227a1da4347867b0ce6397c333873b0ec62d1c8b590170e7a2bbc67a85a70b7e02342528cd9151233841d989011ee51a3e39d913d000e1da489d873b0ec63e545778bef07161cfc45d880310ca07c4992468597160e2c5ec46838e763f848da46738d4e189c33d81510ce20c9a330c1f10275144628890c68cb31dac3b48bfb0b4e313a16ac76905aa30fc2d58a308c8f49c483e903f114e42221f8cea725210f6e1ed829107e1188e8ea8c188aaf1da42ab46058cbe43bc46b45cd81be126c060829e8adb1d8c99185b70ad916e683f91850b6e30ca2d8c7630b4b16e461b85b7146915b63b48cb48aab16cc2b645238ed21d8c8a885230b6e2a22296c4692249148e3b48cb51be2397a28dc1df1059143e3a1877089e316ac66c44bf883a11e225cc023004a18da1cacd97072902a674080a883fb128c8d381fc86bf298c2528a3c801f0d7c0074479840a35721efc54121490f6663d8c730b6228f21e0c5d320690ec629c85f8875f17746c643a980a20c1a1cacb2b22050e4e05f8074871b01bc06482de86eb0934127806e868f0d1c63f43718e0e18cc22d857e86db00b425f80fb0b2d0d7e4c1804d06d905fe0bf83d080e301c4065408b8d52022a1a7cc6b196d0d266318c29094a31221a1ca5724710c9e2308a190d390c960648254860339a463e429599b62a2c0a58bf084d72a0c54386b91515095e5138f29145908ce441834c8463186432c885b0c7908a61149095194d08ae3198371097108a665a90611961088e65986b9196d037e06f82c08333430428741778a721aa487b4175860232aa099c7430de1022e3a18a94800f001c0f8813280df0a54506400787be0ea409980bb000e02d41a7834902ee1cac111823113de0c9433e88ef03d6489c1f588cd0c8e09cc0b54007826607ac05d80070cfa0d440378343046608ac1118215021e0f7c1d4813303e61c54199918306be09ac341825716262614010822907fa032c29f808b0baa185420586d105c2) (ReplayFast.packedGroup 6 0x86480b861b02f6234428bc76518390aae8ad88d5000e18ec7ca82ab06270b643b28a8b02222bc2155c007070e2354466915b1f2a18ec8ba831322a20aac33b8219168e10cc28b42ab800e3e5431d917504320e1c46b83f9129e0f5c13f841305ee0aac3f7880511021e4a189c0071f2a45d410c874311fe1cd4129862d26a20c4c19f880710de1d0c39a82530c5a4d4438585d323da190247fc0070f4e235e7ca91750432235c3b28c1d1a42186447f48d79842235c692490d865a435a482d18d1c1907be19483f907ae07ba11ec23d14d1240e174898686ef0ddc92048ff97362e1446846c591fe1b1245bc32b116d23fe09a844d267d173600385cd11b62be446f813a82f72d146958af1173e05ec610472b8d52030c25b85351b3517360f585cd0e5508c610c823091df297451a8a4f12b629fa475c7070e162b1a42dc4330b0d1cc639890428e4f1c9c49d885b2371121621884851251238e59f845b0af9237e19680fb10a505ee10c817a91af1864468472192b6331a2f3d28714bd161e2d687210bce161a27cc7bf153213e246ac1f1119b456c89e43ab9a9615e20ccc1991a160eac63348c59d42037a45bc2211ad50d2e1908d5306951f1e3b187c690a7094c4e8481580a608fa408c32b049a324a3e5cdf51c7d15964ee876505cd04362b2810c858b020c03f82c48d43026c350405980da01623e3c8e3071e24c23dec51901951e86129873512ea49740b0475b8d62094c79c82730e6a1b847c9865306160d4438987c71026047c98191b10012487c47593170f661e843cf928725ba036463c92090eb6076c3de47c78bb21ac41298f391ede101c39a86e104a608b48628b31167e3c7c4e847b58032009422e921680b30274097845100b11e6e35881f30baa14e4981861507fa17f41708d9722051dc61fc90248dcb020c54746e1804e0cac12692808d8b41e497a46c38582082413e4685a2ce35a40aa463b8db2001c0f8856c8b5f186c4684571847e080c584446b88d62da22b4cfb91f5e3eac7de8fbb1f8615a436d88528ad3036406a8ef68a471be483b43d18e7644f40f5808b800e022c3b183d10ed61a121e8c8b701150f2622386ea8117001c045429b8a72111c4c78e0315920f248c184f281171cec89e83d105361764389808b0d021d8c29186b1023e25942b4876903e218ea2b4d1b115462d545c1819b0f3609ec6f545239fba022c3b1876917de33ec5a1429b8ad2022c39d85711a721d8c291829b15b515c65a48569a1ce15a40458763263e1d8c14d87b48ad31d8c5b98763137215a42db85708ad31dc45c1429b862a1c7c30d86e50d86201c400886f0ad21dca045c73b202e16bc14d83d107c2022a187c7430d621754472911d0dee1bcc18745af8e7644f439d876922a218ac2db81f126d1148e55485af0d862f0a14dc6d90a463f7475983d10bb21c4c3b186a912860f448b586a90efe086437087691176307c39f86c508563384998921123060a6a370c2190dc1148e36c8fdd22d61dfc3b488bb2276148c39f47c38b6e07c454447b597861b0c2db81f114251dc65b9873f11761ddc3e591528dd70f848668e02861f0a446dc8dbd061e49521e8c00707a11556219855486470c8c6ea80e9005206a21e8c3d11cbd05ee0bd899687a31d8c1e886838dd60e2c34181f117ad1bae5a481f10d050f463b18fdd07a21b622d5c317174d0f462d5876903e20f422d5c2d5042a1cec408457183e227fa2abc557060d103621b857085ab1b640f882d51ace10342b6cfdd071e4c92296d19d071e4c9a12bc7af04ad10360f8840d0a5a0b541d08d6703ce1cec375930309320fe42e68fdd0ec61da45448cd90b5615b2375c2d50742359c3338fdd0ec61da472f916b1e9a2bba2e6c5d30e6e338457c8ddf087e04ec013802101f60db45a785fd1e5515b68a08c1f15122534577452d85aa0e846b3813f0ec627742b68fbe89330e84185930303e60fe424c936f04f9126618580db00ea094415f801d250d10360f38fa485ab07c40f382d5081a14b400385cd0ed227d45e28a750932332440585ab12951736206876907a3001c1e888130b9a1d8c31d45cd800e4daa1e8d36b0ec60f445448c8115de2d0c40481111e31145e3758f3a881b07c400385170b990b563b482d503e2001c0f3840d10264dac3b18d1b0c77174c89d83d11a522fbc4038801062a21bc31d440d881a148e0f8856c881b07c400385170819126653a8add171a21945ed440d83e2001c915873f1176200c3b1876907a32a245ce8aef20622fba16ac8c503e20b541e8840d0ee2123c670440d83ce1cec33f43d183e2173216ac3b303ce001c16a8409081a0f4424c85190c0d12662e98ddf15f2043c57f82e924421f1a1e8c56d0a450b5616a80070e7620542e98499081a10242bc85810e161f0c08783d10f6920561d985cd83ce15b400385238a46173216ac3b303ce001c16a8814918b001c45bc1f10a2f1d8c34144298a2e10a2439c7571d29101e2af887288031d0c89580890e8a0b94203870514721be45fa8400915f157492048ab8e863c02453cdc11bc1226e0038a609127013444d487b8e263afa431c1db13e5214e20b885290b311a4807408f809a023a416c25d190d205e0d889ce85c706c41714815902a48ac39f88bb110e1d8c416877f102d20b65b28b951252)) (q (ReplayFast.packedGroup 6 0xbd47d5451187424c0c2209297004e0cac458445387424c0c229416b849a049c0f6816b07e307ac09f416b84ce094c1d0867d007e0fc41fc897f03d605ac288856d8b4e15a62ce8fbe8a232dc453e8a4d144229dc4fe8a5b0a9e0c5c79383ee87e314442ce83f08a2307ac127867d16e209841d0803f1f7e19f413a8faf0a7e3cac7de851124721b6c7e143f183d600fc315424d8742049c0f687130ba607ac2b4824d09463f5409d80fb06f60ff429f8f2b0a32263a126c2670742049c0f6824f049a07ac2b485d30e2619f401f856d07f225fc29f840b080a023c76a83f104ba0a6c3f482d50d661a0432393110d2e45d22b6c26103e60e840f585692606481c126881504a6093c2e9867d0f4e0ad429f8f1f028a1f4c8b0837f141a0b541ba45698ba63fec56486fd0ac21134370897a898b18048558a5116ea04545298c95193a327a100c601040242aa251c6fd11d50fc612e82511059049e09381ec85c70e849814247a64237e20f6c4a304a613141fc81ed22b60e8401f81eb03e6102c12389a126e2445c03a87d5003605840d689b30fba41d41f84247898a07b420581eb0742128c39a86e104a6194c8ad803f04fa15a4150824713a226cc3f28ffb02d641d477c90890ade415a123c3f9074200fc98586cd02c2041c7fd907520423efc123881703360b8a2b4c3a103d60fe401f8dc3047e4bec00d805302c206b44d987dd20ea3a9c12344c587421e84251d15b0cfd114e1bd827d02c20f9e013801b047d07b68ad83a1069a07b40d883e70cfe194c39a82530dc2091e1d0803f20ae0fe41fe835108164224167824723421fec22989a126e24a42229d05721120b3c77c827d01aa0bec1508e79109e3db21f3c4530cfd07b68ad834d07ce00fc1d087351f261b8422983fd094641f43f4829f0d5607b2251c3a1007e094c82b8351094646843fd926503ea037484488bd1eed114e1d087a088873a242b443e585ce277435d8668815301d43ea8ff8807f23540548671007d02a600380a90102465401f8083126619e41f281eb26e61f1c041808106e90f96921803f815200fc77189a48153001c054425983d609621bac8fb0d9645d46fc8517202e326c597423987ca08e46a141538b4e2dc2036c443045e19ec357830b1f3e02740a98f39057e09f44088dc700d9054e4998737049a093c0a98fc7053d054e38887430c4e054c8158ece868f118c5d242bf8e6e2432054c8d5015219ec054867d007e0afa054c8cd01520e1c1a383750bae0dca1bac0a9068e0dd4466838708871abc1f0830b12663e7c98181f322b236540a986bc86eb23341a38387015217541b9c6af045e1c444998f39244644721a3c03f22b60afe22982bf1a3102a646a856d01510a6e29c85d5131e0a6c3958606857f2e341c78a74821b0cb408642378c4e0afc0a8406d8d5a01b4016844304e61942115c5d31a3d02a64668387046e0d1c33d81eb1d561cdc338837303e22dc409f83751f8e37e42628001188202a447d86cb165e08ac7cd44c5a2ea02341dfc84718fd0dd60f5867106e607c409f8eab16e21c442ea86ad1286084c47d86cb235e3e6c5978df90457066c28b42138baa1c44356894303d6189c84c872b06ea08ac1df90d50656084c10e827d0bf622c21a3c237070e3aac1a3449982763c7c0138498846f08dc33d82370cfa233401f8d1903e219f401f84538eca114a11bc8cd03e208da1a3c03f26b508de46683470cf219c426281eb027e41d45b8823711f61b2c7e644c5919a07ac1a386791f2a0d1c26286670ce219e43ad8b4515162bc464181110e611e6e38889430d4e203a3adc4c50cce19e4338876516822bb416c8c7f0e63023400085af85d211d2262c671120611d21a3c03f22b62e3c68c8765068d12661ba90c900dd114e1a38b90824304840f343bf845600b486a845302a10eee2038d3b21e248021a3ca79071e3472119d08704650c4e3b28ace85b7177426242bfa45a01ba142cae1050a2e42155c2db14cd0a1608b8ca482f74994209403f8c7618e400388d5007e020400c80210e622384496919512b205ec0f588f50276044414283e106161b9477882150b5e26da142c07f0032020c01180811352245411f8f9d1f2237141dd840b1f4505ee31d803f0e62267a01fc8cd03d6456c466838711aa18ec01f817a8437066c0d5403f800e3e546fc803f05b2044499e403f9bf24c0c1fc8517000e3e541f5830b07c20c4c80b803f22a2086c42091c5101210ac21b84330f9e2d1c0de80871cb6211c1a3421b87c20c2c98183eb000e3e541fc85171bf20c4c01f9151027e405c30d83fd0c72085410d82850d620b0415582090f363ce2142d017000e3e5418b830b0542126423d853f0cee23ec36583bf1f923ed413f82850dba3ac415f80db1da500fe80b861b26060fe428b80071f2a18e401f8215044208b442090c5100e21bc4978e6a807f17340f99303007e19dc3ad8498807f174c80b80071f2a0fe428b831707d60c2c1f088fb007e0efc89f827f057e126c546858086271aac1898841042a0b24160808704fe06f43e48b50862720044048be10f9e2d440de827f010e24f2155c2c90582021c13f8b51103a208442e87cf037a276c76e8ad082f7456c1c388d5000e18ec15587931f2a0c4c0bd479391d21cdc40745178a2e30820bdcf9522ea) (q (ReplayFast.packedGroup 6 0x131c26584cf20a64c6482840dd81d6415482c80dd0c16415a06ed05901ba3d6407185cd0b12414a2e6c0e31dce00c407590550a0215bc4d580eb20aa030c26384cf0f8a4142220c64d088116c63c28b208b4b03747ac459d898e132c87790528b133b9c01880eb20aa140458e856f81d6415482b848301c63b9a2b6c441208915a60d490108acb3dac04982a1054a40b44eb90448887124c88944278d7e0a0207cc1d504fe03e21c1c91b144e2ac40888b5686ff02e41f081ed24850d4e24189aa844f2cc41c140b9849a1abc38187450e861be438087050e9619c411786cb06fe1b4404493430172135427e82c9060e20b413c827703ee1e7c98b879d0f661e643d580d306a6358a09bc5db026e089a1c9cd210eca34921bfc7110ca21d1c386437192920f445b8434f882e1334299878d0121058e23d81531ed211d4999802902c6149a19ec03f22023462127cbed07a22f6a11bc1ef0679084e33c806d227901c610e80708423171c2fa406d800e1d0c0f8821100de093c1fe83a103de07ac2e6834f0c4e1a9c33d867100da28341098e79046d0d3e003874303e20844037824f07fa07cc065846f0742093c1fe81f10422001c3a1806f03e6032c75584650cfd0846127840b04220f84778421183de093c0f593730032001c0f8840b00460ff41d0803f047e08443a986a905aa0d3c1b8867d1d810dc604280830d4a0064010813b26e6031c05f80250726116c2a283711196110a1a7c0c707421b4c33b8393084d0846063808501063024108424f849e07c41d080070e8601bc010816106fe25d42c4424f83e607c42b48565069e45bc127851301950d3e1d081f10ad23aac0f9834f0ea61a9c15a830926ae1b0433f434f874207c42b48565069e104c289821c869f0e840f581f10ad2159400385cd027e3aac0f9803f0eae15b42b790dd21c2108487783b1241a1b242ce85b116e2407c1a7459d827e49dc4ee8fbe8adf1d5c2c886148adb0b848f186148ad3001c01183a126064dcc00c823f00423aac0f5803f0b9a232c09d88e51f420b544d445658e6e0e84755930303e607bc2b2870b0dee1c2419588ab0ea61a9c15a8309252e1a949ab8df50cfd15961d093030e6e3aac0f981ef06fa094c12787d3179e098413a93570cfd07be3a183291d8a001c1d081ef03d607c403787371f8d07be0f7913c84870fe41d0919521ea090a0bfc3f907ae0ca40bf8770877743441dd43ed87da06e405d8cdc87db06e43b681b907da1d9451a81f118a50fb601f838910f906e663481b91d390cfe141910d07dd06e66348f3d03e207ac55a80bb16b6456c5d88315037228c42b28865100220347cc923f0a2106e633c8c690e1e456c5d883ed17e60f5c3a285690ada06e419e87b70d66499a0dcc56d18c219e462a8c6922b62ec405d8b5b0ad22c6c10c83150e4a2ad40dc8911189e15bc619833f022207c4518433f8c36086419f8a6b100210ac79887728adf045c3dd833e8adb31a48ad8bb107da2fcc1eb856d03722c5c2ea8f3c83732ad42b48b1b18d2456c5d880bb16b60fb45f983d707d619e462a8c27011a15bc5188389022206e48e6924e8adf31a40f88f3c8adb31a43b381eb189d15a61f58b6c87b71abc31383db02a1159601f8389176114fe141895107dd14466218765187d13de6f088a70e263bfc2af841f00a228cc7c5439380320e4a18fc31f19c21692235c76714110e76235839c898b03748c844a3859e3d5a24cc6530e450ea602b83a888a701fc04284f68883080c003823e87e31ae45f843df8a9e1b3a0f6c71103d903b61f080ed05910f061d088de86f7163c2c5820486eb197c743437389fe132444b434d82f2306217ac67124f50b6e4178926853b135c645420198aa1d9462c414d803605320f6c6ad219505ae525859b14b1054e23b847501864e22066d0bb1f5d01be093867b074200fc0378201019a07ac0b540cd87420804093806f02a61c44251829d0ba607b40f380cd01ce113c4d08a06853b193470140cd8e220e8413e81e70d5a37644f480cc8403490c093416b827e15b2037c3a1024e05ac01f867900de41d40f5813f16e23efa037c3a1024e1c440a984a302d601bc2e981f3015105ae33c83a1007e0d34100406f8742049c0a982f50cf2174c1b984410ce207ac0378225046a1914325864d04de051424c829d06e901be1d0867103d619e42e987110946110413e830902d601bc94c83c080df189c353806f12aa4caa0b5c5d30e22128c3ee8649081d054e093867b02d6049c33c871102a641d409f887306f6097416d81e686f70e840f58679007e08020a9c12706f60eec0a9437b824e0bd40f5812706f605aa1e0c14506e90dee1d082f50ba60dcc3cd87d30cf2094c12e814506f61154324864309320dd21bdc15106e90bd633c83a1007e0d341dd819907bd05ae093867b024e19e41d0803f02d641d47df82f522aa169a17ac67920ea0e8401f8b7103d61312126c30b045e3c4a0f6cf6303cd05ae093825302d60f0423a416b8cf20e8401f834d077608040a9c25d03cd049e093824d07e2054c24b81ec82a707b4093824d02d6054c2058127049a0e8401f81eb0aca15a412683a103da19f4093816b02a607ac2b2803f07fa14fc7de8fbf1f5e1b7491c4153874219f40f5837b2616114c2888153007e0d447d38fb71f2e) (ReplayFast.packedGroup 6 0x1efa0bed05320b2311487a92ec82e3415c01d90550906002c001859120b2182c0c08a2a82df03d4094caff2021002e82b803b20aa002c24790510006125c7738c570f162124081837320a64c24877865f098e416c28188968207182c82c85190bfd002e01d8c0708f641542b380030186125c2478ee720a2494c01b8c5721de126c3c190531d9220ac00540eb89e60fdc8ed40e78f7e414a01ecc570992105c75487828077030c01d8b3701ce41440759053082e00ec2b38003018611ec081812b093600f2081c0e701d6414c081847b20a2105c2b380031106074c01ecf59007a133421c88390f162d7424a8ee68207000c3008a5120b103ae01d90ee81cf00ec0618a4281bb445c773403b8186143401d84470a9100ee20388a10aba4e12005c4170871000e0059055000600ec28690d28077001c712800b20aa039c773817d20ae05e47d386cd0ef2000c0b480fb01ba072c71190ed020606c401d861120b240440758f590062033c8968ce320a20d3c829829d0bf1040e309861119c21394286891681bb02ec674403b837e05fc0d6400381ce3b9c0be905702f23e9c3bc80fb0016415406180030a6e037401d8081037e0ffc0d6403b8076412c0738ee702fa002c82a80030a6e030c06e8e45208a0b3430890590c12415c0bc8fa70d9a160c3bc80eb1eb2033c02d81691c463894808886320a613d41d840dd80164154001861120b214e4304803b2096039c773817d20ae05e47d386cd0b0603ec0758f59019e016c0b4904f11a60b4406e4003818605a4005905501d63d640738ee702fa415c0bc8fa70076412c366877901f607d40d881bf2022040c8278129000614348228547253e301c82d8e51048240b2081c0e71dce415c0bc8fa7018605a40be81f5037e40440e681b10d9a1de439b80fb01d63d6401880cf001641547118e2507fa0dbc20291e320a6438482c8859069e4144272805519c6222c327834a8077002c82a80c3007614e429b92a10816002c82a861120b218240738ee702fa415c0bc8fa70d9a160c07d80eb1eb2033c02d8169209e234c62580dd81ba43bc808886320a500ee0738ee702fa415c0bc8fa70d9a1de407d80eb1eb2033c005905502d2030c0fa840b036206fc8278129202214349508547208a301c01d8e51205901be003806f02c9039e005905502d2096c081861302e2039c2c08047000e057a073c00b20aa127c0b89057001641540b480c301ce01d47d3801b000e05bc1c18fd70b7e05847558b7082e3002c82a816904b6414408181c51f4e2b240ea80c31cea40b482b816f1fae01d400d81611d5614342b580eb1eb2388c7128279063a412c47b82a902e22c620eac00b093e41520e2c00b20aa05a40e24103801641540b481031f4e071624f80e682bf04fc09d81010af1040e82b800b20aa05a412d90510186043c0b7856b1fae43fc77f81030bba0714808815f20a6127c476415fa0ae03ac7ac8169099a31bc63885c707b241640a0d1070e81040e0b4810f20ae05bc7eb90ff0186386c07581d502064a4c0bf8f3281d703ac0e48fa7001641540b4905702f23b9c24f89a081d7002c82a8169018603ac77381f520ae05f40bc8fa7096614e40a040eb801641540b489a1008a036c003853920ae1a1409f90ff1f4e05bc7eb400b801605a49b280ea828301340e480bb224d03ae00580eb1f4e460c02681c909663b9c0af81690186050487d86eb03e9057e0058e231c4a057c259918309da13bc88e414182fa3b9a005c00b028241440b480c302fa1f54773400b8282414400586cd044d0bb606187d482bf11047d3400b828241440b480c30016057c8d5801b1f4e415c0bc85e91dcd002e0a090510016089e7d3816901861f54075c4411dcd002e15f82ed028241447ac8169018601543ea8419044e0204041808520224114829800b036204ec205832111a5002e7738031001603aa113c0550816089a176c14120a205a406187d505d90bfe2de839685db050482882ed000e3d6406981691c463894773827d00623d2402b864d0f0617ac82b817d02f23e9c3668779224e374439b81b1259e226a176c16901861f5414ccee70407120c82b41419eb2034c0b480c3099e050423d847f1dce09cc03a8279205a007c82582a901263ecc3ca905b0efa0b4c17f41419eb2133c01e842b0a3e17ec101829905da021482984f3082e10e40038567004200640b48921028204547d342ed9dce133c01e80d30bae042c4d5878b10923cba14cc5fb1dce3d6441c856e840717ec773904b1eb216c42678791108621544448093032e0a84152902d20b6411410189d705da0a6482986810bc917ee7ac85fb003e012481684cf092e09e482580930f2e21240cb8fb320b517ee0b480c323f5175e281850120b635c482c45cd899e1e8a2d2c007027d162600381408adf1e2c590444182f2415a06ed05701ba05f2075c35520b503760b4817925263e9c1948d6e818716940718ee720ae03742e6844120a2162405f80c301824adc82580e31dce415c2b780eb20aa2d747b587810f160a8415482a5105e21248169045118636ac82d86810d322dac82944418b1202fc06180c1256e412c0718ee70ade175c7b582a105520a94816904500ae11022fac4ff20a5175e06e80e31dce415c2e6c16902fa05e47d385911e3d162606e80eb20aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3e9c82b89710f221ea4069856b161e004c2e6414180163e9c01c800302634e7401d4129830e0bb2080cee7205a000c7f2904a81d743bc23d87bf08c2106c00584d509ba05bc6ef804b1e89039e03b800b1f4e000c06180f103be38dc1658b7680df01bc20c80e70096124422e86711ed1039e064806e81bb131c265845900a23d62064c419091e11c428c905909fa1efc8298f6920aa3b9c06b800b1f4e00cc30480030186388c712905709060194288878b0b0a21247eb86630cb614ac76384c7099607946ca8f588153315c942837280df002c7d3905120aa415c23e856b0c12000c0378ee718ae1e1c41990e70b8901be05481e5092e01bc7eb905120aa415c23e800b1f4e15ac3df8c2d20a6161426490591846183c07540a9a0a2415482b847d00163e9c2b58003092e289a037c00b1f4e414482b856b00063894054818711b201ba054d05120aa415c23e800b1f4e15ac30480031dce315c073878b10920dcc82986772611020682b847d00163e9c2b58003036207940b08a2701de2c3c26080808017002c0b880a920a204047eb80dd20aa03240da8ff51dce053c7ac804d21f50376286849301ba02a40b881011fae002c2388ce1000e060409f40dd815205c400584231c060372080c0a920a2415c0058003025203f4808814302023b9c01b813120aa01a43c091d71c9205020b6c50d088504c60808ee7025203f480880a920a2000c7118e250306315c281878120b6475c335858301e90406094800b0152040470181308287040407f80290152414482b8e231c4a11ec23e81a6825302a4828905702e2002c094847d090241547738047000e050c2e98ce10af2157c9c24129815241440b8800b0186388c712812920b2184430790550192071c773814f03063d6428192070936416c0b682bd109a4e041d58892838f011c0c5817d800e04ea094caff2022415c0b8800b0c12000c2c28e490f72445442b87870b82159c09481710016000c0618e2516ba3d64903817d093504f609f813d00a61f020dacce10d9905f60b6935c825304a4773413182e204a60c585a481bb001c5e640a9815204c477340a982523d6406e841900aa05c40018e231c4a05f482a931521ca1ccc0548575036a131c90086230542226c29491110106083c01641b5891a1434061854482fb04a47ac859d029f000c82b848316ba1e2c42487830bd6033c00586090a56140c27f905b20a602142b285d7209504a682b817100062bd482a81311dce035c241812902f904c6248911681bb106482b81710016182400180c301de03ec07e8fd72022075c0da8f5909362bd482a8131038a053c3dc884901ba05f60b88af520aa030c24d90570016182406b848302f904c6001847b09223b9c06b8130836b106424780fb1fae03f480881d7020203fc07790570006388c71281c5029e44543c391171dce2d7424181a7a0aa1434889418382e2002c30480030192315c942889682ff120482b417d898e137c2fa852a82e307ac005416f853241520a0c61120b100ee5ae80cf1a69002e0058493007501a6773800300d1002e0059051091e00ea098c4c709be414c27f8baa825327e442a400b8252050482c905720aa002c7eb803b0006392488a80818f0e315c24b8ee68017002c0618181026207d40408ee68283415c82a803b0016000c0a08fd702de062c9a7867d036207240df82591eb240442c189711b1203d20b7c1411fae41540018ee718ae1e048eb8aff202203d42c1860082831644366413181f6011c0c185888193030c26384cf09363d62040c003036207244a08f58807700ec82890570102445c773848110bd02060a090591d56415c01d9051222e1b347738fd709021614288403b80aa002c7118e25135e106422c84c70076404404080a9004e03bc07f80fb1fae0324312903324c61cb46f090568193075c20c800308c211d4239927b14320e7c8298583019213f482c80f50b8e1ec48db92e7034e12c41dc829f121502a600392fc8103002c02a841908b226bc2ee844901520202096c90b145d02a60058055135e190c02a89af083211643568e231c4a498c331835508ea0c9c82d872f20ae08a447d4081801601544d7841908b200b488b808106aa416c816905703ee106426386391dce00d4054867105ea04b4230905920aa42dc305835281533b9c81684c70006412c602821f0f163d6442484e711864152040c41921a900ee0058055135e020407e8dc708321164356803b0bba071c3389374807701544d7841908b21ab40038e548017043c00185670076415482b800b01523f5c0b8817d1dce035c0b7841902fe28ac098812b16b22acc0e285c110d220cc8eb878701ea2d749968f4f036907162c1858508e2146482c417f82de10642bb8575007641540be8ee701ae415c00580a91fae05c400180c31c46389430590590a3249ec23891190b0605fc80880f5222a1e1c5ae932d1eb240b403f81c906f644c40fa417f80aa02040df80fd1fe605120b7c17d1dce00ec82a9057001602a47eb81710ace000c8288c570f02475c07381030b0605ba073c00318ae1e2c4248787106617041b9858301cd05f6005911682e3120c06e40a98016415c01d9055018605c423e848320a23b9c2ba8577030602a20b8d05700764154005911f20b2182c0018a2b0256060c0be8ee702e2) (ReplayFast.packedGroup 6 0x139c02880388083415c02084910832030c0258075030e3f5c0e2800b1f4e03c400a905300ba415427f807d00060d54139827920b640b482582d301b21b6c71b83bd03be07748229059209e14647224041892e002c7d3905100820054829841700ba415426490570ad611f421c8837098220c48eb800300c6289c611818709e63f5c0788b0d161e41640d8851916fa180a031d051002a414c02e905520ae11f400584c91bce4cc456481031849017624a850d0016017498a90e50096050c79f88db1165017682b849500163e9c00190510ad6018c02e8fd7030e43fc4d08ac91eb2274c87a81b320210176031905720a212542868e231c4a09cc816805d1eb2476c1f0860c80bb002c7d380f100ba00548298417008201f405280170f620202052c01520a6105c266800b1f4e15ac02080ab087603c40018217023a02943d240ab80163e9c41880a5a3ae0206586806f8fb64162031c06303ca1f7a031c00b1dfe3e9c82b90510ad6125400180c300ea289c00f8d470cea19c45268b890b421d9418f4045802a414c0058fa7000600cc06b80a900ca41443c588490a56131c2658a8d1eb100ee1e692868073143401c8b370146242492d403989d606746fd401580c63d6400a905109be43ba00ac0390362108428980152022029482c81db00163e9c07980631eb2415c001842b0ad62c3c77f87a50f5a475c0d78857161a06847eb84bd09b6415423e860b0b82160c2f78081193d00e60318f5900720114052905920ae002c7d380030186028c26d84df26624154828847d0c1615ac01d85c10b06161403790ff1fad00ee305850108fa011406180a3098e21ac42a852b01b233ac8254039814a41640318f59094200e401d40a5814a018c7ac80ab09c613847118e25223902ae0058fa700c63d6405284df20a2136c82a933109c6131c00a901101e6030c7118e250156107c05040ab80163e9c82b856b008211f4001801f008a013c773902d18ae1e0c41580b7087a268c10c89e31632064c33b8af2814b14540318f59018602ac96c80a4815702ac82880631eb2000c06182a1015a007c022804f245e3b9c816868105c20b2c146904503f60a243f3878518ae00ee01d9054815b14540318f590186028c0e8928b07d2388c92f40ab80c63d640618e231d464df49838d9507d2497a00ac0631eb2415c04280c301a6415405590590a2a032c3f582cb20a211f400a81b1035246bc00d80290212028c05091091b72131c1508bd305ca416c82585030db61ffa00ac0d320aa415c0318f590156416428a87eb20a211f40058fa70ad6010406180850196000c0568fd701e22c3c3d287ad0fc620e4877912b098e10e400a80db038246ba06dc68105960ee4149828b208902b60318f59038243d2055c0631eb2070405580631eb2128406990550072415c30585df00163e9c06d84df09c24144998856b0c2a2b02055c0631eb2128406990550072011482b860b0a0202140058fa70006030c0d880db098e137c82880410ad611f4055852b10aa477c41a886b161a10e421e85c51fae105404585131af22e5c5988fe88157034c82a905700c63d640d884a10072036c26f905108fa002c7d38041098e476c3058501032a000c05680ab01b2412c87a82b305723f5c822902d0b0a07ec28d854b128d00e677380d70071034e0318f5903824b6a031c4a101a6018c82c80c305c214547739057010a108407590112256438400981b1035246bc00d8293065d03ae067800b1f4e06cc2c9814101d64142069d05700163e9c00180c31c4610840a790510ad6034c24a90db21be43bc08085831fae046c8088981162a03d208dd12b0c5a02148f0811b0f960a4c8b640d3829e144c043905700163e9c7119055002606c40d9901121ea3f5c09480d320b243bc89581770c05034e06985010b0a039a094c1a9023711843df8085004e006c084857b225504060c3905700163e9c00180c31c4638943df846100ea39d42c6804b205a001c33886750afa41445c4856b144e27c4522847d0f5e086482a84d913c6277c87640639dce033c01c403b89b643ba01cd05720a6002c7d38ee70066000c01c90550906182c280806523921e2a01cd0571dce00e401d80c30bed00ee285800b1f4e00cc00180c31c46389426384db09ae135426c8f5920a21204032803b0f021e0c0d881b3104a475c2f59011161a2ddc7eb82cb081e10146bc904b209e0ee42b281e107e61d8482d40398c12415c0058fa71dce00cc00180630f0e20cc01c9051090215ac2e08583079500e606182f88027046c82581011dce004c01c8057000619340b7889505420a942b6411b84da00e601c810180163e9c08d80f11fae04a4009403980723b9c0018fac80730404773800b1f4e41540698039010e000c06185292542018c3c185eb1cb2144c829411b80163e9c01c80030026046c075817102623b9a0b8c0130236053e005804b09221efc23090ef1e7e050e33889ae8237415c009905501a6002c7d380390006414c26580910f221e5c3d488490236050c773814f0b5a14bc13c835520961b6c82d414f8026000c0058fa70072415482b90530996050c773804b0ace034c0488797109213fc043852b0c16416420c849124f6117422c86750d5a170c55b4143890600ea009d05520a2004c23e90568027415482880030016)) (q (ReplayFast.packedGroup 6 0x78c08981f101cd044e33a800d008a04240f1876715ca045c65540e781ce2b5a084c045001a1d0437f810f1bb619d433481eb047a04540ba40818eca2e4a022c10f0e821bf400686751ff6011468180658eda348a022c10f0e821bf400686751ff61d943b38d00801b0034087867d008a1d0437f8ddb0dfa19d47558065209101160878eab0cea1d0437e800d0cfa01148a480659ed215f2022c6790cfa1d0437f810f1bb61bf40f58ffb008a07c41738383129205bc3fa89dc808b043c3a086fd1ff607ac33c86ff1bb61c5c33a837903e20f944a48231139500360068045022e04540328eab15a6078c52e40658ace011408a8117001a1d0437f810f1bb619d4755867d0cf202040f180648103159c55c895b0509011600687410dfe043c6ed8eab16f619f433c8b5f12b62e42006c00d010207ac3a086ff021e376c33e8679008a044c0f88e6e808b2a7c54b8a9b08661fd2006c0450a9e02040f58567001a1d0437f810f1bb61c5c33a8315022e045433c81f113aa0f9430c88c6808b02040f58045022e3aac18940458e821bfc0878ddb1d560112040c7410dfe043c6ed8b8701023aac08b81150eca2b3c0f18a5881031d940408117022a042433e867903c606e456c885b15b904262b3867d021219e453685a10b0d02063a086ff021e376c5c3400d834e456c0da800d0102045c4fd40818366069c8ad8080836b06cc0f5914903d6078c00681a722b6045423541b38e821bf4087915b1ff6069c3b388ce801b456c3a086ff021e376c00681a78e821bfc0878ddb22b62d3437e8bef034e2aa408b8bc31ff6098a0d3c7410dfe043c6ed915b169a1bf450581e31e422f0a09ec1a703e204f20d3cbfb0b461d8c3b48d0c827b1da43b184f081e30f2407840dd87de037207ec0fd1ade06fc09e419d807a0e4a0cbcb0507a22c2a0c1c99712cd04de9bc813682ff288c3b28a1e8213042451a41719a76079a0b7c94908f610c42198257157604445b040d9871e03620afc50d0ff105661f486a0829f07bc3c9414d90260c3a08fc713023d050e1d2881080231b1c008411983f204620a0cce1115d04c601a8f17094504b6117824d03cd04a6117837f03cd04761d187f08237157446d8af903d6449c2cb41098eca06e2081c95b229104062ae86c481f30c5c10c8281100e200443f8be111ce1d7494a40f586160f841fc8c0c81e3301c14d40eb94ea16d465040e7822e452206ecc110eca303a06dc31506ba17ca06cc03f07122f4206bc3e124bd034e0039180819f411c8858928819317544b240c38896174c6f1805302bd02de5748ad5094a2af2056c35f150502ae3888844815302ec2e991731bb902960038f9481031d945df4069807e0f444fa406591de29e202ec05d17d9018e5b8910e80bb00fc25540458eca2de2020c22f07b500f601f83d0807317741f4809f01f23c9200ac02301060064042823f0d561a8a009c0d51c5200d447e400d8eca2d2a005c3e10ce5000e0068003091e4142001c00b1f4e415c2b5800300823b9c00a9053001a00cc23d803d09264152006c0411dce0034828817f002600348288041002a414c0058fa70006030c82b8de70ad6289c0c985950072131c2668f59008a132459b9054808b131c3a081e5186a131416a40398026000c005800d1bce3e9c82890570ad6289c020819302b20054829803920b2105c7738033087220c441c882f0f1614cc5ae90111f0a3d6201cc013001a41440208ee700163e9c00185910b16064c82b857d0ad612045134013808a415401c8013256a416201cc00d20a201040bf8ee68027002c7d380411dce00cc0348511002a414c2828039002611c4014800d20a2105c0018781105e12b429985ef202206a42f181e5146900e60229055002611c400f800d20a2005482980c31c46389426384cd00723d62022c01520a6003482880411dce000c23f8c5701521e04304882f0c02249c71d90588027003482880411dce005482980030a1a146482a905908fe315c05485110f02178416d400d801601047738e25083200342c193151ed211c482a84fd0a32416482b80c90906182c02281b100263d6433a84f6801b0034040806300ba415400a905306aa416c283841900823b9c00190570906019482c860b184a28ac022915701b9019602e905500823b9c82b8483001a02040318419002a414c0058003018616442c58193144a07d450580dc801b02040208ee700ba415406b801520a60d5482d85070832002c7d380330006030c2639057090601943c58849032e14ac825860b20b2164428c927b03264a84006812c8103017482a80411dce080c288406380ba0104064806300ba00540058fa711b602047ac9103002619240d881b3029a15a2040c00b11b6018c2ea8e231c4a014427789af083e38948e5806f87c20922031c06300ba0d5482d80410016032420c88db1d5611bc5208457073e079c47d406380ba41541aa905b08320054829800b08e22c0c46d8eab01ba290422b81e70c0a0c0463f405d818614342a28e251c46030c02e8f590a1a0054829835520b6141c0058fa7098e13940318fd7174641642a4860921da01bc80881c321e901be07981b30421018e7128e23018601747ac850d002a414c1aa905b0a0e01bc0208ee7019e002c7d380330006077c073928920221ec40d98ca280bb) (q (ReplayFast.packedGroup 6 0x1574389815d0156015407280b7083a116c0168ea11e4a038e00380ec816f44ac05b40b98e9215e205bc7ab1aea0222055d25307c2005425a80ab003a013418383f9188d02ae0ae817c801700941f086af017224fc31480ab045e0b1c05b815d231e038c02682770015038e05c822f0d5e0f8416380b702ba19646f340b7804a02e449f867b1e3902ae33d80b907c2092435780e300360f8411782c708aa009405c893f04662be42ae80ab027208e41d38015007e1764094854106d20664850909b016e0d240568117008e3a342408ef6822f00fc7de8111170d038e1f086af045e0b1c01280b9127e18a42ae80ab075a463a05cc749207a1c0411d80b9002a15742bc8445120219c43a4803f1a4e045c3d580e300e9045e044836722d103b6073813a818f18dc23c801d1189015e19c8e92804b0cac1948015004a015c1f0855d0d6202741b28053060d015e00f801907c215747ea87530bb60ea425d8de70fca155a012c32d06560c84012802d00ae236c11581eb05d1015e185870507c20e8438487370aba1c4c1bb8412804b020c499870507c244fc02b80c70a8e0474012811701da116c092c08500fe00fc1d08ec912d61da44b7411780fe020c185934681db123c4414057865a0c8446d81eb0cc1005602b832b065a03b400a8085084200b200ac01507c21c4c08b857724bd045e02b86ab0e121a7467081172406372a08bc0ed00ae0cb43558007002a1d0c6ac813a81db0054355805500a6013457c8117180e17640cf84fb096e03b208bc01500ae014c3558709009a3f8c08b90ef0d3a11a423288a4822f015c384801f21de1aac7d9869c802b015c00a87090aba0d9435590ef0d3a0d546f341138d3e2b2c35141038d561d0c6ac401580ae0cac19683e10d560054163802d0832040a072c9a101ca01d2081c05706560f843558015058e266a00ac0570e12001c00a8102821310fc6f34015a6e60052081c0570656266c02b832b065a236c38481030d563d94901869c8207015c196832b06521c2435583e10aba040c2ed933f1e663d9415b86a28207015c081836306de236c6e583e102f5040e2ae893481d70ce45c3405781d6236c39b855d0e7a03ac3a1893f0c66189c2ae8de70206015c24788e2820703ac6f3848f05ba0eb407586ab0e6e0f842ae8713058e143c128809500a222442bf40eb8e6e001c3a1893f0c6a18cc081830b07c215743898ef1174a143c09a80ea8207057409280e70e6e0502075c6ab1de21d0c1748a3f1fee04ea073c48f01ce001c09f8577000e04fc1e086f081cf0e9415f80290036009c010873706da146497540cf810244f2051cdad1b5e1d62050c5810096219a040c3b5008901960508521014501160038065008a456c04087651699020602280cf010239ba067d15b1d5619d402280650cfa3374067876516f5033e0b4814b01cd019600380cf00ca011433a8eab22b62d2c737814b01d6039e2d48162819f001c040c1f1008a2e1a032c0451d56001c5bc4045801a07c4755806505e60204022800d03e24522022c04500ca19f40dc8679019e0c54006899903e20f72067c08100ca01143a086fb0cea3aac8ad8bef178e2efc33e867903722f6c0678727176a2f9c2308e870291020607380650e821bf433a8eab010203ae33e81b88103380c300825f114211ec084854108c202041228f0e81030204240847d1e15020685884831e05003607383330e821bf433a8eab0cfa00342be89c50b5d0036032867d037219e40738333001a3aac8ad81031146020492681eb027e03ac7dc838902d503ae0dc80eb0b4210cc2d483368207019433e81b90cf2039c199800d22b6040c0f5813f1f7e3f1408985a107122f6a081c0650cfa003433a8eab0205044e7df8fc50b4210cc1c48bbe82070ccc12f86011f9644b423a4081978e283c2cf8bbe80cb039c02287410dfa3aac8ad80650eca2f2c33c8bdf010219f45d9408181022f64701895b178502062428bb912b622845e140658eda19f419980650eca02041f680450e821bf433a8eab0212040c0f881528207331c081867919fd02061f680450e821bec37e86751d56456c089816f0d761adc230847526660204014801f0b32059c1ab8527022e15f40c9924c82df11d49998081005216640b383571ffa402423e900680cb19d4755806502de05d49998e871d1a3bf4240909e82eb1d0437e80450cf2003438b8eab0402144430c8765062a05d20b7c06522b619d43a08045062a0ccc00687170dfa3aac35a86bb0d6e0204001865502de14440bacc531c0630dc59e85f282df00343a086fb0dfa19d4755846108ea4ccc014801f1d12045e50e81e303e22f3468488f90d39020623a847700560c92032c7410dfa0034084811301020192089ceab06e9042688b857c810319e418a800d0676011435d8eab100e202c41d8081040214441ef8c368103011435d86b504f201847558081249a07c467f872122910206491848880cb445c7e14045808a19d40328080808b1d0437e80451c06039e33a8eab0cfa3da2022c67501ce32a407380450cea3aac8ad8ccf17c61dd40f88a7a81cf011433a8eab22b61d946688be519561dd40f88a7e8103340c3b28d00808b001c02240658ece0192022c6750101003600687410dfe043c6ed8675008a02060408b94808b0424022800d0cea) (ReplayFast.packedGroup 6 0x41c42c6802e812f1084083816c805f0214035870d0a1e18b434d802f08c2421423d8a3a812b177c282912b16a501f628490090a0a01f4800407f8cbe19fa03ed25700f101ee3368345162101e628090030a02429403c858d0b2a14047568505216a142485f806b00ba10a438640798a02141485a8509270e42fa03bd257214501761b181050ef5015e003800b024d01462d58056809b2bb457486b915e100e60878038808b2d8c550808d15f9003e00787630ed2270a007c08100fe23cc00789b5137a025c489804512ee017403c807700f606ec3e6865710fe406c156404580fe23cc04b8913001e26d40268095134e1c44028807900fa01dc03d85d30152250c495895726a6207c32b884b10fe011415790eb0d19025e04a89a700a2013403c807d07c2262c04b8877015617442e789770aa6177c2e980a912fa148c08d4097937a003c4da807d00f6227404b409580a2003c4da804d1b42227c44e8823012a244c05680ab12ae25dc3a2811e812b025402e400f80ba01fc479800f122601e403b807b0666134405a83d712ae1a2c40f88210cae212c3e787ed0376269c4bb804522fa054205ac00f122602d43a1807f11e6013403c807d00ee1d642e9898b10e225da05ac07700f61c543898711125625dc4d380ab0fe61fb2007c07f009a204c4bb80ab104202b44ab814d12da23cc03c807d00ee262c6ce88790fa206ec4958323001e185c3138215134e10dc26940ad87c201fc03c807700f60ee434583c3078a24ac1f5831b128a0e646a180b5028a104c15c82b11e8502ae03c807d10ee36744c540979ba6271a04ac07700f636fa03fc1eb00990176003892a809b02040264051800e1342026c9c70ece2672022c42b00fa01dc03d87ed134e467c227896c803f1c1c2b0855f003e03a40ac802c80770f447724019803233ba006c00d071200ea006c045007605a41c3800c808b00ec1c7803f00b900ee1c380450149009606e8b86802b19dc33e8015102644f200ac07f1bbe001c012804d089a014409d80ff001619f400a83d1089610ac60383e1007645e413f88fb012a21b49289016812b0f441c988851e6d00ee08783931e6e23ec80b8885111e21b440585bb0076145c7ca80ad094a03641f7407f8cfa174c89e40518cfa455200ac01500fe1aac6ac807f1026013421f8025180e002c2ae8051052203a438486fb07aa4a4c920405180fe204c026844b004a0aac026844b000e01fc409867d001615747728b8f17ba2b7c6738c1300a20e2494e407f809a112c33e8e71009a112c003844d004a0054005855d0e26236c2e9885103d604ec36a858f24c50146087811114162b7a026cce1019d00ee55e8b63147a21945db4025891e0edc670913c803f00ac3558635003d008e0418112803f0a3c089401580161d143a18c070e92220c4808089058611a493f86d080170054012800b003e008c01d8c07009a10fc02884c3011219dc2b1405180760054012800b003e008c02687370aba1c4c33b84be809b220c6f392530e9224fc234804c8077002c1d3867f003e08b401d83e1227e15740128713007638b439b801f040a002c1d38fd308b601442bf83c1147e081c05f85430249014601185db00a20f040be40518aba0094389803b1c5a002c22d8de6807700fc00f827304e21eaa011c00b004a0f846e58519004600ec23680510e8e100430192d7058a3f4c062839480a31574389866f105100ee6e585190e26349c23987491c29008e6e58519003e002c01280150e6e15743898c0708d2118c23c870108024a0c7ff84b30349007e0058025002a1cdc2ae8713003e01fc02884690076008c0a1834680ff01fc00f9157004a1cdc1f0855d0e26379c2bc812f0ea61d2416380df084a3a845d2405180fe007c6e58519001600941f0855d165a4c3c67e84191a3e2e94016927b0ea621ec0288f8712c20b2203fc01f02b6009439b855d180e1ac48978b3f08a202dc0c782670701008e011807f09720e44386404d800e1b5201dc48f1bcd007e00f8c070016009400a873707c21574389803b009a24fc04a8ddf0212282c3a980c6812b0054026801f004a00ec005893f0972359c36a8101041a494c24e830b080501366b3801f180e009400a873707c215743a387010e920b1c7ff85791faa24040768089012e0ff49b6403b8cee007e00f800b07c2157401d87490afe00fc3a3830b059226844fb87ab0812022201dc04d003e002c012873707c215743898e2d00761d4c358857f08b6014418580f505c60ff4091403b87c200ec18582c080770f84163804d004a24fc32e855d0e262afc00f801500763c5404a82b3060e0fe439b8b06812b0f84012801f11b6005439b82c90136025435e838525be0df201dc73702ba043401d8384803f0134005801f0d62157401287470e2638b47e983a72279013600583a70cfd007e0058025002a1cdc1f0855d0e260b1c05580b9003a007c02682c9060e0e448f786370cde11bc1c2830d07fd02e607380b9022e009449f8015001618dc2ae87132221045e0558025017224fc07386311c69039e01280b90e6e1c4c21240b981560f8407280b70aba02e205bc3e1058e002c012855d126a10642ef851924f6116c05b8401250623c416082eb072a180a05bc55d0e2624fc317883d01cd02ae1f082c70016009400a8737007e)))) (q (q (ReplayFast.packedGroup 6 0x4d843ec85eb1d361c443898457098e024c5628d92802f00040388e631a924d643878035006e005c0218e57031a4c4473381eb018d010e0678017806e00040388e631a92003c70f9359006a005c3c091d70e261c54021838704fa014c8058e0701f6379440c8dc880871c4c38a813f00e2063472b403780e236a44dd8e66806b005c3c185eb00e200d46d481791ccd00d60b480710e221c4c38a912d027e06c401a8d7f006225c40488e5d098e117a01ac1690e261c5400ec1c9027d005e03887110e261c540858e5d002e3584590806724b238146bf803302d200346d48e5700f644b409f809f08bd005e03884831ccd004e007800100e2356c7178e631c264d6414b9360801f19940008035001e01c473193590e221c3c33f826504ba11ec73b8e131ac200fc3c490c30efa390c725400f84ca09740388001006a4d6433287110e1e19fc23d80372186003c00e8e571c12390400b80131d061a04365401d80e21d443a682c10e1e01a40f891a30e1e1c440cb871507a20362007c07104ba199401a800126b200dc861800f00e21d443a6866521860b043f08413003a092c4bc8094806f1c44387867f08f601c401f8e571c1200dc15082a31c821f4c0f7855a806f35843c4877d00e2395c18280710dba395a01ac0011ab601c46a486650de61d443a6826504ba353469e803f2186351416082a3006a359417880ae806b1c4438786db168200f459a4017806a1c3c38a86db1d260b4c3888eb125a208643c58d1910921dac298400f80e201ac6bf8d73054635ea000c493001e037403887110e1e19fc32980011a9234f400b8d550a1a197c3328d651a824d8439187d91a5e4b9c0708fa90a8a355c26380b11c8a351200bcd3d1abe01c46a4874f0e221d44389874d08ae139c26387b5059234bc05f80930a6a14f43c891a101964d841778d408003037406280011c2e120470780e300aa0342000c7110e1e01c433f86530cca197c0078017006e038c5628055137600046d44037818a003c388870f0cfe194c32f8665002e1204379874d01da38ac01b93611f5246fc34e8781012d005e28680711cce3ae471981190e461f646c992e701c23ea456285451d4a3a6c26380b11c8a393a007c0dd0e221c4c24980c5001e34f470b84811c1e10644b180d0801f010c3888493018a199432f850d0ca61c4c00780170a8a115c07080e901db01c46a484811cb9005e06280430ca601c43888713002e35247368e1f09022b0c72e91bf09ce10644b187811afe0d346d44017898e010c06286530e9e1c44389874d002e13e423689bb0002258c074c037090235043918d2e8003368c3918000806f38ac3918d8a802f01c406e82bb018a3ea45628037002e38ac2408d40802f1d34379869d0ca61bdc389871500be07e49af87d9237e4b9c4158781012e35546a88d651aae105c2838017095e03bc07485b3087626ec1e88d330c7e48f2074c70f0e26088c2b585b50b3634cc1358cb9030a34da04bc70f0e2612046028e9f0b7e16d41118cae801f01c402184930cbe19943298d5f1cce3a3c75c8e3301aa0b4456187232342466c6c98fa91d4a141c04b800f1d6a375c2c892b4817f031438980bf1361010e3878711092619fa01bc0371aaa010c69e40dd84e2037403484930a1a039e0f890d281c71c44389848d135d037606e8e7301bf1c4c52040dd81ba353424980c5090239ea06ed36300d103661c58af6806f00dc01a8e0e81a711f46af40cf83c601a2038d36300d201c4387871304f209dc6a68e7b019e0d0c3b49310819f1d3c3a8874d02e605e46e686cd014501a638a800d0e221c3c034931080e31bbc37b80cf00e2102c6c24071819e094c03840cf80e211bc37b8751019e0872068c9bb1b3d031e389870f0b7a1d941ce40718e1e1c4413b867f0e9e1d4438987150612031c0388069009e04fc36c8cdf03d101c638787110612098413b826d0cfe1bdc41480d108ca01c2068c6f70ea2033e8178268818f1c3c136827706120c2c50d87110e1e19fc3a787510e261d3438a9311001a38244d480cf014604fc0f491970e2a1c3c389871113521d44988800d0e9e1d34051813f03d2031c10c91a2819f0034087804e818f1c4c38a870f262200343a787510e9a028c09f81e901a503160408b46810b034445640838106021468b40bf8b66452202ecf6100ba3af47b340b988563b22028c8030ed21cec02840b78d4e09b4328405180a23f7205ac76317fd02ce39d913d03e21da401f80b3228204f439f40b38ec61da454480b30b6e07ac65a88db15f2038c67040b3807e1d8c3b48a890e7e001c7ee80b3196a236c57c8ce103d603b2059c1150dc502b600b83c6801f003c3eb40ab801e4a32054c00f0edd025e0078992802f003c00b404f809e39ea04ac2552186082c7e8407d8eca01da03cc22f024101de67a80810ed233da035c06b054e0aa471e406b9c020a94702405d9ec21a541539036809f26ec6d6402f8a0a01e4017804f04ee01da027c06b0a0a0a8492b8ea5211e017403e8f81253e420c1519041009e4d140e784e90f1d01f615082a9054a41046d9908280bb141492b908f253e0a845e79083054a0a8c7c09041009e4d1435480070ae100be03e80790a0a142405985df16a63ae404a802f0a120624856402fa15a01ac02e80970ef617c40b0835106d6) (ReplayFast.packedGroup 6 0x1d8c60d401b80b61a441e880b31176200c01f86b10036043c0238f4107de0854010802907d204ac0724029810a0f4401f80b31176200c348801b021e0fbc010800b027a3d0410a806100b6031419988bf107600a4215848680532d9c2ec804700520e942bc8267136500a6481804880430f4405988bb0eee016c06280050aaa02d200dc08500b600fc35886390056009c00d80290042117401689a11e5a01d48bf80c1053e4d1a016c02107a2016c042802b005200fc31c801b08ba0ebc01640498d6203944d0875722fd00b61d2815704ce25748d788dc804300ac01080270bb20282015c06100b603141e880b3117e20ec01f8639009210ac025802d00561174005813d090d00b61e880b31176221c49c877700b603140028555010a00fc8cc80b3117e20ec358800b0bb2261c09e802d0916147c229404987a202cc45d877700b603140028555010a1a444018887007e1ac402f8215009208844cb828101122ff202fc03f011e027c0d683d106a202cc45d88030d22016c062808513420e9413c80650412000c0ff8093027a017c19d83190121017e1d28003018a0d4484e902101e6017a049c209074a050c2f34091a13a017e02f842d086a02b4167908880cb00fc04c809f013a0192047c03f0d62448a044c5d9242e09ba041c3ef021e023c04187070111023e8628089930e17641b28ffb1ede00b48d781a2810b1d0c03fc03f00a61b6203ec30b07c203d4361405b8e76286c01f807d00d2016a03ec69107a202cc45d8803007e1b6403e83ef0ed21d8c0078c1e80fb00dc34883330b4d00fe01f916a80f707c40a7403f87a200fc05988bb0efe1a4203bc71d05bd01ce376818280e3001c5c8406b885e0312034c06b0e8e0f8c18582c124460b2404d874300d209ec20982eb05fa1b440c886ca80d709cc034c06906160f8c4e040698e861024895808880a71ac42ea805280cf08641a0403985020fbc10a803880030004099405b800223da029c0012239013e00089428087000420740378cfa00dc89e403b8002035a01bc0f1088e44f489a8155039205da018cc21173e34745a2853b1a55004e36c81f100264dc401a402f845e00d2009c73b227a000401a802f044a08bc11a839b0d1e00c4003873b0ba6192c326864504e219c44a18ce10f561ce41b08012806b1a3c01781710062001c062873b0b7218aa018c0070ec61a0a017c03107a2031401785bf264d00be01d83d1017600c4296802f0ec62f7c53c871f0e7e22ec401886503d62b82019c763182900c60f8803a805f02ec1e8919c803b14940624017843220fa009d31d04dd003e00080c8800b01f40408cf30ec601da000c001092e004c000800f000a1bbc38787130dea07c40c392411bc1003e0008069222e013a002c001000a09ec73d818700d100160028dd700e2399c0078eb9003a000438886f70e1e19fc13d826704e6214c28c86531cf638cc00b835701ce093c36d8eac800b000413d807300090076000827b000a0004139802f003a385a017c18b00010076000826704f6375c75a8e7b1b7638cc1ab81df050d005e000807100d226847048e5700061c8c6c1401384f60002007c00f0e221c3c03f400f892e0002002c0691cf5000600e83b3003a00dc01a8017001e00043898715000a38bc0098db7027e00c40d881c91c2622d46c74013802e000400780051c5e0b3c00e838700e200dc9ac80350e221c3c38987150066019c3c0878904e206bc8df877d1c26004c09883510e520dc420481b105f602147458d8f1afa0d640e08df301e6076405480ab034226ec31084a7005e156443a403180e24d6438887130e2a04fc03d81b103920a840188d8e800b005c36e8004803b00140388001006e4d6401a80c5002e003c33b936300d239dc00186db059e3a0c03480710e9e1d443a6841317d639fc280801d0f021fdc590806705f6360c01982a12306028a00ec06900b61c4c4648de901fa013a002c071000200dc9ac8035002e003c388870f00860e841d98409049e01ac15080051c4e0b4418187fb0f0a2c840338033003900163888715059e0c0c3fd8785234235845908067000a00cc0298d9f1b620f9c1ad877b1b3101ae0389359060a1fec3c291a11ac22c8403380050066007402982711b3d014e3898715027e1de40e48d6d028e361a00ec7130e2a35dc00e8da2806300c47238b20808701c40008037006a031400b800f04fa085433b807126b203143a787510e9a1c540218003059e0c0c3fd87851642019c92c8d83006605a404780a280871c3c38a8e930e221c4c01f8069067a093c1e881e3033a0c5480c8904806f003c38886ef0dee1c3c6a08037008634cc035818d0302353469b838100a501ae01b80431a661c4c38a813f0e1e357c0f582fe80ab2a2408a8cb480a70d5c12740439376357a01bc001002e1b746ad4035802e003c388870f08f600d46a080371aaa010c69e867f0ca61c8c5628d2e808711ec3888713006a00dc6aa841923a100de000803501a6356a01ac001006a00dc74c8eac806f00d423d87110e26115c000800f1c5e005c3a7874d08322b148e893751b1e1264709403588f6005c00787110e2611fc01a8e2b08ae2b145208355098e35dc6fe8e3905a61b6c6984035890611fc01a80df1d3500d600b848308f61c44387867f1c2e194c241847f08f6)) (q (ReplayFast.packedGroup 6 0x451c0de40179d2601147b386dd1ee9004600380811f2a0204185801705ee01940068015004e0c542f98801101a0d44008827701020194006802f0eca26fc10e85fd0a3a01240b2814b1f321d747f7402f802209dc184808100ca00344e4803301ee08742fe851d02ca015c36b4027a2ee006c7c9806d00b6405c21386710432000a008c27701020c2c0088017000e01940068015004e1ccc08d81eb0816199c09f80631f823edc8bb82470ebe0234017403180ea01ac2b94027802200c44b4803104ee263c013403181023a4410e8467002d00a6123929d00b5009e0408007002a07ac032800d027e41d47df401d8ce20072008c40b0baa0c240408e9100222cac30a4011802e001c0408e91043a00442ea830906220c2c07b851503d601940068d9b0eaa1ab400e8b990352009c1989213079d007600180311f2a405c8bb80f900b5005e00b8081003a174c01a803f0052014201fc08100ca003401f8043082242a433d82790c923bf403b909e80870c44356815e807f02042e98065001a3a1402140358d9600a63a186a70085007600b801d0d4e189c039867b064d00760408065001a1b2c0288e850102014480b8061002e007c032800d006a007200dc01b0eca00a201ad0170c3e0c2c01a401d8c3e007c18582f7010201940068015115245dc29f805b07ae07b401f87650dbe00bc33d801c807f0c2c04091770622001c0f5803f048e029c0468062806b200c44c8689006a00541f7830b0eca016c2f9803d003500d600a804b0be600f4014401f8102029200bc08100c2001c0018f950616001c0408065001a005400b801f100e019c8bb401f90de38343b28058802f005c01a401583d6001c0f8808100aa01943b2801f0222005203cc21922ed01de23f80c480eb16d406240738c4e02da010c317062a0082038c2190f76019a034c61b1119000e001935a8063000c018404580060112026c00300990196001931080c7000c031406180060e4a02fc003077d016e001851680b3000c5c2405780060a5202ac00305b1014600188fa8097000c93740498006335a023c003176d00fe0018c7e8073000c576403580062d12019c0031a5900be0018c82805b000c66d402980062fc2012c00317ed008e0018c1c8043000c5d4401f80062e7a00dc00317d900560018af08027000c5f483f117d9002e6f78003806a000c01c8015025a002c33d8012802b000c01a80150486004a005c1eb046d000e36c80350036000c1dd8fa480070084062801f074207ac03680b31176200c1a8800b000e18ec16a8667042a3b440f880290b7e3ddc83e827304ba09b477c80031eda422406a80bd03f900860f581f1006a00dc16a80070036030c7d2401f806a004c00ac67b0071002e00d873b001600b400a81eb1ce1005600580350026005438c8023000e18ec16a8215027a1cfc02888ba80170f8418580b3074222ec40d800b003e0854010803f004a0b5435884a90d8609fc104838d07d62d440194025803e08540178025006900fe00581e3116e1aac010801f042a002c05988bb100600d431d82d5006e01640418032804300bc010401f805e02cc45d88030c76006c0198281003d00ce017801b0065002e01780350016006c09e89ad074200d400580070c7639f4093402f874200d433d80790d5e08bc4998213005d00d601a8129007100d636c8763007e439c01c86910c761da401e803517de44ec10a8046807f1da401c803f006a085487386910c7644ec5f78047a35a202c46087c30e7d00fe87386910c7602cc45d88030ed2307c95683ef15de079402a40358cf600d201ec3a100f500e600d8fa4805f082479c402d8cf600ba015c5d5009d00a631d817f050239ba011c0370025008600d801f8ec601c200dc03d000e0f4405988bb110e006c00f82d5042a18f43748803004200fc011881301d5008e1e880b31176221c00d801f05aa0854014401f87a202cc45d8887004200ac00d803f07d2176c00f802d0c8210ac09b81831e82043c90c8022805b00fc01083d10c720854012402380420f4405988bb110e1904215920507a200ac3818021007e18e402b401f8abe1c1c3558023003d00ae010801b007e18e401582d5004a0f42015c215005600fc0108103042a008404580b31176221c320842b1c06022c05988bb110e18f43748803000e03aa015c00707a202cc45d88870053200c0394025861601a437281e300ad00861e890e7016622ec443801b0e76008438d821522aa0b52010ce5f0037006c3a2807e8037021434883d1016622ec3fe881b100622e41a884c7007e001400d8039004201dc2a9861b0c3a1d8c575819b228a36d40d585d10bda078416b83f5095e4b9c41340218d220f4405988bb1006006c40d803f00720014010800b004a1d8c569402587a21a4405988bb1036066c0d583eb0ec61a441e880b31176200c1f78111007e002c52e9305007d00861e880b31176200c348801b07de206c01f80390eee016c06280050aaa273408887630736293a00dc69107a202cc45d8021021e3d0410a8085007e006c35883a100f900861e880b3117602144438021085624e40144021805600840428f8d0052186c1e8803f001600943b48c00804b1c0c2a6869106660f4405988bb100622e401f871d0ee60cd43b58053004900ae1e880b31176021444389970053) (q (ReplayFast.packedGroup 5 0x91a004c009010207ac1234009800e02047ca8065001a0054004800f003200cc171400f8be603d400d4009801e02040178813202e174c0038f9507c200240088065002a201c400880910fe20343e7802100b61d141248003000a12940188eb707d60fe4009895f062a005a010c8090f9e457c002400f810200d4017800701023e54032800d002a0fbc2f9833b001e00840128039074207cc029803725621eaa017c00701023e540f58065001a005409f802f006a0fbc2f9833b0072003e00780f5008d00e60038f95002a008401283a11b5e014a01ac8090f9e005402f800f000a457c02d402f810201940068015006a0b8c01c802f0067001c0198f948073001c7ca8801006500d60408065000e3e5400680150072200401a4039810201940038f95001a005401a802f805e001201ac5f3003500be43688090f9e457c02d8039000600bc01a403992660104338827f202e0144867403590122184206915080630f840de81b7010e06547cf8e4d07a6000c0349016801302040038f95010200d402f80050102019400680090742006c00a85f30102019401c800d00120e8400d8031202e12940f583e10bbe0054403880110fe45342e785cb032a1b9c75d868704fe013494e805b08120f4a018c00d002a204c00285f3101221848a885510062103433d8002807302040038f95010207ac00483a1006a006c016c01500ca003401c85f2802f003400b8f99005900e6404805f22ee3c64123403583d6020400483a10036001404080090742001c032800d002a00d40078f95003220241238cbd00b500d60038081000a01940068015006a00ac0148f94806b001c0408f9501021aa480b86ad00060194006831500f2241a017c55122a1005e00687651f2a036c024400980220204032800d03d6005c00482b500560294002801500510066010833a8013001c0088081002e002400c8f9480131754029803b25ba002200cc0170baa020400881eb00ca001c0068015005e00d41eb83fb03e6000430892dd00321ef201ac3eb00420cec4008be100b6091c10d8004805f0fac00a803d00da405c8bb833f00b5005e0f98081000e005c7ca401980ca00344df80190199005e0408065001a004400b81eb002a00bc307861100764b74368806f0066201c404886f0f9e017c01a81bd048d00d60438003202e019400689390d2602e2019c0150be6009c1fc801a805f0204032800d0022005c0f59177048e14640f580a7002a391402e8215068220243e78023805e06f200bc1eb000e00549818275056a029c308804f002e008c123802fa2ee023402f4027802a0fbc02d40239ece3dd436e80390046) (ReplayFast.packedGroup 3 0x81227a07c40408065001207ac0078001003e000c00890168007007c040800303d6003c0048065000a20243e7801500450016432801a800702040038f950012020403281eb0002405c00680150026006c8bb800f000a002c35680710005002e003800d00560072002c0150be6200480b80610c3e46ec40487cf100e21fc0288687000a3b0c2a885c900163d7c8a840138102000480b81eb001e00240328011801a00f48bb802700b620041418be11b6a066c0024001800e02047ca801103d60204032800d002a175400083d700520012008c06d0102006c040800903d600b400f400f8102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36721 : (runProg 6 (evenMask 217) (s36721,get4 s36721 0) p36721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h64 h79 h80 h84 h96 h99 h108 h109 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36721 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R Z7279 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4802,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5556 u120 120),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6354,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,Z7654,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z4898 u120 120),Z1025,Z1025⟩,⟨Z1833,(R (R Z5751 u120 120) u127 127),Z1833,Z1833⟩,⟨Z2719,Z6560,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z422 65),Z4216,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1206 u32 32),Z5212,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u7 Z1986 7),(R Z5844 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6858,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4623 u109 109),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1391,(R (R Z5394 u109 109) u120 120),Z1391,Z1391⟩,⟨(R Z2188 u108 108),Z6060,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3351,(R Z7023 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7358 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4824,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5586 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2521 57),Z6408,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z294,Z3821,Z7754,Z294⟩,⟨Z1076,Z4950,Z1076,Z1076⟩,⟨Z1871,(R Z5776 u120 120),Z1871,Z1871⟩,⟨Z2769,Z6628,Z2769,Z2769⟩⟩,⟨⟨Z470,Z4272,Z470,Z470⟩,⟨(R u121 Z1265 121),Z5264,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2031,(R Z5866 u120 120),Z2031,Z2031⟩,⟨(R u57 Z3029 57),Z6892,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,(R Z4672 u127 127),Z621,Z621⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5421,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2247,Z6116,Z2247,Z2247⟩,⟨Z3388,Z7085,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R Z7553 u108 108),(R u1 Z44 1)⟩,⟨Z917,(R Z4860 u109 109),Z917,Z917⟩,⟨Z1743,Z5678,Z1743,Z1743⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6454,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3864,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1124,Z5014,Z1124,Z1124⟩,⟨(R Z1921 u109 109),Z5798,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2848,Z6717,Z2848,Z2848⟩⟩,⟨⟨Z490,(R Z4359 u120 120),Z490,Z490⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5310 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2077 u120 120),Z5978,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6919,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4725 u120 120) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5471,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2264,Z6172,Z2264,Z2264⟩,⟨Z3445,Z7134,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z7604,Z141⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4879 u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1764,(R Z5702 u120 120),Z1764,Z1764⟩,⟨(R u116 Z2646 116),Z6512,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4044,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5046 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1959,(R (R Z5820 u109 109) u120 120),Z1959,Z1959⟩,⟨(R u57 Z2939 57),(R Z6775 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4523 u109 109),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1367,Z5363,Z1367,Z1367⟩,⟨(R u121 Z2119 121),(R Z6016 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,Z6972,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),Z4772,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5499,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2402,Z6244,Z2402,Z2402⟩,⟨Z3506,Z7229,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3569,(R Z7289 u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),Z4806,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5563 u109 109) u120 120),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2454,Z6362,Z2454,Z2454⟩⟩,⟨⟨Z259,Z3778,(R Z7693 u108 108),Z259⟩,⟨Z1046,(R (R Z4902 u120 120) u127 127),Z1046,Z1046⟩,⟨(R (R Z1843 u35 35) u52 52),Z5756,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6580,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4227,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5219 u120 120),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u7 Z1997 7),(R Z5849 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6874 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4636 u109 109),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1397,Z5401,Z1397,Z1397⟩,⟨Z2212,Z6068,Z2212,Z2212⟩,⟨Z3357,Z7043,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3609,Z7391,(R u65 Z32 65)⟩,⟨Z899,Z4840,Z899,Z899⟩,⟨(R u65 Z1704 65),Z5661,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6416,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z298,Z3827,Z7762,Z298⟩,⟨Z1088,(R Z4965 u127 127),Z1088,Z1088⟩,⟨Z1885,(R Z5780 u120 120),Z1885,Z1885⟩,⟨(R u126 Z2806 126),Z6664,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z478,(R Z4304 u120 120),Z478,Z478⟩,⟨(R u121 Z1274 121),Z5275,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2047,(R (R Z5870 u120 120) u127 127),Z2047,Z2047⟩,⟨(R u57 Z3033 57),(R Z6897 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4688,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5429,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2251,Z6126,Z2251,Z2251⟩,⟨Z3415,Z7107,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,Z7572,(R u65 Z64 65)⟩,⟨Z943,Z4864,Z943,Z943⟩,⟨Z1750,(R Z5685 u109 109),Z1750,Z1750⟩,⟨(R u116 Z2598 116),Z6472,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3881,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,Z5019,Z1128,Z1128⟩,⟨Z1925,(R Z5804 u120 120),Z1925,Z1925⟩,⟨Z2864,Z6725,Z2864,Z2864⟩⟩,⟨⟨Z499,Z4384,Z499,Z499⟩,⟨Z1337,Z5323,Z1337,Z1337⟩,⟨(R Z2081 u120 120),Z5986,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3198 126),Z6923,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4732 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1484,Z5479,Z1484,Z1484⟩,⟨Z2313,Z6190,Z2313,Z2313⟩,⟨Z3451,Z7166,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3725,Z7622,(R Z165 u20 20)⟩,⟨(R u84 Z1007 84),Z4884,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1799 99),(R (R Z5706 u120 120) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2655 99),(R Z6520 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4068,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1167 71),Z5052,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1965,(R Z5828 u109 109),Z1965,Z1965⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z546,(R Z4543 u120 120),Z546,Z546⟩,⟨Z1375,Z5375,Z1375,Z1375⟩,⟨Z2138,Z6030,Z2138,Z2138⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6983,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u80 Z799 80),Z4780,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u126 Z1546 126),Z5504,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2409,Z6254,Z2409,Z2409⟩,⟨Z3522,Z7252,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,Z7322,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4811,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5571 u127 127),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u80 Z2489 80),Z6380,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z269,Z3784,(R Z7729 u108 108),Z269⟩,⟨Z1058,Z4928,Z1058,Z1058⟩,⟨(R u99 Z1848 99),(R Z5760 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2752,(R Z6588 u108 108),Z2752,Z2752⟩⟩,⟨⟨Z452,(R Z4243 u120 120),Z452,Z452⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5224,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u71 Z2013 71),(R Z5854 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6880 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4648 u109 109) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5407 u127 127),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u99 Z2233 99),Z6084,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3375,Z7054,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7503,(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R Z4846 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,Z5668,Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z6432,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3837,Z7809,(R u7 Z305 7)⟩,⟨Z1103,Z4992,Z1103,Z1103⟩,⟨Z1895,(R Z5785 u127 127),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6680,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z482,(R Z4312 u127 127),Z482,Z482⟩,⟨(R u121 Z1280 121),Z5296,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,Z5956,Z2055,Z2055⟩,⟨(R u121 Z3048 121),Z6903,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,(R Z4711 u120 120),Z652,Z652⟩,⟨(R u84 Z1435 84),(R Z5451 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2255,Z6134,Z2255,Z2255⟩,⟨Z3424,Z7119,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,Z7589,(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z4868 u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1756,Z5691,Z1756,Z1756⟩,⟨Z2611,(R Z6480 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z337 7),Z3992,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5027,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5810 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6744 u108 108),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z517,Z4404,Z517,Z517⟩,⟨Z1341,(R Z5332 u109 109),Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z5994,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z6953,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z693 80),Z4739,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1496,(R Z5486 u109 109),Z1496,Z1496⟩,⟨(R (R Z2320 u46 46) u61 61),Z6200,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z7185,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3733,(R Z7629 u108 108),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4888 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5710,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6536,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4111 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5056 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1971,(R (R Z5834 u109 109) u127 127),Z1971,Z1971⟩,⟨(R u121 Z2950 121),Z6818,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z554,(R Z4551 u127 127),Z554,Z554⟩,⟨Z1381,Z5380,Z1381,Z1381⟩,⟨(R (R Z2161 u46 46) u58 58),Z6040,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,Z6993,Z3318,Z3318⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4789,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R Z1574 u32 32),(R Z5508 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2415,Z6272,Z2415,Z2415⟩,⟨Z3531,(R Z7261 u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7333,(R u65 Z20 65)⟩,⟨Z882,(R Z4818 u109 109),Z882,Z882⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5582,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2509 57),Z6392,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,Z3803,Z7742,Z289⟩,⟨Z1072,(R Z4944 u109 109),Z1072,Z1072⟩,⟨(R u116 Z1856 116),Z5770,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2761,Z6610,Z2761,Z2761⟩⟩,⟨⟨Z461,(R Z4251 u127 127),Z461,Z461⟩,⟨(R u57 Z1245 57),Z5248,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5860 u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3019 57),Z6888,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z606,(R Z4663 u120 120),Z606,Z606⟩,⟨(R u96 Z1421 96),(R Z5414 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2243,Z6102,Z2243,Z2243⟩,⟨Z3382,Z7059,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7513,(R u1 Z40 1)⟩,⟨Z908,Z4855,Z908,Z908⟩,⟨Z1734,(R Z5672 u109 109),Z1734,Z1734⟩,⟨Z2560,Z6446,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R Z7837 u108 108),(R u7 Z314 7)⟩,⟨Z1114,(R Z5001 u127 127),Z1114,Z1114⟩,⟨Z1903,(R Z5792 u109 109),Z1903,Z1903⟩,⟨Z2827,(R Z6698 u108 108),Z2827,Z2827⟩⟩,⟨⟨Z486,Z4344,Z486,Z486⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5304 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2067,Z5964,Z2067,Z2067⟩,⟨(R Z3069 u127 127),Z6911,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4719 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1447,(R Z5463 u127 127),Z1447,Z1447⟩,⟨Z2259,Z6152,Z2259,Z2259⟩,⟨Z3430,Z7129,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z87,Z3707,Z7594,Z87⟩,⟨(R u84 Z998 84),(R Z4873 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1760,(R Z5697 u127 127),Z1760,Z1760⟩,⟨(R (R Z2634 u35 35) u52 52),Z6496,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4012,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R Z5039 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1953,(R (R Z5815 u120 120) u127 127),Z1953,Z1953⟩,⟨(R u64 Z2887 64),(R Z6760 u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z523,Z4416,Z523,Z523⟩,⟨Z1352,Z5356,Z1352,Z1352⟩,⟨(R u57 Z2100 57),Z6008,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6961,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4748 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1533 126),(R Z5493 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2391 126),(R Z6220 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z7223 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3741,(R Z7639 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4893 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5731 u109 109) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6552,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4192,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1198,Z5203,Z1198,Z1198⟩,⟨Z1975,Z5839,Z1975,Z1975⟩,⟨(R u121 Z2954 121),(R Z6844 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z561,Z4596,Z561,Z561⟩,⟨Z1387,(R Z5387 u120 120),Z1387,Z1387⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3323,Z6998,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z4795,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1580 96),Z5542,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2426,Z6284,Z2426,Z2426⟩,⟨Z3546,Z7267,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R Z7283 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4803,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1634 96),(R Z5559 u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6356,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3763,(R Z7674 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z4899,Z1032,Z1032⟩,⟨Z1836,(R Z5752 u127 127),Z1836,Z1836⟩,⟨Z2735,Z6566,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z424 65),Z4220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5214 u109 109),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u7 Z1987 7),(R Z5846 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6860,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z574,(R Z4624 u109 109),Z574,Z574⟩,⟨Z1392,(R (R Z5396 u109 109) u127 127),Z1392,Z1392⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨Z3352,(R Z7027 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,Z7359,(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R Z4825 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5653,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2524 57),Z6410,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z295,Z3822,(R Z7755 u108 108),Z295⟩,⟨Z1077,(R Z4951 u127 127),Z1077,Z1077⟩,⟨Z1876,Z5777,Z1876,Z1876⟩,⟨Z2770,Z6656,Z2770,Z2770⟩⟩,⟨⟨Z472,Z4276,Z472,Z472⟩,⟨(R u121 Z1268 121),Z5266,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2041,(R (R Z5867 u120 120) u127 127),Z2041,Z2041⟩,⟨(R u57 Z3030 57),Z6893,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z623,(R Z4683 u120 120),Z623,Z623⟩,⟨(R u96 Z1427 96),(R Z5423 u109 109),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨Z3390,Z7086,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z7567,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z4861,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,(R Z5679 u127 127),Z1744,Z1744⟩,⟨(R u116 Z2589 116),Z6456,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1125,Z5015,Z1125,Z1125⟩,⟨(R Z1922 u109 109),(R Z5799 u120 120),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2850,Z6719,Z2850,Z2850⟩⟩,⟨⟨Z491,(R Z4360 u120 120),Z491,Z491⟩,⟨Z1322,(R (R Z5311 u120 120) u127 127),Z1322,Z1322⟩,⟨Z2078,Z5980,Z2078,Z2078⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6920,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4727 u120 120) u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5472 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2266,Z6180,Z2266,Z2266⟩,⟨Z3446,Z7136,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3715,Z7607,(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),(R Z4881 u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 Z1793 99),Z5703,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6514,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4048 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1161 71),(R Z5048 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1960,(R Z5821 u109 109),Z1960,Z1960⟩,⟨(R u57 Z2940 57),Z6794,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u67 67),Z4528,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1370,Z5371,Z1370,Z1370⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6973,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4774,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5500 u120 120),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2404,Z6248,Z2404,Z2404⟩,⟨Z3517,Z7232,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3570,Z7308,(R u1 Z11 1)⟩,⟨(R u65 Z851 65),Z4807,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5565 u109 109) u127 127),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2459,Z6364,Z2459,Z2459⟩⟩,⟨⟨Z261,Z3780,Z7694,Z261⟩,⟨Z1049,(R Z4903 u127 127),Z1049,Z1049⟩,⟨(R Z1844 u52 52),Z5757,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6582,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4228,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5220,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u71 Z2007 71),(R Z5850 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6875,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4643 u109 109),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1398,(R Z5402 u127 127),Z1398,Z1398⟩,⟨(R u99 Z2226 99),Z6070,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3359,Z7044,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3610,Z7489,(R u65 Z33 65)⟩,⟨(R u84 Z901 84),Z4842,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R Z5662 u127 127),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6418,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3830,(R Z7763 u108 108),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4969,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1888,(R Z5782 u127 127),Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z6672,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z479,Z4307,Z479,Z479⟩,⟨(R u121 Z1276 121),(R Z5285 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R Z5871 u127 127),Z2052,Z2052⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4691 u127 127),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u96 Z1432 96),(R Z5430 u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2252,Z6128,Z2252,Z2252⟩,⟨Z3417,Z7108,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7578,(R u65 Z65 65)⟩,⟨(R u84 Z944 84),(R Z4865 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1752,(R (R Z5686 u109 109) u127 127),Z1752,Z1752⟩,⟨(R u116 Z2599 116),Z6474,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z3976,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1129,(R Z5020 u127 127),Z1129,Z1129⟩,⟨Z1928,Z5805,Z1928,Z1928⟩,⟨(R (R Z2872 u120 120) u127 127),Z6726,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z503,Z4388,Z503,Z503⟩,⟨Z1338,(R Z5324 u120 120),Z1338,Z1338⟩,⟨(R Z2082 u120 120),Z5988,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3199 126),Z6926,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 Z690 80),Z4734,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1485,(R Z5480 u127 127),Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),Z6192,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,(R Z7167 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3727,(R Z7623 u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),Z4885,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1802 99),(R Z5707 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u99 Z2656 99),Z6524,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4083,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1169 71),(R Z5053 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1966,(R (R Z5829 u109 109) u120 120),Z1966,Z1966⟩,⟨(R u57 Z2947 57),Z6813,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z548,(R Z4544 u120 120),Z548,Z548⟩,⟨Z1377,Z5376,Z1377,Z1377⟩,⟨Z2151,Z6032,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6987,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4782,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1553,(R Z5505 u127 127),Z1553,Z1553⟩,⟨Z2411,Z6256,Z2411,Z2411⟩,⟨Z3524,(R Z7253 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3582,Z7329,(R u1 Z16 1)⟩,⟨Z859,(R Z4812 u127 127),Z859,Z859⟩,⟨(R (R u96 Z1654 96) u128 128),Z5575,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u80 Z2495 80),Z6382,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z270,Z3786,(R Z7737 u108 108),Z270⟩,⟨Z1064,(R Z4929 u109 109),Z1064,Z1064⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z5761 u109 109),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨Z2755,Z6592,Z2755,Z2755⟩⟩,⟨⟨Z453,Z4247,Z453,Z453⟩,⟨Z1235,(R Z5227 u109 109),Z1235,Z1235⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5855,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6884,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4651,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5409 u120 120),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2234,(R Z6086 u108 108),Z2234,Z2234⟩,⟨Z3376,Z7056,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7506,(R u1 Z37 1)⟩,⟨(R u84 Z905 84),Z4847,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1726,(R Z5669 u120 120),Z1726,Z1726⟩,⟨(R u121 Z2550 121),(R Z6434 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3840,(R Z7812 u108 108),(R u7 Z306 7)⟩,⟨Z1105,Z4995,Z1105,Z1105⟩,⟨Z1897,(R Z5786 u120 120),Z1897,Z1897⟩,⟨(R Z2821 u120 120),Z6688,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z483,Z4313,Z483,Z483⟩,⟨Z1288,(R Z5297 u127 127),Z1288,Z1288⟩,⟨Z2057,Z5958,Z2057,Z2057⟩,⟨(R u121 Z3058 121),Z6905,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,(R Z4712 u120 120),Z657,Z657⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5453 u127 127),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2256,Z6136,Z2256,Z2256⟩,⟨Z3425,Z7122,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3690,Z7591,(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z4869,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1757,(R Z5692 u127 127),Z1757,Z1757⟩,⟨Z2613,Z6484,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z3996,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5028 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5811 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6747,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z518,Z4408,Z518,Z518⟩,⟨Z1346,Z5336,Z1346,Z1346⟩,⟨(R u57 Z2095 57),Z5996,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),Z6954,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z696,Z4741,Z696,Z696⟩,⟨Z1497,(R (R Z5487 u109 109) u127 127),Z1497,Z1497⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,Z7203,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3735,Z7631,(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4889,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5715,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 Z2700 116),Z6538,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4115,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5193,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1972,(R (R Z5835 u109 109) u120 120),Z1972,Z1972⟩,⟨(R u121 Z2951 121),Z6831,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z555,Z4563,Z555,Z555⟩,⟨Z1384,(R Z5381 u127 127),Z1384,Z1384⟩,⟨(R (R Z2162 u46 46) u58 58),Z6046,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3319,Z6995,Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4791 u109 109),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R Z1577 u32 32),(R Z5529 u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2417,Z6274,Z2417,Z2417⟩,⟨Z3533,Z7262,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7334,(R u65 Z21 65)⟩,⟨Z884,Z4820,Z884,Z884⟩,⟨(R u65 Z1692 65),(R Z5583 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6400,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z290,Z3806,Z7743,Z290⟩,⟨Z1073,Z4946,Z1073,Z1073⟩,⟨Z1857,(R Z5771 u120 120),Z1857,Z1857⟩,⟨Z2764,(R Z6614 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z462,(R Z4252 u127 127),Z462,Z462⟩,⟨(R u57 Z1248 57),(R Z5255 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5861 u120 120) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,(R Z4664 u120 120),Z609,Z609⟩,⟨(R u84 Z1422 84),(R Z5415 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2244,Z6104,Z2244,Z2244⟩,⟨Z3384,Z7067,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7516,(R u1 Z41 1)⟩,⟨Z909,(R Z4856 u120 120),Z909,Z909⟩,⟨Z1737,Z5673,Z1737,Z1737⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6448,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3859,(R Z7839 u108 108),(R u7 Z315 7)⟩,⟨Z1119,Z5002,Z1119,Z1119⟩,⟨Z1909,(R (R Z5793 u109 109) u120 120),Z1909,Z1909⟩,⟨Z2830,(R Z6700 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z487,Z4348,Z487,Z487⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5306 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2069,Z5968,Z2069,Z2069⟩,⟨Z3071,Z6912,Z3071,Z3071⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4720 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,Z5464,Z1461,Z1461⟩,⟨Z2260,(R Z6154 u108 108),Z2260,Z2260⟩,⟨Z3439,Z7131,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,Z7596,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4874,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1761,Z5698,Z1761,Z1761⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6500,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4020 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5041 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,(R Z5816 u127 127),Z1954,Z1954⟩,⟨Z2888,Z6761,Z2888,Z2888⟩⟩,⟨⟨Z529,(R Z4420 u127 127),Z529,Z529⟩,⟨Z1358,(R Z5360 u120 120),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z3219 64),Z6968,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4749,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),(R Z5496 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2393 126),Z6224,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z7224,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3752,Z7643,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4895 u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6554 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4196,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5204,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1976,(R Z5840 u120 120),Z1976,Z1976⟩,⟨(R u121 Z2955 121),Z6845,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z562,Z4608,Z562,Z562⟩,⟨Z1388,(R Z5389 u127 127),Z1388,Z1388⟩,⟨(R Z2185 u108 108),Z6054,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3324,Z7000,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z817 1),(R Z4796 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1581 96),(R Z5543 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2427,Z6292,Z2427,Z2427⟩,⟨Z3547,(R Z7268 u108 108),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,Z7284,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4804,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5561 u109 109),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6358,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3775,(R Z7684 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z4900 u127 127),Z1038,Z1038⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5753 u109 109),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z2738,Z6568,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z427 65),(R Z4221 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5216,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u7 Z1992 7),(R Z5847 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6862,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z575,(R Z4633 u109 109),Z575,Z575⟩,⟨Z1393,Z5399,Z1393,Z1393⟩,⟨Z2196,Z6064,Z2196,Z2196⟩,⟨Z3353,Z7037,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3606,(R Z7366 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z4838,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5656,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2535 121),Z6412,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,Z3823,(R Z7759 u108 108),Z296⟩,⟨Z1079,(R Z4963 u120 120),Z1079,Z1079⟩,⟨Z1879,(R Z5778 u127 127),Z1879,Z1879⟩,⟨Z2771,(R Z6658 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z473,(R Z4284 u109 109),Z473,Z473⟩,⟨(R u121 Z1270 121),(R Z5267 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,(R Z5868 u127 127),Z2042,Z2042⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z624,(R Z4684 u120 120),Z624,Z624⟩,⟨(R u84 Z1428 84),Z5427,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2249,Z6120,Z2249,Z2249⟩,⟨Z3412,Z7095,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,Z7568,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4862,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,(R Z5680 u109 109),Z1746,Z1746⟩,⟨(R u116 Z2590 116),Z6460,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3868,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,Z5016,Z1126,Z1126⟩,⟨(R Z1923 u109 109),Z5800,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2851,Z6720,Z2851,Z2851⟩⟩,⟨⟨Z492,Z4363,Z492,Z492⟩,⟨Z1328,(R Z5312 u127 127),Z1328,Z1328⟩,⟨(R Z2079 u120 120),Z5982,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6921,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4728 u120 120) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5475,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2268,Z6184,Z2268,Z2268⟩,⟨Z3447,(R Z7148 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z163,Z3716,(R Z7608 u108 108),Z163⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4882 u109 109) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u99 Z1796 99),(R Z5704 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6516,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4056,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5050 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1962,(R (R Z5822 u109 109) u127 127),Z1962,Z1962⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4532,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1372,(R Z5372 u127 127),Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z6026,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6978 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u80 Z797 80),Z4775,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u126 Z1544 126),(R Z5502 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2405,Z6250,Z2405,Z2405⟩,⟨Z3519,Z7235,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7309,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4809,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5568,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u64 Z2462 64),Z6368,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z267,Z3782,Z7696,Z267⟩,⟨Z1053,Z4921,Z1053,Z1053⟩,⟨(R u99 Z1845 99),(R Z5758 u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6584,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4236,Z436,Z436⟩,⟨(R u84 Z1220 84),(R Z5221 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5851 u120 120) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2964 121),Z6877,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4644 u109 109),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1404,(R Z5405 u120 120),Z1404,Z1404⟩,⟨(R u99 Z2230 99),Z6080,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3372,Z7047,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3613,Z7491,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z902 84),Z4843,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1715,Z5663,Z1715,Z1715⟩,⟨(R u121 Z2544 121),Z6428,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3833,(R Z7765 u108 108),(R u7 Z303 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4970,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1893,(R Z5783 u120 120),Z1893,Z1893⟩,⟨(R u126 Z2815 126),(R Z6674 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z480,Z4308,Z480,Z480⟩,⟨(R u121 Z1277 121),(R Z5288 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2053,(R (R Z5872 u120 120) u127 127),Z2053,Z2053⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4692 u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u96 Z1433 96),Z5443,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2253,Z6130,Z2253,Z2253⟩,⟨Z3420,Z7109,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7585,(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z4866,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1753,Z5689,Z1753,Z1753⟩,⟨(R u116 Z2602 116),Z6476,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5024,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R Z5806 u127 127),Z1931,Z1931⟩,⟨(R (R Z2873 u120 120) u127 127),Z6731,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z514,(R Z4392 u109 109),Z514,Z514⟩,⟨Z1339,(R Z5326 u127 127),Z1339,Z1339⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6949,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z691 80),Z4735,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1487,(R Z5481 u109 109),Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z6194,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3455,(R Z7169 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3729,Z7624,(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4886 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u99 Z1805 99),Z5708,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2658 99),Z6530,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z370 71),Z4084,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z5054 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,(R (R Z5832 u109 109) u120 120),Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6814 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z549,Z4547,Z549,Z549⟩,⟨Z1378,Z5377,Z1378,Z1378⟩,⟨(R (R Z2157 u46 46) u58 58),Z6034,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6988 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z4785,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1566,(R Z5506 u120 120),Z1566,Z1566⟩,⟨Z2412,Z6260,Z2412,Z2412⟩,⟨Z3527,Z7254,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3583,Z7331,(R u1 Z17 1)⟩,⟨Z864,Z4816,Z864,Z864⟩,⟨Z1659,(R Z5576 u127 127),Z1659,Z1659⟩,⟨(R (R Z2501 u108 108) u128 128),Z6384,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨Z285,Z3789,Z7738,Z285⟩,⟨Z1070,Z4933,Z1070,Z1070⟩,⟨(R u99 Z1851 99),(R (R Z5767 u109 109) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2757,Z6600,Z2757,Z2757⟩⟩,⟨⟨Z456,Z4248,Z456,Z456⟩,⟨(R u57 Z1239 57),Z5231,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),Z5858,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6885,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,Z4659,Z599,Z599⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5411 u127 127),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u99 Z2235 99),Z6092,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3378,Z7057,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7508 u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R Z4848 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1728,Z5670,Z1728,Z1728⟩,⟨(R u121 Z2551 121),(R Z6436 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3841,(R Z7833 u108 108),(R u7 Z308 7)⟩,⟨Z1107,(R Z4999 u120 120),Z1107,Z1107⟩,⟨Z1898,(R (R Z5787 u120 120) u127 127),Z1898,Z1898⟩,⟨Z2825,(R Z6690 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z484,Z4316,Z484,Z484⟩,⟨Z1296,(R Z5300 u120 120),Z1296,Z1296⟩,⟨Z2058,Z5960,Z2058,Z2058⟩,⟨(R u121 Z3059 121),Z6906,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4715,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5461 u120 120),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2257,Z6148,Z2257,Z2257⟩,⟨Z3427,Z7127,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,Z7592,(R u65 Z70 65)⟩,⟨(R Z969 u67 67),Z4871,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1758,(R Z5695 u120 120),Z1758,Z1758⟩,⟨Z2626,Z6492,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z340 7),Z4004,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5034 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,Z5812,Z1951,Z1951⟩,⟨(R Z2877 u127 127),Z6754,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z519,(R Z4412 u120 120),Z519,Z519⟩,⟨Z1347,(R Z5339 u127 127),Z1347,Z1347⟩,⟨(R u57 Z2097 57),Z5998,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),(R Z6955 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z703,Z4745,Z703,Z703⟩,⟨Z1498,Z5490,Z1498,Z1498⟩,⟨(R u126 Z2388 126),Z6216,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,Z7204,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3737,Z7633,(R Z189 u67 67)⟩,⟨(R u84 Z1013 84),(R Z4891 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5723,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6548,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,Z5198,Z1177,Z1177⟩,⟨Z1973,(R (R (R Z5836 u109 109) u120 120) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2952 121),(R Z6835 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z556,(R Z4580 u120 120),Z556,Z556⟩,⟨Z1385,(R Z5382 u109 109),Z1385,Z1385⟩,⟨Z2171,Z6048,Z2171,Z2171⟩,⟨Z3320,Z6996,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4793,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R Z1578 u32 32),Z5538,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2423,Z6276,Z2423,Z2423⟩,⟨Z3534,Z7264,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,Z7342,(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z4822,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5584 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6404,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z292,Z3808,(R Z7744 u108 108),Z292⟩,⟨Z1074,Z4947,Z1074,Z1074⟩,⟨(R u116 Z1860 116),Z5772,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2766,Z6620,Z2766,Z2766⟩⟩,⟨⟨Z464,Z4256,Z464,Z464⟩,⟨(R u57 Z1253 57),Z5256,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2023 71),(R Z5862 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z6890,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4667,Z615,Z615⟩,⟨Z1423,(R (R Z5416 u120 120) u127 127),Z1423,Z1423⟩,⟨Z2245,Z6108,Z2245,Z2245⟩,⟨Z3385,Z7083,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R Z7518 u108 108),(R u1 Z42 1)⟩,⟨Z910,Z4857,Z910,Z910⟩,⟨Z1738,Z5676,Z1738,Z1738⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6450,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R Z7843 u108 108),(R u7 Z317 7)⟩,⟨Z1121,Z5010,Z1121,Z1121⟩,⟨(R Z1919 u109 109),(R Z5794 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2836,Z6708,Z2836,Z2836⟩⟩,⟨⟨Z488,Z4355,Z488,Z488⟩,⟨(R Z1312 u58 58),(R Z5307 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2071,Z5974,Z2071,Z2071⟩,⟨(R u64 Z3090 64),Z6914,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4723 u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1464,Z5468,Z1464,Z1464⟩,⟨Z2261,Z6160,Z2261,Z2261⟩,⟨Z3441,Z7132,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R Z7601 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4875 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1762,(R Z5699 u120 120),Z1762,Z1762⟩,⟨(R u116 Z2643 116),Z6502,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4024,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1148 7),(R Z5044 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1955,(R Z5818 u109 109),Z1955,Z1955⟩,⟨(R u64 Z2898 64),Z6770,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z535,Z4488,Z535,Z535⟩,⟨Z1364,Z5361,Z1364,Z1364⟩,⟨(R u121 Z2112 121),Z6012,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3220 64),Z6970,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4750 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1536 126),Z5497,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2394 126),Z6232,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,Z7226,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R Z7648 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z4896,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1829,Z5748,Z1829,Z1829⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6556 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4197,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5206,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6847,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z566,Z4615,Z566,Z566⟩,⟨Z1389,(R Z5390 u109 109),Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z6056,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3326,Z7011,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z823 1),Z4797,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1584 96),Z5547,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2432,Z6350,Z2432,Z2432⟩,⟨Z3550,Z7271,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,Z7286,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z4805 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u96 Z1637 96),(R Z5562 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6360,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩⟩,⟨⟨Z247,Z3776,Z7692,Z247⟩,⟨Z1044,(R Z4901 u120 120),Z1044,Z1044⟩,⟨(R (R Z1842 u35 35) u52 52),Z5754,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6572,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4224 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),Z5218,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1993 7),Z5848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6869,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4635 u109 109),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1394,(R Z5400 u120 120),Z1394,Z1394⟩,⟨(R Z2210 u35 35),Z6066,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3355,Z7041,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3608,Z7389,(R u65 Z31 65)⟩,⟨Z895,Z4839,Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5660 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z6414,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z297,Z3824,Z7760,Z297⟩,⟨Z1082,Z4964,Z1082,Z1082⟩,⟨Z1882,Z5779,Z1882,Z1882⟩,⟨(R u126 Z2803 126),(R Z6660 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z476,(R Z4303 u120 120),Z476,Z476⟩,⟨(R u121 Z1271 121),Z5268,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,(R Z5869 u120 120),Z2044,Z2044⟩,⟨(R u57 Z3032 57),Z6896,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,Z4687,Z625,Z625⟩,⟨(R u84 Z1429 84),(R Z5428 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2250,Z6124,Z2250,Z2250⟩,⟨Z3413,Z7097,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,Z7569,(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z4863,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1749,(R Z5683 u109 109),Z1749,Z1749⟩,⟨Z2596,Z6464,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,(R Z5018 u120 120),Z1127,Z1127⟩,⟨Z1924,(R Z5801 u127 127),Z1924,Z1924⟩,⟨Z2863,Z6723,Z2863,Z2863⟩⟩,⟨⟨Z493,Z4364,Z493,Z493⟩,⟨Z1336,Z5321,Z1336,Z1336⟩,⟨(R Z2080 u120 120),Z5984,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3197 126),Z6922,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,(R Z4731 u127 127),Z683,Z683⟩,⟨Z1475,(R Z5478 u120 120),Z1475,Z1475⟩,⟨Z2310,Z6188,Z2310,Z2310⟩,⟨Z3449,Z7158,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3722,Z7620,(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4883,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u99 Z1797 99),(R Z5705 u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2651 99),(R Z6518 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z367 71),Z4060,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z5051 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,(R Z5826 u109 109),Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z6808,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4540,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1373,(R Z5374 u109 109),Z1373,Z1373⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6982,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4778,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u126 Z1545 126),(R Z5503 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2407,Z6252,Z2407,Z2407⟩,⟨Z3521,Z7237,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,Z7320,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4810 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5569 u120 120),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u80 Z2484 80),Z6370,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z268,Z3783,(R Z7719 u108 108),Z268⟩,⟨Z1056,Z4927,Z1056,Z1056⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5759,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2751,(R Z6586 u108 108),Z2751,Z2751⟩⟩,⟨⟨Z440,Z4240,Z440,Z440⟩,⟨(R u96 Z1222 96),Z5223,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2012 71),(R Z5852 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6878 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z586,(R (R Z4645 u109 109) u127 127),Z586,Z586⟩,⟨Z1410,Z5406,Z1410,Z1410⟩,⟨(R u99 Z2232 99),Z6082,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3373,(R Z7049 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7502,Z35⟩,⟨(R u84 Z903 84),Z4845,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1723,Z5665,Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6430,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3835,Z7767,(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4971 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1894,Z5784,Z1894,Z1894⟩,⟨(R u126 Z2816 126),(R Z6676 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z481,(R Z4311 u127 127),Z481,Z481⟩,⟨(R u121 Z1279 121),(R Z5295 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2054,Z5954,Z2054,Z2054⟩,⟨(R u121 Z3047 121),Z6901,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4709 u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u84 Z1434 84),Z5447,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2254,Z6132,Z2254,Z2254⟩,⟨Z3422,Z7118,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,Z7588,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z4867 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1755,(R Z5690 u120 120),Z1755,Z1755⟩,⟨Z2605,(R Z6478 u108 108),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z335 7),Z3988,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5026 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,(R Z5808 u120 120),Z1937,Z1937⟩,⟨(R Z2874 u120 120),Z6738,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z515,Z4396,Z515,Z515⟩,⟨Z1340,Z5330,Z1340,Z1340⟩,⟨(R u57 Z2086 57),Z5992,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z6950,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z692 80),Z4737,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1495,(R Z5484 u109 109),Z1495,Z1495⟩,⟨(R (R Z2319 u46 46) u61 61),Z6196,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z7176,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3732,Z7626,(R u84 Z183 84)⟩,⟨(R u84 Z1010 84),Z4887,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1808 99),(R Z5709 u109 109),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2659 99),Z6532,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z387,Z4108,Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5055 u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1969,(R Z5833 u109 109),Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6815,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z550,Z4548,Z550,Z550⟩,⟨Z1379,(R Z5379 u120 120),Z1379,Z1379⟩,⟨(R (R Z2159 u46 46) u58 58),Z6036,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3317,Z6992,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z802 80),Z4787,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1569,(R (R Z5507 u120 120) u127 127),Z1569,Z1569⟩,⟨Z2413,Z6264,Z2413,Z2413⟩,⟨Z3530,Z7256,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7332,(R u1 Z18 1)⟩,⟨Z873,Z4817,Z873,Z873⟩,⟨(R u1 Z1666 1),(R Z5581 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z6386 u108 108),Z2507,Z2507⟩⟩,⟨⟨Z287,Z3801,Z7740,Z287⟩,⟨Z1071,Z4940,Z1071,Z1071⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5769,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2758,Z6608,Z2758,Z2758⟩⟩,⟨⟨Z459,(R Z4249 u127 127),Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z5234 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),(R Z5859 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨Z602,Z4660,Z602,Z602⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5412 u120 120),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R Z2238 u108 108),Z6100,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3380,Z7058,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7512,(R u1 Z39 1)⟩,⟨Z907,Z4849,Z907,Z907⟩,⟨Z1729,(R Z5671 u127 127),Z1729,Z1729⟩,⟨Z2556,Z6440,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z311 7),Z3854,Z7836,(R u7 Z311 7)⟩,⟨Z1108,Z5000,Z1108,Z1108⟩,⟨Z1900,(R Z5788 u127 127),Z1900,Z1900⟩,⟨Z2826,(R Z6692 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z485,(R Z4340 u109 109),Z485,Z485⟩,⟨Z1302,(R Z5302 u127 127),Z1302,Z1302⟩,⟨Z2061,Z5962,Z2061,Z2061⟩,⟨(R u121 Z3060 121),Z6909,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4716,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1439 96),Z5462,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2258,Z6150,Z2258,Z2258⟩,⟨Z3428,Z7128,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R Z7593 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z4872,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1759,Z5696,Z1759,Z1759⟩,⟨Z2631,Z6494,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5037,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1952,(R Z5814 u120 120),Z1952,Z1952⟩,⟨(R u64 Z2886 64),Z6759,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z522,Z4415,Z522,Z522⟩,⟨Z1349,Z5353,Z1349,Z1349⟩,⟨(R u57 Z2099 57),Z6006,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3209 126),Z6959,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4746,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5491 u120 120),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2390 126),(R Z6218 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,Z7217,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3739,Z7634,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4892,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5730 u109 109),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6550,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4120 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1182,Z5202,Z1182,Z1182⟩,⟨Z1974,(R (R Z5837 u109 109) u127 127),Z1974,Z1974⟩,⟨(R u121 Z2953 121),Z6843,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z560,Z4583,Z560,Z560⟩,⟨Z1386,Z5383,Z1386,Z1386⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨Z3322,(R Z6997 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z811,Z4794,Z811,Z811⟩,⟨Z1579,Z5540,Z1579,Z1579⟩,⟨Z2425,(R Z6280 u108 108),Z2425,Z2425⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7353,(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z4823 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),(R (R Z5585 u120 120) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6406,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,Z3809,Z7747,Z293⟩,⟨Z1075,(R Z4949 u120 120),Z1075,Z1075⟩,⟨(R u116 Z1863 116),(R Z5773 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2767,Z6626,Z2767,Z2767⟩⟩,⟨⟨Z469,Z4260,Z469,Z469⟩,⟨(R u57 Z1254 57),(R Z5257 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z5864,Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z6891,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,Z4668,Z620,Z620⟩,⟨Z1424,(R Z5417 u127 127),Z1424,Z1424⟩,⟨Z2246,Z6114,Z2246,Z2246⟩,⟨Z3386,Z7084,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7527 u108 108),(R u1 Z43 1)⟩,⟨Z915,Z4859,Z915,Z915⟩,⟨Z1740,(R Z5677 u120 120),Z1740,Z1740⟩,⟨(R (R Z2585 u54 54) u58 58),Z6452,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R Z7845 u108 108),(R u71 Z318 71)⟩,⟨Z1123,(R Z5013 u109 109),Z1123,Z1123⟩,⟨Z1920,(R (R Z5795 u109 109) u127 127),Z1920,Z1920⟩,⟨Z2839,Z6713,Z2839,Z2839⟩⟩,⟨⟨Z489,Z4356,Z489,Z489⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5309 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2074,Z5976,Z2074,Z2074⟩,⟨(R (R Z3095 u52 52) u58 58),Z6918,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4724 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5470 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2262,Z6168,Z2262,Z2262⟩,⟨Z3443,(R Z7133 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,Z7602,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4876 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1763,(R Z5701 u127 127),Z1763,Z1763⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6504,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4039 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5045,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,(R Z5819 u109 109),Z1957,Z1957⟩,⟨(R (R Z2901 u52 52) u54 54),Z6771,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4511 u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1365,(R Z5362 u127 127),Z1365,Z1365⟩,⟨(R u121 Z2117 121),(R Z6014 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3221 64),Z6971,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4768,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5498 u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2401,Z6240,Z2401,Z2401⟩,⟨Z3505,Z7227,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,Z7651,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z4897 u127 127),Z1023,Z1023⟩,⟨Z1831,(R Z5750 u120 120),Z1831,Z1831⟩,⟨(R (R u116 Z2713 116) u120 120),Z6558,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R Z5207 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5842 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z569 u16 16),(R Z4620 u127 127),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1390,(R Z5393 u109 109),Z1390,Z1390⟩,⟨Z2187,Z6058,Z2187,Z2187⟩,⟨Z3328,(R Z7012 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z825 1),(R Z4798 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1590,(R Z5550 u127 127),Z1590,Z1590⟩,⟨(R (R Z2449 u79 79) u109 109),Z6352,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3551,Z7278,Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36721 ok36721)
