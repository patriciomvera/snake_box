import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s24587 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026937272333533268) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 8043699250522946633782) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 6125057710773940551712) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017710)) (node (node (lf 614411) (lf 1144016568389681180) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 8265096220299510841420) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353743) (lf 7674728344649111994430) (lf 132506252353743) (lf 132506252353743)) (lf 3178765)) (node (node (lf 1812111379) (lf 9371765736944066543656) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 6493974564656153624584) (lf 12550824099) (lf 12550824099)) (lf 15101272277) (lf 3178833)) (node (node (lf 15944730714125) (lf 8412535051706494795828) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196298398) (lf 7305649320498383061004) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 61029808136231) (lf 954855489039663144))) (node (node (node (lf 1204359) (lf 1144039658738401380) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 8855401025763917086774) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314784459) (lf 7674593222366639472676) (lf 129207314784459) (lf 129207314784459)) (lf 2023651)) (node (node (lf 918828891447050372) (lf 1053958868151468060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259887) (lf 8855446078252865290324) (lf 4228259887) (lf 4228259887)) (lf 14698602707) (lf 3195163)) (node (node (lf 14295408787) (lf 8412670153098246389800) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 7969741112153366380552) (lf 34638307581975) (lf 34638307581975)) (lf 696349) (lf 3424613)) (node (node (lf 1302683) (lf 8855355988668131672116) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 7231817312605183361044) (lf 15235326147) (lf 15235326147)) (lf 127008828350631) (lf 819754097288069172))) (node (node (node (lf 4630814725) (lf 819749693805658140) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 8855491097756464660534) (lf 97318121824421) (lf 97318121824421)) (node (lf 936861435992506508) (lf 7305703377987562766374) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023639)) (node (node (lf 1695883) (lf 1080992560946429980) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 8855473106447699329120) (lf 16040452263) (lf 16040452263)) (lf 972894631594852500) (lf 3195179)) (node (node (lf 14429905047) (lf 9372026945722454507560) (lf 14429905047) (lf 14429905047)) (node (lf 171527438237736) (lf 7969876220142187741192) (lf 171527438237736) (lf 171527438237736)) (lf 1843297) (lf 3441009)) (node (node (lf 15235063971) (lf 8855419039062914973748) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 6493974572352735019030) (lf 125908377182403) (lf 125908377182403)) (lf 131407411962059) (lf 954863185621057590))) (node (node (node (lf 1122439) (lf 1080962874132037660) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 981901273039798344) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695947) (lf 7969786166841337839658) (lf 1695947) (lf 1695947)) (lf 17114718399)) (node (node (lf 3288604689) (lf 8412526037910170271784) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328744) (lf 7969624018563054534664) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 16577650887) (lf 3350935)) (node (node (lf 118757323341960) (lf 8486340038001930223660) (lf 118757323341960) (lf 118757323341960)) (node (lf 1482925) (lf 7305577262904345001996) (lf 1482925) (lf 1482925)) (lf 15504007363) (lf 3441023)) (node (node (lf 99517145063587) (lf 9372026952319524274228) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768226848774) (lf 7969849206241004863510) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 110620845065368920025317422) (lf 123154362794056)))) (node (node (node (node (lf 155659) (lf 1080980467862077524) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 9371864823832450269238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460469257547055112) (lf 7969786161343779700768) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 9372022478413690945710)) (node (node (lf 1663115) (lf 123151745351708) (lf 1663115) (lf 1663115)) (node (lf 11879686315) (lf 9371900864724097204300) (lf 11879686315) (lf 11879686315)) (node (lf 132506252353681) (lf 7969885257028256448574) (lf 132506252353681) (lf 132506252353681)) (lf 3211535)) (node (node (lf 10403094675) (lf 963862685005971496) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 6125057697579801018376) (lf 3557187605) (lf 3557187605)) (lf 6107521051) (lf 3490133)) (node (node (lf 2214846487) (lf 9371765743541136310324) (lf 2214846487) (lf 2214846487)) (node (lf 516145) (lf 7969759128750899150860) (lf 516145) (lf 516145)) (lf 13208400242012120989734) (lf 1026913083346157608))) (node (node (node (lf 1335435) (lf 774711497837576220) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 8486484158687564480566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456714) (lf 7969786163542802956324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1859763)) (node (node (lf 253963) (lf 1008923970718318620) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 9371981933915436531796) (lf 7449468971) (lf 7449468971)) (lf 14698569875) (lf 3522847)) (node (node (lf 14295670933) (lf 8265105207707556298792) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 7305703361494888349704) (lf 105015642742935) (lf 105015642742935)) (lf 17114603739) (lf 3408231)) (node (node (lf 1318945) (lf 8412670159695316156468) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 6272613642368306118676) (lf 14161633475) (lf 14161633475)) (lf 135805189808295) (lf 98960878764043))) (node (node (node (lf 13221568645) (lf 1026915279751708700) (lf 13221568645) (lf 13221568645)) (node (lf 11342766217) (lf 1035930175722291258) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 7231979452087373643814) (lf 1695823) (lf 1695823)) (lf 16577781975)) (node (node (lf 1433759) (lf 6715389554328785485864) (lf 1433759) (lf 1433759)) (node (lf 7583703087) (lf 9372026976508780085344) (lf 7583703087) (lf 7583703087)) (lf 48934106587159) (lf 3326251)) (node (node (lf 10805764245) (lf 8264952087519248678956) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629402) (lf 8781541966586139164680) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101272225) (lf 3359091)) (node (node (lf 12013887651) (lf 8634085131775761973300) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 6493992586751244533782) (lf 125908377182341) (lf 125908377182341)) (lf 130857656139978) (lf 1035927978913873974))) (node (node (node (lf 1122313) (lf 954863182198259740) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 1080980466318344264) (lf 129205167055019) (lf 129205167055019)) (node (lf 1958095) (lf 7969885246033140170794) (lf 1958095) (lf 1958095)) (lf 3195139)) (node (node (lf 10805715085) (lf 9371756729744811786280) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 6124994647185017716744) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 9076770979996205891734) (lf 3162439)) (node (node (lf 50031738724379) (lf 8486457131592242069548) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 8781316788803793485836) (lf 8523341883) (lf 8523341883)) (lf 8634112179769926238370) (lf 9060286475)) (node (node (lf 99517413531813) (lf 8043618185729653817398) (lf 99517413531813) (lf 99517413531813)) (node (lf 963883583311200390) (lf 7674737329858134196246) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507192090855) (lf 128651921014856)))) (node (node (node (node (lf 548883) (lf 1026943869403299936) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 8412670160794827784246) (lf 96218610196643) (lf 96218610196643)) (node (lf 99740291179273090748661770) (lf 8781505950983259668512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 202317723713584)) (node (node (lf 81000833945388945089052676) (lf 1035940071326973980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686309) (lf 8265123246295321624660) (lf 11879686309) (lf 11879686309)) (node (lf 1080987069898670224) (lf 7969885260326791331908) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3326223)) (node (node (lf 12013756563) (lf 1035920280117641256) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 7969732104954111623176) (lf 12148170901) (lf 12148170901)) (lf 120410617757850) (lf 3473751)) (node (node (lf 4228112407) (lf 1026919677798449204) (lf 4228112407) (lf 4228112407)) (node (lf 175926021586976) (lf 8781505939988143390732) (lf 175926021586976) (lf 175926021586976)) (lf 16577847527) (lf 1053934681110429736))) (node (node (node (lf 1597603) (lf 954855485616750620) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 8486511180285328752694) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 7969876235535350530084) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679)) (node (node (lf 81605370723245044590002182) (lf 1144034160575987740) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8265123247394833252438) (lf 11879702699) (lf 11879702699)) (lf 5973385285) (lf 3309861)) (node (node (lf 47830836371475) (lf 8855419032465845207080) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220161190) (lf 8781442887394336833544) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 17114554575) (lf 3441003)) (node (node (lf 123156108132496) (lf 8265105214304626065460) (lf 123156108132496) (lf 123156108132496)) (node (lf 55531042021443) (lf 7305649324896429572116) (lf 55531042021443) (lf 55531042021443)) (lf 1892521) (lf 1026919680147488820))) (node (node (node (lf 11074183301) (lf 819754091852234780) (lf 11074183301) (lf 11074183301)) (node (lf 11879653513) (lf 8265096210403906191418) (lf 11879653513) (lf 11879653513)) (node (lf 5302214727) (lf 8781505954281794551846) (lf 5302214727) (lf 5302214727)) (lf 2015448)) (node (node (lf 1187857) (lf 8264916056523206393896) (lf 1187857) (lf 1187857)) (node (lf 7583703081) (lf 8855491123045232099428) (lf 7583703081) (lf 7583703081)) (lf 119311441748167) (lf 3178801)) (node (node (lf 14563942551) (lf 819749695013699628) (lf 14563942551) (lf 14563942551)) (node (lf 12550824107) (lf 5682263784414951669772) (lf 12550824107) (lf 12550824107)) (lf 1859683) (lf 3252619)) (node (node (lf 29140078370853) (lf 8634103146174271488052) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 7305658333195195957270) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1071985919098699946) (lf 1144014369970962486))) (node (node (node (lf 9740205152082650513412) (lf 1026920777309929500) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633913991695816810634) (lf 1080987063388209224) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192777) (lf 7305793455477668479024) (lf 62128917192777) (lf 62128917192777)) (lf 3482023)) (node (node (lf 11879456905) (lf 7822239234749645635624) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 7674521149379438624776) (lf 3959873587) (lf 3959873587)) (lf 53332287348809) (lf 3293511)) (node (node (lf 120409073868947) (lf 8412724198492798189612) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 7231817308207136849932) (lf 105015911309487) (lf 105015911309487)) (lf 1603336999258325028) (lf 126450682527755)) (node (node (lf 125905692565637) (lf 9371783759039157452854) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 6272613645666841002010) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203907735783) (lf 954875280248963148)))) (node (node (node (node (lf 1138821) (lf 1080987064931844192) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 8043744286519220420662) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416455883) (lf 7969885240535582031904) (lf 120410416455883) (lf 120410416455883)) (lf 16174948529)) (node (node (lf 112711552835717) (lf 981901273039798300) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 9371927890719907987540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 7969903275824812474438) (lf 14430150867) (lf 14430150867)) (lf 3227927)) (node (node (lf 46732801187861) (lf 7822338313941447966760) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405351) (lf 7231871349203642138632) (lf 3691405351) (lf 3691405351)) (lf 794709) (lf 3490145)) (node (node (lf 12819112095) (lf 1144013269854912564) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 8781623033578455236620) (lf 5033746499) (lf 5033746499)) (lf 16577781927) (lf 963864887586111532))) (node (node (node (lf 1409359877) (lf 1026913080728420380) (lf 1409359877) (lf 1409359877)) (node (lf 3288670245) (lf 9371972910223507357750) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 8781623046772594769956) (lf 114912724082829) (lf 114912724082829)) (lf 7986798647)) (node (node (lf 1433745) (lf 1080987063388209180) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 9371972927815693402198) (lf 11745452199) (lf 11745452199)) (lf 117112149942421) (lf 3260711)) (node (node (lf 10256777044239291965446) (lf 8855446054063609479208) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 450613) (lf 7969849198544423469064) (lf 450613) (lf 450613)) (lf 1144037465285902494) (lf 3309935)) (node (node (lf 2886000675) (lf 8855401024664405458996) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 7969876226739257507860) (lf 55531042086981) (lf 55531042086981)) (lf 131956832239784) (lf 1080962875676033076))) (node (node (node (lf 73735) (lf 1008905279020367900) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 9371972912422530613306) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 7674737338654227218470) (lf 14027448519) (lf 14027448519)) (lf 210015244697662)) (node (node (lf 5435957261) (lf 7822230227550390878248) (lf 5435957261) (lf 5435957261)) (node (lf 97318390276241) (lf 5682227753418909384712) (lf 97318390276241) (lf 97318390276241)) (lf 119311441649815) (lf 3424565)) (node (node (lf 14563844233) (lf 8486322023603420708908) (lf 14563844233) (lf 14563844233)) (node (lf 105015911211163) (lf 6272559594774731063308) (lf 105015911211163) (lf 105015911211163)) (lf 15772459235) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 8855473082258443518004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 7305703369191469744150) (lf 56630687899719) (lf 56630687899719)) (lf 69826572574823) (lf 112159246352456))) (node (node (node (lf 756683911430455428) (lf 954865381221548060) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055131685) (lf 1144040757645852744) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 7969885249331675054128) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3227913)) (node (node (lf 14027202705) (lf 8412535045109425029160) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 7674539163777948139528) (lf 12148170899) (lf 12148170899)) (lf 15101272279) (lf 3162443)) (node (node (lf 981886983751221386) (lf 7527091336166825705524) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551833775) (lf 6272613637970259607564) (lf 140200551833775) (lf 140200551833775)) (lf 15369543845) (lf 819747500486737960)) (node (node (lf 8412490009117514285188) (lf 1026920777310076982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852103) (lf 7231979445490303877146) (lf 48933703852103) (lf 48933703852103)) (lf 131407411994799) (lf 1035940071326973963))))) (node (node (node (node (node (lf 155653) (lf 1035944471588290644) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 8412634131997808754742) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 6493992592248802672672) (lf 48933166948361) (lf 48933166948361)) (lf 8855513644349823500462)) (node (node (lf 1155211) (lf 112155286896668) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 8412670172889455689804) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353741) (lf 7969876249829001691198) (lf 132506252353741) (lf 132506252353741)) (lf 3195149)) (node (node (lf 1812127763) (lf 9371783751342576058408) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 7231844327605877866504) (lf 12550824083) (lf 12550824083)) (lf 1777877) (lf 3211601)) (node (node (lf 18143888187405) (lf 8486322028001467220020) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196232862) (lf 7969732107153134878732) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 13208400242012121219142) (lf 963862688294420520))) (node (node (node (lf 1335431) (lf 1080990363466727526) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 9371909859828724056118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314768067) (lf 7969741127546529169444) (lf 129207314768067) (lf 129207314768067)) (lf 2023635)) (node (node (lf 253969) (lf 1080980466318344220) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 9371954912317672259668) (lf 7449485359) (lf 7449485359)) (lf 14430134467) (lf 3244315)) (node (node (lf 117110136283283) (lf 8486457129393218813992) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 8781397851398063046664) (lf 105015642841255) (lf 105015642841255)) (lf 630813) (lf 3506533)) (node (node (lf 12819095703) (lf 7896161325630509187124) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 7305604288900155785236) (lf 13624729795) (lf 13624729795)) (lf 135805726941383) (lf 819754097556504628))) (node (node (node (lf 9463472261) (lf 94562832187420) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 9371999931821271629878) (lf 11342766245) (lf 11342766245)) (node (lf 114362968260748) (lf 7453277330577507614758) (lf 114362968260748) (lf 114362968260748)) (lf 2023607)) (node (node (lf 1302663) (lf 1144042956669141020) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 9371981940512506298464) (lf 16040583343) (lf 16040583343)) (lf 117112082825364) (lf 3244331)) (node (node (lf 100615985488019) (lf 6715425585324827770924) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 7453376393276635529224) (lf 1531963) (lf 1531963)) (lf 53332287299617) (lf 3457393)) (node (node (lf 11476983971) (lf 9371927873127721943092) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 7010483406417541988374) (lf 125908377247941) (lf 125908377247941)) (lf 131407411962027) (lf 963870384875814966))) (node (node (node (lf 1237127) (lf 1144013269854748700) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 1008922871206674504) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 8781442906086034505770) (lf 16040714443) (lf 16040714443)) (lf 140204243271870)) (node (node (lf 5436088337) (lf 8486313014205142695976) (lf 5436088337) (lf 5436088337)) (node (lf 8855234388183685070992) (lf 5682263782215928414216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14430036119) (lf 3522881)) (node (node (lf 118757994446984) (lf 954857684640268332) (lf 118757994446984) (lf 118757994446984)) (node (lf 12483723436) (lf 7453151215494289850380) (lf 12483723436) (lf 12483723436)) (lf 15504007331) (lf 3473791)) (node (node (lf 125905424130211) (lf 837769591081353270) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 8781505945485701529622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110621361578709332567638062) (lf 125353386082376)))) (node (node (node (node (lf 286731) (lf 1008923973335646294) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 7896161326730020814902) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 7231979448788838760480) (lf 1663051) (lf 1663051)) (lf 1974385)) (node (node (lf 1155085) (lf 954875276826345500) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 8265105231896812109908) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 7969930293024530235454) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3244303)) (node (node (lf 10403111059) (lf 981877083783888936) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 6493992579054663139336) (lf 3557072917) (lf 3557072917)) (lf 14698569931) (lf 3359063)) (node (node (lf 4228128799) (lf 954862082686779444) (lf 4228128799) (lf 4228128799)) (node (lf 516129) (lf 7969786150348663422988) (lf 516129) (lf 516129)) (lf 16040911075) (lf 1035920282332479528))) (node (node (node (lf 1597579) (lf 810740295393411100) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 8855419040162426601526) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 7231979450987862016036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1728691)) (node (node (lf 385055) (lf 1080981565829988380) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 8855491114249139077204) (lf 4228243495) (lf 4228243495)) (lf 8043744303020015894674) (lf 3178789)) (node (node (lf 117110136283269) (lf 8486466136592473571368) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 7453277314084833198088) (lf 135802505322663) (lf 135802505322663)) (lf 15101288607) (lf 3424615)) (node (node (lf 6509830173) (lf 8486457135990288580660) (lf 6509830173) (lf 6509830173)) (node (lf 15235375299) (lf 7231844334202947633172) (lf 15235375299) (lf 15235375299)) (lf 9076870067985174806694) (lf 954862086109429812))) (node (node (node (lf 10000375941) (lf 1035922479140667420) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 1080966172667084858) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465227) (lf 7305766428382346068006) (lf 5436465227) (lf 5436465227)) (lf 16577781943)) (node (node (lf 1695903) (lf 774711499716657192) (lf 1695903) (lf 1695903)) (node (lf 3288703017) (lf 8634112179761805312100) (lf 3288703017) (lf 3288703017)) (lf 48934106488855) (lf 3391789)) (node (node (lf 10134659209) (lf 8412526040109193527340) (lf 10134659209) (lf 10134659209)) (node (lf 12819325107) (lf 7969903241739952013320) (lf 12819325107) (lf 12819325107)) (lf 15101206689) (lf 3391859)) (node (node (lf 15235113123) (lf 8855446060660679245876) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 7010501420816051503126) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130857656139946) (lf 1035927976698888203))) (node (node (node (lf 9740061023700435124228) (lf 963870381587218460) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 1144030862041055304) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 7305766433879904206896) (lf 1712209) (lf 1712209)) (lf 3252619)) (node (node (lf 11879456909) (lf 6863008542915004121128) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 6493929528659879837704) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 3211591)) (node (node (lf 50031738740763) (lf 8855392013067104190508) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 5903633720499123699724) (lf 8523341879) (lf 8523341879)) (lf 1876069) (lf 92368305192988)) (node (node (lf 95119098552453) (lf 8412553067204515938358) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177349128326) (lf 7969885235038023893014) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203907735787) (lf 128652189450312)))) (node (node (node (node (lf 548899) (lf 1026943869671735392) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 8486457137089800208438) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291233317385855918090) (lf 7305793446681575456800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 202317723467824)) (node (node (lf 81000834017446539126980612) (lf 1080976068271767580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8412697198885266473044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653840) (lf 8781541999571487998020) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195157)) (node (node (lf 14161240211) (lf 1053934678895558696) (lf 14161240211) (lf 14161240211)) (node (lf 12148056213) (lf 6272640657369000624136) (lf 12148056213) (lf 12148056213)) (lf 794715) (lf 3490135)) (node (node (lf 10551816850933027127318) (lf 1035926877187407924) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1597507) (lf 7674737324360576057356) (lf 1597507) (lf 1597507)) (lf 16040911047) (lf 1080956278606266408))) (node (node (node (lf 7158066364012550996100) (lf 963862685005709340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 8855446061760190873654) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 7674737337554715590692) (lf 42336231399437) (lf 42336231399437)) (lf 8523800663)) (node (node (lf 1187979) (lf 1026943867054456860) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 8855419057754612645974) (lf 11879702695) (lf 11879702695)) (lf 48933972254741) (lf 3162407)) (node (node (lf 10256632915856606773254) (lf 9371927866530652176424) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220161174) (lf 7231979435594699227144) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 17114554527) (lf 3162479)) (node (node (lf 1335331) (lf 8412679166894570913844) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 7969732111551181389844) (lf 46734412161093) (lf 46734412161093)) (lf 1974501) (lf 1026919680415924276))) (node (node (node (lf 13221666949) (lf 918833285130780700) (lf 13221666949) (lf 13221666949)) (node (lf 792726454291169416) (lf 8855392020763685584954) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 7305793449980110340134) (lf 7449731147) (lf 7449731147)) (lf 2089087)) (node (node (lf 1140957193) (lf 6715425583125804515368) (lf 1140957193) (lf 1140957193)) (node (lf 7583703057) (lf 9371999957110039068772) (lf 7583703057) (lf 7583703057)) (lf 14564384967) (lf 3211569)) (node (node (lf 14563860617) (lf 7822239236948668891180) (lf 14563860617) (lf 14563860617)) (node (lf 12550824091) (lf 5903624713299868942348) (lf 12550824091) (lf 12550824091)) (lf 6913040483) (lf 3449251)) (node (node (lf 55528357437477) (lf 8855464075059188760628) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276964839556) (lf 7674593214670058078230) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1957999) (lf 102263910105146))) (node (node (node (lf 9740205152083120300038) (lf 1035927976698888220) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633913990596238000266) (lf 1144037459110920264) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843385361) (lf 7674728336952530599984) (lf 62127843385361) (lf 62127843385361)) (lf 3383707)) (node (node (lf 14026940553) (lf 7896026211044618059816) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 7969669054559328321544) (lf 12282405043) (lf 12282405043)) (lf 53332287332425) (lf 3342663)) (node (node (lf 837756402512576650) (lf 8486511174787770613804) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309471) (lf 7305604284502109274124) (lf 105015911309471) (lf 105015911309471)) (lf 195719848296484) (lf 128652189450268)) (node (node (lf 125906229436549) (lf 954863182198407222) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 7231844337501482516506) (lf 44535120453701) (lf 44535120453701)) (lf 132507192058031) (lf 954875280517398604)))) (node (node (node (node (lf 1204357) (lf 1035953267681312868) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 8412679167994082541622) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509478091) (lf 6494001601647080685604) (lf 129206509478091) (lf 129206509478091)) (lf 132507124760752)) (node (node (lf 774698310208405636) (lf 1008922871206674460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 8412724220483030745172) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 7969930297422576746566) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 10182836931262867980292) (lf 8412634124301227360296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4228309031) (lf 7305658325498614562824) (lf 4228309031) (lf 4228309031)) (lf 794701) (lf 3514795)) (node (node (lf 1319071) (lf 8265060178308352278580) (lf 1319071) (lf 1319071)) (node (lf 13356277955) (lf 6051207677487115059220) (lf 13356277955) (lf 13356277955)) (lf 15503777959) (lf 1035922481355735084))) (node (node (node (lf 2483101701) (lf 1035920280117379100) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 8634112154473037873206) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 6494019617145101828134) (lf 112713566560397) (lf 112713566560397)) (lf 7986667575)) (node (node (lf 1695889) (lf 1144037459110920220) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 9371999949413457674326) (lf 12819226795) (lf 12819226795)) (lf 119311307415701) (lf 3309863)) (node (node (lf 84023517546408279781031942) (lf 8634112146776456478760) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421737) (lf 8781505937789120135176) (lf 3691421737) (lf 3691421737)) (lf 1144037465285836958) (lf 3342703)) (node (node (lf 11208532131) (lf 9371909858729212428340) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 7969885233938512265236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925227) (lf 1144013270459334708))) (node (node (node (lf 188423) (lf 1026919677798285340) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 9371981919621785370682) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712335) (lf 7969885243834116915238) (lf 1712335) (lf 1712335)) (lf 17114783983)) (node (node (lf 2214731785) (lf 7896017203845363302440) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 5903588682303826657288) (lf 132503030833297) (lf 132503030833297)) (lf 14430134471) (lf 3277113)) (node (node (lf 14563942537) (lf 8855256905078282829868) (lf 14563942537) (lf 14563942537)) (node (lf 855786745484361882) (lf 6493920523659648335884) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789635) (lf 3359103)) (node (node (lf 88255274378863047984037892) (lf 9371981916323250487348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 7969786155846221561878) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856897071) (lf 112159514787912))) (node (node (node (lf 106507) (lf 981886979388424220) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1080992560946430024) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 7969930285327948841008) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260681)) (node (node (lf 7674638256168252833928) (lf 8486322021404397453352) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 7969687068957837836296) (lf 12550856883) (lf 12550856883)) (lf 15101272279) (lf 3195211)) (node (node (lf 8043618172539877081226) (lf 7896026217641687826484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551833759) (lf 7231844329804901122060) (lf 140200551833759) (lf 140200551833759)) (lf 125909249589412) (lf 837761898996252712)) (node (node (lf 8412526037914533249156) (lf 1035927976699035702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 7969849208440028119066) (lf 44535120453641) (lf 44535120453641)) (lf 140203773485263) (lf 963886877550231636))))) (node (node (node (node (node (lf 286725) (lf 1035944469373550603) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 8486421108292781178934) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 6494001599448057430048) (lf 48933703852041) (lf 48933703852041)) (lf 9372026984762365821102)) (node (node (lf 1269899) (lf 116553870278684) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 8486457149184428113996) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556881) (lf 8781532989073698357310) (lf 123709085556881) (lf 123709085556881)) (lf 3244301)) (node (node (lf 5570256915) (lf 918826688061177896) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 7305631303900850290696) (lf 1482805) (lf 1482805)) (lf 1843417) (lf 3244369)) (node (node (lf 1302559) (lf 8633895980591412068404) (lf 1302559) (lf 1302559)) (node (lf 1144019320927797406) (lf 7969741114352389636108) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 13208400242012121219110) (lf 1008898684568207400))) (node (node (node (lf 1597575) (lf 1144040758250029158) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 8265123229802647207990) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043708269824413548682) (lf 7969759141945038684196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023603)) (node (node (lf 385041) (lf 1144030862041055260) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 8634112170965712289876) (lf 3154468903) (lf 3154468903)) (lf 14430134419) (lf 3277083)) (node (node (lf 12147925125) (lf 8855392010868080934952) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841239) (lf 6494019600652427411464) (lf 105015642841239) (lf 105015642841239)) (lf 15101288663) (lf 3539301)) (node (node (lf 1302679) (lf 8043735278220454035508) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 7969687075554907602964) (lf 14161600707) (lf 14161600707)) (lf 135805726941351) (lf 98960878764039))) (node (node (node (lf 10000343173) (lf 954857684640038940) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 9372026953419035902006) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713499443340) (lf 7969786164642314584102) (lf 112713499443340) (lf 112713499443340)) (lf 17114783975)) (node (node (lf 1433735) (lf 1144046255204073500) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 8855491120846208843872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118761551593620) (lf 3260715)) (node (node (lf 118209782145171) (lf 810742495758942252) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 7674737322161552801800) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401054597152) (lf 3482023)) (node (node (lf 12013854883) (lf 8412724202890844700724) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 8781370837496880168982) (lf 117111747289221) (lf 117111747289221)) (lf 131407411765419) (lf 1008906381149601846))) (node (node (node (lf 1368199) (lf 837769590141796380) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 1035944469373550664) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695943) (lf 7969849217236121141290) (lf 1695943) (lf 1695943)) (lf 3162371)) (node (node (lf 5436219409) (lf 8633886966795087544360) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 5903624711100845686792) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16577650839) (lf 3547567)) (node (node (lf 118757994430600) (lf 1008900880974020652) (lf 118757994430600) (lf 118757994430600)) (node (lf 1564735) (lf 7674512144379207122956) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3506559)) (node (node (lf 125905692565667) (lf 7822257256844736544822) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393151171) (lf 7305793441184017317910) (lf 118211393151171) (lf 118211393151171)) (lf 110621361578709332299202606) (lf 125353654517832)))) (node (node (node (node (lf 548875) (lf 1080981567373705302) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 8043735279319965663286) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 7305766425083811184672) (lf 58829979623499) (lf 58829979623499)) (lf 62129856716849)) (node (node (lf 42334217805837) (lf 1008918473160097820) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 8486466160781729382484) (lf 11611234469) (lf 11611234469)) (node (lf 1008921229322190992) (lf 8781623061066245931070) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260687)) (node (node (lf 12013723795) (lf 1008898681950765096) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 7305649318299359805448) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14698569883) (lf 3408215)) (node (node (lf 2080595991) (lf 963869282075738164) (lf 2080595991) (lf 2080595991)) (node (lf 4228259873) (lf 7231979437793722482700) (lf 4228259873) (lf 4228259873)) (lf 15504007367) (lf 1035920282600914984))) (node (node (node (lf 1335443) (lf 819747494782369820) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 9371927874227233570870) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 7969849213937586257956) (lf 1679437) (lf 1679437)) (lf 135255098540210)) (node (node (lf 647199) (lf 1008926169741606940) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 9371999948313946046548) (lf 7449468967) (lf 7449468967)) (lf 1744981) (lf 3195173)) (node (node (lf 954862087049461892) (lf 9371909852132142661672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322647) (lf 7674638242969750470664) (lf 135802505322647) (lf 135802505322647)) (lf 17114554583) (lf 3457383)) (node (node (lf 15100813471) (lf 8855392017465150701620) (lf 15100813471) (lf 15100813471)) (node (lf 8338874188302428700867) (lf 7305631310497920057364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1892581) (lf 963869285364187188))) (node (node (node (lf 11074117765) (lf 1080958476085461020) (lf 11074117765) (lf 11074117765)) (node (lf 11879653541) (lf 1144016568389795898) (lf 11879653541) (lf 11879653541)) (node (lf 5436465223) (lf 7674701309857208188966) (lf 5436465223) (lf 5436465223)) (lf 16577650871)) (node (node (lf 1695919) (lf 7822194198753371848744) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 8855473108646722584676) (lf 62125695672361) (lf 62125695672361)) (lf 12618104419557713788998) (lf 3440941)) (node (node (lf 14563860629) (lf 8855247897879028072492) (lf 14563860629) (lf 14563860629)) (node (lf 12819325099) (lf 7969930263337716285448) (lf 12819325099) (lf 12819325099)) (lf 123709622460577) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 9371954894725486215220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 6494001593950499291158) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857655943338) (lf 1080963975187660854))) (node (node (node (lf 9740205138888510980100) (lf 981884780365135900) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1008923970718318664) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434569) (lf 7969849220534656024624) (lf 62127843434569) (lf 62127843434569)) (lf 3318163)) (node (node (lf 14026940557) (lf 819747495990444072) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 7010438362724686807048) (lf 3691421747) (lf 3691421747)) (lf 53332287348821) (lf 3227975)) (node (node (lf 85232590957989897410068490) (lf 9371900847131911159852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 6125012663782550487052) (lf 69823216705591) (lf 69823216705591)) (lf 195719848542276) (lf 9328721948)) (node (node (lf 99517145063557) (lf 8486340043499488362550) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 8781587010278994346006) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192090831) (lf 131950455947336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951068658057312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 8855392018564662329398) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291233317385788735498) (lf 7674728328156437577760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194321)) (node (node (lf 112709673787525) (lf 1144026463994478620) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686285) (lf 8486484175180238897236) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 7969930296323065118788) (lf 1728595) (lf 1728595)) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 1080956277062434856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 6494001586253917896712) (lf 99517749035156) (lf 99517749035156)) (lf 745557) (lf 3277145)) (node (node (lf 10805829787) (lf 1053941275965325364) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 7969885229540465754124) (lf 4765294659) (lf 4765294659)) (lf 16040911015) (lf 1144006673389568040))) (node (node (node (lf 1089541) (lf 981877083783626780) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 9371954895824997842998) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 7969885242734605287460) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631)) (node (node (lf 1187975) (lf 1035951066443415580) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8634085150467459645526) (lf 12819243183) (lf 12819243183)) (lf 12544182333624451366932) (lf 3211559)) (node (node (lf 10256777031044682629126) (lf 8412724196293774934056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 7305766411889671651336) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1144037465285902542) (lf 3244399)) (node (node (lf 2617548835) (lf 8486466143189543338036) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 7969849205141493235732) (lf 55530505183301) (lf 55530505183301)) (lf 1876137) (lf 1035926879402246196))) (node (node (node (lf 13221798021) (lf 954862082686615580) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9371900854828492554298) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7674728331454972461094) (lf 7449731143) (lf 7449731143)) (lf 210015244697710)) (node (node (lf 2214731789) (lf 810740296735686696) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 9372026978707803340900) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14564384919) (lf 3309873)) (node (node (lf 10805747849) (lf 8043600165833586163756) (lf 10805747849) (lf 10805747849)) (node (lf 12550758555) (lf 6051198665889813790732) (lf 12550758555) (lf 12550758555)) (lf 7181475939) (lf 3187075)) (node (node (lf 55528894308389) (lf 9371972909123995729972) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 7969741119849947774998) (lf 1630279) (lf 1630279)) (lf 62129856929895) (lf 1053944576715079738))) (node (node (node (lf 11342520453) (lf 1080963973643681820) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 1053968763756265544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553310987325458780586000) (lf 7969876242132420296752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178761)) (node (node (lf 11879587985) (lf 8043600163634562908200) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 5903651732698609958920) (lf 12550840499) (lf 12550840499)) (lf 1549291054346960968) (lf 3457353)) (node (node (lf 981871590588432522) (lf 8855446056262632734764) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551866551) (lf 7969687071156861091852) (lf 140200551866551) (lf 140200551866551)) (lf 15369789637) (lf 774711504212951080)) (node (node (lf 6641602578041397330052) (lf 963870381587365942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964805) (lf 7305631313796454940698) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735727) (lf 1008918476045942860)))) (node (node (node (node (lf 1335429) (lf 1035953265466703883) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 8486466144289054965814) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 7010510435711887654948) (lf 120410282221763) (lf 120410282221763)) (lf 811059)) (node (node (lf 918813498284261508) (lf 1026937269984591900) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719403) (lf 8486511196778003169364) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 8781587036667273412678) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 10182981059645083369476) (lf 8043735271623384268840) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309015) (lf 7453232278088559411208) (lf 4228309015) (lf 4228309015)) (lf 794653) (lf 3375461)) (node (node (lf 10671579287) (lf 8412634130898297126964) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 6125012668180596998164) (lf 13624713411) (lf 13624713411)) (lf 131407143526599) (lf 1035922479140667403))) (node (node (node (lf 4630585349) (lf 1080956277062172700) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 8855473083357955145782) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 7010555472807673069606) (lf 114912724033677) (lf 114912724033677)) (lf 2089207)) (node (node (lf 1302667) (lf 1035953265466703900) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 8486529217773582450784) (lf 16040452267) (lf 16040452267)) (lf 118761551708356) (lf 3326247)) (node (node (lf 12282159251) (lf 8855473075661373751336) (lf 12282159251) (lf 12282159251)) (node (lf 450601) (lf 7305793433487435923464) (lf 450601) (lf 450601)) (lf 1144037465017401502) (lf 3375473)) (node (node (lf 11476967587) (lf 8412697181293080428596) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 7674755343157132083220) (lf 117111747289283) (lf 117111747289283)) (lf 61030076604459) (lf 1144013270727770164))) (node (node (node (lf 319495) (lf 1035926877187244060) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 9372026955618059157562) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 7969930279830390702118) (lf 16040730831) (lf 16040730831)) (lf 140204310388927)) (node (node (lf 3288473609) (lf 8043591156435308150824) (lf 3288473609) (lf 3288473609)) (node (lf 132503030800529) (lf 7305541231908302716936) (lf 132503030800529) (lf 132503030800529)) (lf 14430134423) (lf 3359035)) (node (node (lf 87970997764232) (lf 837764093523214380) (lf 87970997764232) (lf 87970997764232)) (node (lf 1532085) (lf 7010429357724455305228) (lf 1532085) (lf 1532085)) (lf 15369789603) (lf 3383707)) (node (node (lf 88255274414891845003001860) (lf 8855491096656953032756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 7305766419586253045782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438324327) (lf 116557292929096))) (node (node (node (lf 221195) (lf 1008908577555300380) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 1144042956669141064) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 8781623053369664536624) (lf 123709085573325) (lf 123709085573325)) (lf 3293449)) (node (node (lf 1204243) (lf 8633895973994342301736) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 6051252706886319079432) (lf 12282388643) (lf 12282388643)) (lf 1777879) (lf 3244363)) (node (node (lf 18143888236565) (lf 8043600170231632674868) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 7305631306099873546252) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892455) (lf 92368037019688)) (node (node (lf 8412526040113556504708) (lf 1080963973643829302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 7674737332057157451802) (lf 48933166964745) (lf 48933166964745)) (lf 140203773485231) (lf 1008922873824018516))))) (node (node (node (node (node (lf 548869) (lf 1053958870097805396) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 8855355989767643299894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101460473106039095364) (lf 7305703374689027883040) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 9372026984762097385646)) (node (node (lf 1400971) (lf 119852807815196) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 8855392030659290234956) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 7674737351848366751806) (lf 132505178579089) (lf 132505178579089)) (lf 3162383)) (node (node (lf 10134659219) (lf 954855485617012776) (lf 10134659219) (lf 10134659219)) (node (lf 3557187621) (lf 7674566185375712411656) (lf 3557187621) (lf 3557187621)) (lf 1794139) (lf 3342673)) (node (node (lf 2214846491) (lf 8855256909476329340980) (lf 2214846491) (lf 2214846491)) (node (lf 9371806279240076607646) (lf 7453250294686092181516) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13208400238163494748198) (lf 1026913083077722152))) (node (node (node (lf 1204363) (lf 1144046255808168048) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447494) (lf 8412697182392592056374) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8634004080183119200394) (lf 7305703376888051138596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1859795)) (node (node (lf 647185) (lf 981902372551442460) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 8855473099850629562452) (lf 4228243499) (lf 4228243499)) (lf 14698569923) (lf 3293467)) (node (node (lf 14295408773) (lf 9371900844932887904296) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 7231916385199915925512) (lf 100617327796375) (lf 100617327796375)) (lf 15101288655) (lf 3359079)) (node (node (lf 1564831) (lf 8265096207105371308084) (lf 1564831) (lf 1564831)) (node (lf 15235342531) (lf 6125039689778361270292) (lf 15235342531) (lf 15235342531)) (lf 131407143297191) (lf 98965106786356))) (node (node (node (lf 11074084997) (lf 1008900880973791260) (lf 11074084997) (lf 11074084997)) (node (lf 11879653543) (lf 954865381221662778) (lf 11879653543) (lf 11879653543)) (node (lf 114362968211596) (lf 8781442903887011250214) (lf 114362968211596) (lf 114362968211596)) (lf 17114783927)) (node (node (lf 1695879) (lf 6641602578033813061672) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 9371999954911015813216) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 3309867)) (node (node (lf 7896026205551422750854) (lf 7822230229749414133804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629418) (lf 7969885227341442498568) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15101272273) (lf 3506545)) (node (node (lf 15235080355) (lf 8486511179185817124916) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 6125057705276382412822) (lf 125907840311429) (lf 125907840311429)) (lf 129207851638955) (lf 1026920779659116598))) (node (node (node (lf 1630343) (lf 100060390408220) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 1053958868151468104) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 8781505956480817807402) (lf 16040714439) (lf 16040714439)) (lf 3187075)) (node (node (lf 9731940489) (lf 8855247895680004816936) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026295952) (lf 6051207670890045292552) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 135804116066455) (lf 3227973)) (node (node (lf 1269787) (lf 8265096202707324796972) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 7969660049559096819724) (lf 4228341815) (lf 4228341815)) (lf 15772442787) (lf 3539327)) (node (node (lf 125906229436579) (lf 7896044233139708969014) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 7674728322658879438870) (lf 127008023044291) (lf 127008023044291)) (lf 110621361574202983892762670) (lf 126452897726536)))) (node (node (node (node (lf 286739) (lf 1026940571136852058) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 8265096208204882935862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 7969849211738563002400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 202317723713616)) (node (node (lf 80999653353768227677749252) (lf 1026932871938015260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 9371909876321398472788) (lf 11611234445) (lf 11611234445)) (node (lf 1080978823360118928) (lf 7674737355146901635140) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3293455)) (node (node (lf 14161207443) (lf 1026913080728682536) (lf 14161207443) (lf 14161207443)) (node (lf 12148170917) (lf 7674584199774221926408) (lf 12148170917) (lf 12148170917)) (lf 14698504347) (lf 3424599)) (node (node (lf 4228112411) (lf 1008905279020531764) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 7969849200743446724620) (lf 401441) (lf 401441)) (lf 15504007335) (lf 1053934680841994280))) (node (node (node (lf 1597587) (lf 92363808899100) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 8412724203990356328502) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 8781505953182282924068) (lf 44535388921925) (lf 44535388921925)) (lf 2023543)) (node (node (lf 647215) (lf 1026940568519524380) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 9372026969911710318676) (lf 7449600047) (lf 7449600047)) (lf 5704933445) (lf 3227941)) (node (node (lf 1237015) (lf 8265123222106065813544) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 7969786148149640167432) (lf 855784546461073558) (lf 855784546461073558)) (lf 14698602655) (lf 3391851)) (node (node (lf 15100813457) (lf 9371900851529957670964) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 7969714097152671875092) (lf 1613893) (lf 1613893)) (lf 1974503) (lf 1008905281637974068))) (node (node (node (lf 13221601413) (lf 1144008871808172060) (lf 13221601413) (lf 13221601413)) (node (lf 11342749833) (lf 8043735281518988918842) (lf 11342749833) (lf 11342749833)) (node (lf 7449747535) (lf 7969849215037097885734) (lf 7449747535) (lf 7449747535)) (lf 2023641)) (node (node (lf 7600842271574581133446) (lf 7895981175048344272936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7583703085) (lf 9371981942711529554020) (lf 7583703085) (lf 7583703085)) (lf 12618104419557713788950) (lf 3522861)) (node (node (lf 10805764233) (lf 9371756731943835041836) (lf 10805764233) (lf 10805764233)) (node (lf 12819325083) (lf 5534689831825006821388) (lf 12819325083) (lf 12819325083)) (lf 123709555343520) (lf 3506547)) (node (node (lf 1351717) (lf 8486529193584326639668) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 7010510428015306260502) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 129207784521898) (lf 1080963975456096310))) (node (node (node (lf 79791760605864921497911300) (lf 1008906378532012060) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 1035951066443415624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 8781505959779352690736) (lf 62127843418185) (lf 62127843418185)) (lf 3350935)) (node (node (lf 10805715081) (lf 7527091329569755938856) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 7305586267904576503816) (lf 3959857203) (lf 3959857203)) (lf 48934106603593) (lf 3260743)) (node (node (lf 120409073901723) (lf 8265105209906579554348) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 6272586616372495335436) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 195719848542244) (lf 125353654517788)) (node (node (lf 125906229469349) (lf 8633913996089433210934) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575865442438) (lf 6125039693076896153626) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192090799) (lf 139647037456456)))) (node (node (node (node (lf 1106053) (lf 1035951066443415563) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 9371900852629469298742) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813212455107) (lf 7674737335355692335136) (lf 113813212455107) (lf 113813212455107)) (lf 16175194289)) (node (node (lf 112711552868493) (lf 963886874261880860) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 8855419056655101018196) (lf 11611185293) (lf 11611185293)) (node (lf 5839167571) (lf 8781623064364780814404) (lf 5839167571) (lf 5839167571)) (lf 3211543)) (node (node (lf 1220629) (lf 1144006672785145896) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7010510420318724866056) (lf 1499191) (lf 1499191)) (lf 745501) (lf 3318163)) (node (node (lf 10805829783) (lf 1080962874132201524) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 7969930265536739541004) (lf 5033730115) (lf 5033730115)) (lf 16577781959) (lf 94567328710700))) (node (node (node (lf 872488965) (lf 1008898681950502940) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 8486529194683838267446) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082885) (lf 7969930278730879074340) (lf 114912724082885) (lf 114912724082885)) (lf 7986798679)) (node (node (lf 1302673) (lf 1053965465221333020) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 8855446079352376918102) (lf 16040468655) (lf 16040468655)) (lf 119311307530437) (lf 3227943)) (node (node (lf 10256777044238822162438) (lf 8486511172588747358248) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220062870) (lf 7674701293364533772296) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1008926177661403294) (lf 3285391)) (node (node (lf 2885984291) (lf 8634040095779488186420) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 8781505944386189901844) (lf 55531042054213) (lf 55531042054213)) (lf 1974441) (lf 1035926877187244043))) (node (node (node (lf 7231862348606289805445) (lf 981883680853491740) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 9371909862027747311674) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 7969876236634862157862) (lf 14027448523) (lf 14027448523)) (lf 1720444884563640382)) (node (node (lf 3288473613) (lf 7527082322370501181480) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 5460866824533992112136) (lf 132503030849709) (lf 132503030849709)) (lf 135804250415303) (lf 3391797)) (node (node (lf 14563942549) (lf 8412535047308448284716) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276699) (lf 6124985642184786214924) (lf 105015911276699) (lf 105015911276699)) (lf 7181492323) (lf 3219847)) (node (node (lf 55528894341157) (lf 8634112153373526245428) (lf 55528894341157) (lf 55528894341157)) (node (lf 47833655337027) (lf 7010555464011580047382) (lf 47833655337027) (lf 47833655337027)) (lf 69826572574827) (lf 1144016568994218042))) (node (node (node (lf 11342585993) (lf 1144014369366392860) (lf 11342585993) (lf 11342585993)) (node (lf 1417261) (lf 1080990361923141704) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 7674737344151785357360) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211529)) (node (node (lf 14027071633) (lf 8264961092519480180776) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 7305604282303086018568) (lf 12148170915) (lf 12148170915)) (lf 14564384981) (lf 3490121)) (node (node (lf 981886983952621706) (lf 819754093060210740) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 140200551866543) (lf 6125039685380314759180) (lf 140200551866543) (lf 140200551866543)) (lf 15369789605) (lf 819747500218302504)) (node (node (lf 8412526040113757855906) (lf 1008906378532159542) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 7969714100451206758426) (lf 40136939708425) (lf 40136939708425)) (lf 140203773485287) (lf 1026932874287022156)))) (node (node (node (node (lf 1597573) (lf 1080989263955099748) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 8634040096878999814198) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 7305658340891777351716) (lf 129206375243971) (lf 129206375243971)) (lf 1666396739890462770)) (node (node (lf 918828891648401546) (lf 1035944469373550620) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719399) (lf 8634085149367948017748) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 8781623065464292442182) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 12147925139) (lf 8265096200508301541416) (lf 12147925139) (lf 12147925139)) (node (lf 3691307031) (lf 7674593206973476683784) (lf 3691307031) (lf 3691307031)) (lf 696397) (lf 3391845)) (node (node (lf 12819095707) (lf 8486421107193269551156) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 6272586620770541846548) (lf 14161584323) (lf 14161584323)) (lf 131407143526567) (lf 1144008872412823596))) (node (node (node (lf 2483134469) (lf 810742494416699420) (lf 2483134469) (lf 2483134469)) (node (lf 3288670217) (lf 9371981917422762115126) (lf 3288670217) (lf 3288670217)) (node (lf 114362968260804) (lf 7231916401692590342182) (lf 114362968260804) (lf 114362968260804)) (lf 2023655)) (node (node (lf 1433739) (lf 1053968763756265500) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 8634112177562782056544) (lf 12819226791) (lf 12819226791)) (lf 118761551708308) (lf 3162411)) (node (node (lf 12282224791) (lf 8855491090059883266088) (lf 12282224791) (lf 12282224791)) (node (lf 434217) (lf 7674728314962298044424) (lf 434217) (lf 434217)) (lf 1144034166482518174) (lf 3408241)) (node (node (lf 12013838499) (lf 8486484157588052852788) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 6051252714582900473878) (lf 125907840311491) (lf 125907840311491)) (lf 1630363545429098570) (lf 100064618414134))) (node (node (node (lf 581639) (lf 1053941275965161500) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 954875276826345544) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 8781587019075087368230) (lf 13893198023) (lf 13893198023)) (lf 17114783935)) (node (node (lf 5435957257) (lf 8264952085320225423400) (lf 5435957257) (lf 5435957257)) (node (lf 797232803100295312) (lf 7674476113383164837896) (lf 797232803100295312) (lf 797232803100295312)) (lf 118211661586583) (lf 3277119)) (node (node (lf 118757994446996) (lf 7896044227642150830124) (lf 118757994446996) (lf 118757994446996)) (node (lf 1532077) (lf 7231790286609372577804) (lf 1532077) (lf 1532077)) (lf 15772475619) (lf 3408255)) (node (node (lf 95119098552483) (lf 9371999930721760002100) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821732469624815622) (lf 7674701301061115166742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 69826438324303) (lf 119856096297032))) (node (node (node (lf 352267) (lf 1080966172666970140) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1144046255204073544) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 7305793463174249873470) (lf 132505178595533) (lf 132505178595533)) (lf 3326217)) (node (node (lf 1543675923) (lf 8855256902879259574312) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 6125039683181291503624) (lf 12282388627) (lf 12282388627)) (lf 15101272277) (lf 3342667)) (node (node (lf 18143888236557) (lf 8264961099116549947444) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196298414) (lf 7969714092754625363980) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 61029808365607) (lf 92368305455144)) (node (node (lf 8412526040113757855876) (lf 1144014369366540342) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933703852101) (lf 7969885237237047148570) (lf 48933703852101) (lf 48933703852101)) (lf 9372026984762366017742) (lf 1008922874092453972))))))
set_option maxRecDepth 524288 in
private def p24587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a63a4861e83271aa40c940158cd20052332c6650029343e02e8d0e9a47040c02d8d229aab01946aa4d018c823402678c08719e133b60438cec99df021c6774ce9810e33a265cc0671971334e07b8cd2884b022421240a181060282659c065196508860328220884f0224213422980ca08a2112c0650449088e0328222844f01941134275810e09d2136c08704d909be043826e84e3021c1384cb5810e32d2139c08704e50fae03383ea828f018c0a3409d8106027204dc0830135027e041809e995b02146564175810a05d20b9c08502e505e6042817887db019c1f643ef80ce0fba1f4c06707d1337e1d18cde9b5703cc6644ca580ca32926d4c56500651d6e06e875a9b4f03a404182970135356e0c7805d0642356a6d2c021005e0faa1f8c06707e1367611a8d9c9b4714ec29e8da1894214426cfc0f7091d367606e86ba965708cc5954d9b831a366618f86ba965708dc59546ff8dc21bfa6cbc085034236326cac02f00360f4203cc06100f1332e0238cca8d831b0412e493f857a1822346c05d127d02c634680b09b2703e46c8c459019d363607c886588b6033a34cc36b10c91a2e12880788d0f016405880590d0e1a2c3aa87510cea1a640358d8d0265363e30684769b1b08ac18b82209b1701fc6a54d898dd219d2336c059010219b46ba4d6d873235b2693cd270161343e1528d0e9b0f03e44a04d2d8dd61bee3ab86fa9283021c15880ce88530224214493f8636083a16dc2db019d04d60588d2d02691bb605886870d161d543a886750dda01b400383da88570224215493d927a24fc2ee89409b0b019415980ce9b07150423d4d8186421aea6bfc3211a9535f62ea8a7c9af702ec1734d79806e024a6bac44b00b20e646ba4d7780b235d61fd83dc9ae335c40584d738e0211da6b8c68b0cf201ba348c691016135be02c81349adb16f420a4d6b8d0e02c2688cd1104111d2e3ac874b0c3d23ae1b488ea9ad318641734d6780b208c401d806a9a67036c11a829f0d75347630582e68d77016469987170d76081c00780051a3934ce02c867d0d3a34ca693cd2704191b7e39b86de9acb18641714d6384ee0b7a363c7170d8d35860d183308dcf1d4437346f38dc21bca349c61705cd1a2634480b082371a4c08d4d5f816e0b7a6aec6790d09356e081813284b30d1412c4d0780ca341a6acc2b50705355e03f82589a87018402280f100f10a4e04180eb0526350a6aac2b30441341e1598d068d1f1a3c05847658e261c6c3b24d538906186a685c0e91a151a4e34987570ced354622e80ce9a3f11a429d466f81ce19ba360c0b11a3e1b0235fc7550d7d353e2a384e89a9b06e42c0820e8d6f1d4435b46798ea219e23adc05d046a1d6a6a5c05b016234b409d46dd8eba1b726a4c0cb070d1b4e36086d305a91d6e01c806a8ce719cc3ad86589a8f32c438e4d458ade345630f8d150e39350e026809a9a7301fc02e81b91a72096c35a8d2b8eae1b02693cd2b0d6d1a0602e8d388123061c0bf80b101221a1c3aa86808d67035c13f82d48cdf020c021809a8cdb1bcc058866f0d21199e35986bb0cce19b433a86f11a4d350634580b09a4f349c0374d3f8ea21bb269ec6bb0e2e1bc269dc4610a7d34e60dc82089a6f016c01b80d31a1934d60818d288cd7016c06e823f01621a1c34586670cd619d434c8d3380d6000c0994cc9808e3322341c6830da71d5c3694d318112115c0674d2f9a5a02c2694cd29016134b634c8d2b8ea21a2a694c68d19c604ca36ac66d0da9349e00383dc9a17020c68546958eaa1a52692c05b0076036c686c06b0162343433a46a58e6e1a9268ccd190d65348e0c681329a431d5435946a18eae1a82374c7550dd1347e3ab868882ef02140bb469b8d361cdc35c4d1d826601ac68dc6951a331d5433a4d178eae1a4a68ac75d0e9107fe04381fe99bb022466e4d138cda1aea397c7590e5d344635d80b10cda1a3a0ffc2bb04e107de0fb801d03fd343e0dc82069a1b1d543434d0b8096026a684c065057e341e0dd82208e87019415f81bb044519c633887429a0b012465f417b810a05ea1c0c4650a7d0dfe1c080c906fd340e2f886629a0313dc32841c7838a071c31646d78eb21b5a67fc63707b2133267ec0cd0a7933ee321865099f306fc019474d8e9a187a67bc4870c3533d631e86628e171d7438546d98ea61b62679c02d005e15a2678c1cb057a09ba677c2bb04d933b615c826e99d7108421f44938caa183c3ad875d0e79122e24580bb092533a60de828d04d9339e27184db0229330e1d18cc299cb022422f83a308551b4635987550da1338e39b869a99c30fac2cbc58d0b2e18b20e0c0c1018e00ca0dfc1bf038218b266fc06708be0fa266ec4610855336e31e86410a69336623480ce99af066c29b4cd58c7a1942669c54b19a3116c2484ccf819206c2666c63f0ca1332e03080f1049601e2664c061049e01e2663c0f505c9331615b86069987022422f8424997702241ce8cba9983116429cc06707360faa29ac539019614d265fc06101e601e265ec19b0a96116c29d4cbb886e115c2124cb988b20fa265bc1f303ce00ca65ac1c304d91c7e3ac871e9967169c6524cb18eba1d6a657c5050ca132b608981749957127424f803299530b3c3094ca785e20d9c1a34ca583860ae41144ca3859e0a02650c3d9080d) (q (ReplayFast.packedGroup 6 0x373a743c7210e813a1628186509d0716f46234c1d863a3072740cbe318a30c7c6284d038c8a340a73fc46f0c1d39f630a84909cf30224041802b003239e406080b30112020c2d98e6c89f313e47164e7b9962195a40bc36d102d39e61e8844497530224041848308852e7e2aa856e96f3095c0438b9f16f205fc0c08ba896f32e7c041808716b205f45bc4e778112021424d85109ceb00dc0354e738b1618b25f8c0bd004e39940a34b9f8106021c0428b6f17e2060c5cf4e718112021c6ed4e6f976a06045c7411b81a6046c0354e6d8922110a735cbfb181e05fc5c74e69811202146d04e678112020c2214b7f83022dfa732c64109fa1942731c2b90386088a730cd1b0265397e15981bb0482088a48cc92112320ed44834e5d88ca14e20e4c1c9039618b272dc07f053a1a3a72cc1bb0486088a696c45107320f8c69684149caf152429e4e5580ba06d43324e5388a60e642c083e29ca316041f04e4f820604d2726c231036a0762725c19f06b205ca724c6310cad391e07a8199019d391607a8e438336033a720c46707dd1fde30c8459091d1f6672087d9076e1fda720c3b907661f8a71fc431085e2d7a6fdcdfb07b538f607b80e916c91b2637086c89c77169c114408f9aba023a71cc0870576033a71bc5cb19c903fe07f810316a104d602d81349c6b09ec0dc8d569c6701540194e31817602e433086049c5f0a740db827904b5387e06680bb1c17088c6a2c01d00f106760ce810b028d34be2698bd588ca0fba366c45f0d9920760c48d2f02710ba60cf835905760df2170c2e901720b8240bc2570bae319a402c31d17a91fe62a9856e8f9716143dbc7170e391e762a98d44821304240b947718bae195a03dc7710a42147440b880509fe01ea398c49b09791b6627f8e268d9b0e8c1f5407b80f6194431184bd1c3d15c671484bc80f701ec3ce83610f6e0ce432886430f950f4e2b682838e421cc203dce2f0ff2387c1d7811707862074705807b00fe075c14186cd0db21c84186861d0ae10f2e1e5801f07a538be7158e1e9c5b19043284e2b897e38a631186509c4f126c25f4e258936130a711c64d0665130624c84c09c430bcc18a4e1f900a14843b84e1d8842144270dc3c30af53866241854e9c2f19340a083329c2b0ebc25e4e1385760e0a708c55d0ab600ca707c6210af50b6e16b82da8ff31fe429187709c1b0ebc21f4e0b82521eda704c05d0de234fc6898d4100160822703c04f01390dbe1a2836e885310a4215839d088d36fe07b8dbe9c0b0f746c4806e9c0706546564e01833603dc4324dff8abe17226fec03d07ee0f746fdcd8900d937e60ce810b02e532b62868cac9acb09346b24df7863a04ca6fac11105ea05ca6ecc0f1009237626f9c579079d37c60a384d502c937be0848da9832a05ca369c279036e1b4a2d1c5671b5116762ce85a30c5937b615a82e49bd70e9c1d2862c8d8301fc15383450d8137a6695825c9bcf08dc6874de588b20faa6f1c1b51ace34641034de188ce0faa6b4c0f91ad1377e03181a3019d377600c80789bb717ac2e64d39854a06e403f805d1a821a3c35b86c71a71376612880789baf0c6c6874dd5852a026a6e9c2b5034e363266cc1a719b1374630386051b9f157c2e74dcd8a8611d22f6c5ed019d372e37086bc9b93041c0a34dc7808e01e26e2c39f07a136de2348db69b870e6c1f44dc1865a0c943164cd9858633626dcc4651b710ec62ac85ce83bb0ec40ee4dbf8a9606c26dec31f1a4636ee34d820c9b73138c1f74db78cc235e26dac60b0b7136ce27183e89b6311642464daf8736134c1f44dad80620f3a6c9c71b0d2219d43798d929b4f10140394d9380de001c1ed4d738e3635ca6bcc2c30c0d35de1cd83f09a73081c69c825c9adf198429f4d6d8cf201ba6b5c0e90135338667086c29a9b0e541ee46d3853a1b4c12d4d3d8cc20b0c1c24713863e343c34d8d228c3f1c4c30f40e781ce01e269cc3171a6f0d0c1be4d338cf201ca1cfc3a1073e18b2693c06b1a36348a692c67900d53446689867d00d5338635b8d0e8ebb01346d3432f865e189419b47599a7a0f72343c0650d0d1d5e02e8d1081ab0174693409181aa02423aac06719c119b6228866c8ccf017c3334753831234923a8c07b1a6d096603f82588e9f02046b6474d80be3532345c0670d151d260338d928e8b06246b7473b831234ca39cc44d1aed1cde03d8d788e670a9469c406f80b201ba035c05900d501c602c807080db0164036407380b201ca103c05d040d024e03d809284b701fc12d416d80fa05b21efc05f07bd0f7602f83dc811f01ec0474411810210421edc05f07b50f8e02f83e287c3017c1f0420b80ba082a107c05d041d082602e8208841b0174106413b80b604ea09bc05b026d04e602d81388267016c099440f8102103a209c0810825097603f825c882b020420a472d8ea61d32395c7530e551c3e3a9870e8e431d4c39046cb8eb21b2a357c7510d5d1c6e3aa8d6a8ccb1d5433246f98eaa1cca372c7550df1064e37281928dc71b9437146cf8dca1b3a38cc71b0e311c4e38d87128e131c6c38446f78e361bda393c7450e591bd63a286f48cd31d7433447178eba1c9a370c6e10e751c1e37087068e2b1c5c39c46b18e2e1ac236dc7370e291ab639b86da802b1d5c00a46a98eae1ab230fc74f0c3d) (ReplayFast.packedGroup 6 0xf74057820c9a2334441064d078c560cd2120c2411a0d37f66e481649bc7118c15e85c50c05199e40d86669afb06d4117820697ef06e474b4b7f9cde2fea571cae316fe2fda53cca751afa29e253ac5d90bae29d21dcc3b9076e2412047c037011d0e0626d838099ff15cc743861099db044c74f4ca7815e02b41038c5f8d3604e262ac1b50556081a626c24d050e15e461fc1bd03f130860d08108982b18b41cf8c138ac600ca5fac397085e103a5f6c5931bc12f960e18cec95b30aac18d80d4811f034c047806a8fb31f6411a8ad897bf036c035453b88c2143c29d4bd38aca107c2e4484997a62f7c41f81d510912f7e0e881d310b52f4e414883903ae20aa300c1a3070917fe2ff80cd0c011f2e2a987f90bb21f2a5bec6210c4e091c0e38b758566088a5b9c04f01351abe2c08ea88d0b1a1435781da8f8b06d43e24b078a8e141c29b4b058a1e05d2581c34d19d12bd60c480e102692bc618b82e895cb12ac3164ae3830605f45ba4adb876e13bc6484ad98462309a40fc0c300420d3c0b9481596062c1c1f98b0490230c8439d409384fe024a405c257194d20262ec8582900f17641b58e489007037411a829f0e3604d433a800300d520060dc87568d030a9434047fd8462378a3f0c01107c51f7635b82088f8b08b475947c198260fec60a409188aa0ab403e803f01211ee637d86b48f63154c2b647af855636023d6cb5303122d3a3d5c7ab17ea06045be47ab830605f45b947858d2a04ca388c4210b911c360c68e4e8c3f187c5728ad702fe2b8a30fc61f15b6060457a461f830605f456c43b583ae15ca19bc7dd0e2213ac19b83b50b6216dc2da861f0f0a140c27e87ab08e21ff44058811102a125c1db855319fe15b438f870c8f57009400b83d100ce01940318809103e208c40683b707b22f9418f8c528f0b20043e2461f8e2213f428183b50b6a16c43ee864f09d60194031833505d61e143fe880b1022205424b861e8f0b1c4428183370fba0ed42db8806876b1c4428187850e221f8427e85030fba0cdc033806500c2009400b833f076a1f143e087c308e21f342d785b30f921f1c1e883d9076e200c59e43b58e2213f428187dd0c9e13ac19b806500c60ed419a87af0f561eb41758471092e1ee42d985af0f621ed430fc5530c3d1f863888503067a1e123eec7110fc2140c3ee481b802600147024819892e33fa403c4711012146440c4803846e314a400c4710f991f7628c87dc876b190c1da47fb89962f1a3f8c3951bf91f6660f823b18811e0632087808f4f0b443e64787845a08c4597478180ce018c24c84e8866f0cdc388c0c701861944716863d0a7915fe107869b02750cde19b80c7018613f429e43b580ca018c1798334866f13ac28184fd018e02d40338065004a005c19b84911cfa16dc30c85af0b660f441da857f0e221e9c3c1877d0f021e1c1ec83b718a51e9e03287a7047e08f460d47a780ca018458a823916111c4600b802303f707ec1b081f88aff009400b83d100ca01843f3880310361e2c1db8b19047e30fa1dac025002e0f4403083b50afe200c40d878b076e08cc11b8b268aff01842bf858107b21e0c11986f5846e2cc22bfc57f0f061e043c38497076e33fc20386f50e2115fe0338061046608dc59443b580ce01843be87e7046608dc598858116510cde31e80c7018614dc033806500c6009400b833715e22f4c19a82eb0c520bcc2d587a70fb216dc2da83d1076a1f7428c87e0876b15fc1da88150a32200a2bfc80b0a321fea1dac06707b23274647857f0c3e125c40488010baa0ed44038ceb0fe1187e31b861f19fd1f663ec87858f0a14643c047d9818a02d40308017004608bc11b8b0f1d3a16cc0fd47a780ca317c3ec8bdf0efa0cfc3d34bdf80ca018458f806718b2009400b8bde95e3019c0328061004a005c5788c5f18b22c7c3ec8be717bf0fdc62a83d10af2308411e878307b22f7a5f3c33d0ef91f660328061163e019c62c8025002e16c42db85b507a231541fb87e70fba1fb43ec85d519d61fa2578c06700c601840128017063e2bc45f48bed046e16045ef83d117ce0fdc3be85b10fcd2f7e2d685b50f152f4e0308025002e1efc3e187c117be2f4c1ec87c90b6216b43bb87c707a208dc1db8b3e97a71f043df806700c2009400b8b45046e1ddc2da87c707a23aea19bc63d00ce01940318025002e198419b8bd30f7e1f0c3e08bdf189a16c42da87c90f8e0f441ec8ebb876e323a626cbd3018a02d40308777046608dc3498b2c97bf1efc033806500c2009400b8c59163e0f641fb87c918aa16b41e84bd380ca2f4c18e831f18992f4e032806317a60c6c5ef4e7d818e02d473e4eb9803a088275bc67b0dde0fec1ed800700d93ad668d81389d670a7c3ab46678cce0822758c6270c560732757c27506be09ba756c39507ea0f6a755c1b51d530ab41044d6d9ada1c12373c6e70df93a9e0e083ea9d4b02ec05c86610c113a8e1ce84249d4314b41c34e9f8a1a05ea74ec22b04660b9c5964103831a040c09d4e9b875618b274cc0b501660e7402980329987143c6614e97854a083a74ac053079d3a4e0c8813a9767118c2e083ab084d2ec628b88a297372ec45d984cb17353a4603282230052033a747c64d0c593a362aa856c9d17066471c4e89884211121e9c55507a616fa6e7c089010e))) (q (ReplayFast.packedGroup 6 0x3ece04382b9019d09c6228839907b5072e138826d039617227d8c10b160918162e286049f5f15642e545898a063352101c2030b113eb606e806e806f00dc6934d9d88aa06d43ac4c4b8b76180a266c49709992f8e18e8c4a979f019c032806317c62f3c2c08bdc915b18a431083348f9718c43e5436f831e0dba44cc31f1b39035e45688988127035c0494fab8c8632ba694c05b1a513ea618d8c548eb316043ac86ae9d6f100401e806c9bf71ae433d806b000a08223a2ceb707f6338c3a28011000637ea386c07d0e190f3602983cc9f4f18f46574fa581ee35427d1c501097d0e4616783909f430adc7224f9f810602242224f9d810a02242884f9b9eca3dca7ccc085011202f46d14f97827a0cd27c5c6230c4a0452604cc0918da0e3c60745a58b4a18b279ec1a707053b5e3268f3c98c317bc7ca861a984b095c14045e98bd2172a5c4c6491dad2e0e0448f8a84f709ec6308b8b04fa30a213dc27b04f209fc5c4427b970609ec6124da19b423a3e22d853c894312847474f8f819a3e3a7cac2b1056e172a7c9c2b104d9357e0648d5e9f230ad416f4f8f81760b7a7c6c1bd04e53e2e1ce80329f1303341364f878b7a096a7acc0b71eb13e1615f82229f070b0c3044f8188ca0faa639cb2d18e60fdc63b4f7f8c963d9431649e39eda18b2481c36913c524064808367120523ae1b588ea9efb37c40ae4f7b98da30b413c8c649ef3043c3164f778332058a7bac0b9016e0e0a7b9c64d1dad3dc62e785ef04d93dbe280854e9edb0bdc17c80329ecb0bf47b24f6b9ece186a7b4c1a502c53d9e05c80bb0c113d9617f80329ec70b04111480380ba200a7a0c64d094a0bfc31644ed89da3d044d14f618c560cc24f3c36906d6279a604c38907163022538caa1156e13bc53846ed80be1bb27afc19b0a793b8677088e89ebb0694197442983721b0220bc4430852105c66e4f459e8a268a7adc0b9016e0e122dfc39b07d915562aa85be94f7175453d4f4f935e0ce450b4ee98e3e3ba2142cf4f050919a62aa81d705da19a27acc0bb0a7d17d61bb85f50cc53d5e242847d019d304e324862d0ac2304a7a8c3bd09851d9601881f8899f1d942674f4783c207b40194edd9ea2328a73dc33f12691cf673d873c8cd319a438e8b9e95933d1c29b4ac39dba2b0c5644f558dee1c8a7a9c503097d3d465cf8f4f8d9e1c927a6c33914553d2e74386129e93080c2c24f4788d233d2255c03109553d1619c8a0a9e8737ac1f84f4189e2262a79fc0bb0a793cf6251862c9c1b102c7064f3b867228b279cc2cf0c213cde38b873c95871754561442788c2109a79ac6250cc53cce00e80310799078e2ae81e30af539b60418089016603047364f318046073413280ce9e5f018c03081609e5b02ec29b4f2b86020c0c0194ef79dee1112794c2b104dd3c9e06685369e4b0dd41994f23873a109a69ac05b1a693c862ec84929e3f0ce45064f1d88e23c6e1da8e8719513c660198301182927261ec880890bf217c28e89c89deb075c0ea88d0946b0ce451a461d8c863a12186c61d06193a562b1862c9523012c075809a9137033477a4127824e00ca42cc39d1d29045e1d781170985214e429899b0a462162429c51b0a3a214a44cc8990a26145c44d48999522147444c4f1785f60d6a78ac62506b522b629085150a3222b2789c75f1e23177431886549e1f00746aa4f0d8e56160a785c51910dd3c262ab85dd14f53c1e28e89a69e0b14745514f038c960cd2780c51910b13a6e315835a9507148c541488f8a3e223a050c04d01412a061d48e9a911b03e416f488b911a2a04445851b11352a0628e85231501223628f85190a42223277fc3ab0ad13bf66458c8907e6320a77dc45709213be631f85aa9def10ac22b84469deb032c1c24ef38a0612f232bc63506d6195a778c3ab08553bbe11785849ddb19142d54eeb81ee1242774c73f0c1d3b9e31885d90ca93b9655585d915493b8e19f833911fd3b8619f8339120129de2eb85dd14ed3b7e1558d989dbb175c2ee8ac0954f175c2ee8aa69db7175c2ee89d89db300cc1818ed7894a18b276ac05507a13b4e19c8a2e9da30ce45134ecf867223f2766c591127d37f66fe81629d9717545544a7b87b2160a53aca7514f53b26275865083e30f1c0f8857a9d8f17647244ec587a2111a40ec05b1039248619f892089db13cc276898c9d87070c15c82749d8302e405b8275005a05ca75fc1950361181615e86049be701546f94df1834a37c2360c18f0d81366e11b8d9a9c0b0fdc70248098c62202275bc0df1d6d39e673b8e789b3308dc6cc436f854e0dba6cec29f1b3919b606f866c812700fc0494e4d80763932728c4551ca11fde07c87f69c8f0ad47234e578336395a6b2c0f91ac937de0c88df684b30a9c12c474f88a21d3a3a6c2a90e99313602a8c4c97eb112c5fa453b834214ea582c1a1160938ee1608e3a9a7b069c69e4dbf833636fa345c0f10d151cde069873699db06846764b7d8b1e2df2581c2bb16051e0627b878081cf010c0734cad834232b2678c5c319e132d615c8cb49d7b16043334daf88ca36ba75dc2fb06613aa627f86509d3f074c3fc4e9d8566089a376c6ed000200346fd4e97844e0b04159861a9cfb06ec1124e6f863e35f240dc81b0415393e06e86669c0b0e5401e8237063e01c433a86e91a42) (q (ReplayFast.packedGroup 6 0x1c148128b57055a160418f820f001e04da812cdd916be09440779025062e3c3a812c0ef020604e45a88185014602146c2846108b63f4c5b18b650c162de2811cd8520432d5c7e38feaa02f372c2659016a03f037c037501d85422d7280dc317026d40661fd83f915ae405e0ad8b668a3709e411682d488f70fec39c8d750a3611ec5b14eb99d7201e2787c2451e1e01e2364c2a904b61b242f0501588c23e827ffccdf16c1092e4008b59010e3ffc56b838f16b60ad4078901516a201f406a8757063e06d45a78b551bbe092c1438f8ea02b03c415a880116b20184042819f019e0ba418b80d50102404e2308b62900301fc4004fff80ba404c808807f00fa0c5c5ac82e916a1143602a8185031606240c38b5d169e2d4422d854709aa018c042810b0a7a14dc0ce865f0a1a0c940df8ffea0271c6c3ab8675000a2f7a808c20d01aa34840008ff2a01f08b411a8b5515ae40368058dab16c9402e8038ad7199203bc802500781ca0ab411a8fb187f62eba791c4371e451cce11682790e653a8e228844d16c62d9404488649bd310dc5af4dcb829e2d3a6c0c50f19c935ce18b8384913322645a747359b022d3a381cfb116a11c06216870116ba063c0c88b511f622d3a380c461014602ac0c286611b6e3e0c1c1860b0b7617141a1847716b237a4381447b889a11ec39a86f91a7e1c041ee8d8f0726004c1ca842d1ae62d7a23dc2a30c1a039422685e10bca16ec3298dcb07ba34fc382847b0a8214ec5a8818f031a2d745a782bf065218026e5c185072633742878b51031e06345ae8b4f057e0ca41c24d7388c20224151860d089a3a8c213850f0b762d446f9818f030e06345aa8b5d16a62d3c6b98b570b0208b42f08dcb041135ce03181850c1a039415f8329019e03bc56b823f200e1b4c7ea8b588a370034151860d01ca113402f86911ae61c1c28d500996b6401e15180e504560fec5d78b570c1a11341218b55007601bc33f87071b1e146e28d847aa00b0e3c5a9457582ce15d456b8153029e2d9c5a983f520072d7c6ec9001871e2d6a2bac1a300d20ff41fb83fb16ce2d7c5b2815109aa116c2a38df10a7a14dc00d802f021a043c32f862d0aea0f3c21b85109fff0e7c0194fc799963e761178b549df316041ca845507c539ce2c88e7296833be45a083fb19293be61f983f716992ef604d844694b3296c1b38a3e93db28e41b38a5893d70dac1b489ea89af0dac1b489ec89a3135c268862c886b136c27081c6886710bc5de843316c910be21a842f16c535b606f8d6d16f12e960c484cb0271150e226854307f211ea5c3c42f16f216f438186fb08212de62178fc696df0ccc0cf8114823304644834a85809201e252ac55f1df1240e28c851d1061210e1b589028fff285c1b38a548feb295c1b38a228fe7258c29088428fab007401883d08eeb14842918a848ed71dac3ff851b0fe51dae28c851f0fe9103659186271f3905a63b5877516f23ffa046c2570112020c0438085011a2e1c5b7840d02d21f52571cae317493ffe3c88e1b0f113e661e18f9e9ba303047cc4ba39ba217325bbc18116ed1eae3d58ba29d2b02fc05e837c9bbb02cc6ee4b238112021c2e74b13962616f459144bb89760f42528c2cf165121f63228e9490f3294443e851910f1294628e852114a13ff601784a71ff73f742884a4f8a3a146444e487b90f6145c28a887890f721ec2908a4e9c37021c04483b09abb15740f28e1a85170a2c33747379aba1cda7fcc7f90b0a073c10082529fef143c66b4ef5836a08c4105497191be27140e9894883a33bd44b881d112693fd621c80ed08ae123a68acd150ad93fce33a806a887b10f47034ff18452094a08cc8d5023220ba3b8c7711a8e2e7a7f7c55f0b953d2631c8f489dbb095c76e4fed89a6337a7d0c3a90a1610aa7cdcc210a2130ce58783fd186536b600e8dac9ec30f0c25e4f4b9f3600ca373c4691f4119667a58572899f11a42308dfe877718cc267865886db0e5c20886e707750d1e02984bc85e30db4178834696db0b7411185e98abe17a20c1c5d90c62124a0bec18302fa2db275ec2ab04192fce3118f60975f115475e4ba788d2180a5bdc45907dd2dc65b8818102fa2dea5b8cb7103062fca5d1cba316c12e765ce8b56974b2d9c5d2817f175d2e8e5d6817f17452e765ce817f174d3fae5af8b5716c211540da839507ea1d624abc02f028d07560ea898103a2255a0eac1d503a6250a342c5bd0fd500fe01f827f0d0a024a7f1c03b1fc537ee01d806c97b708d46fd4bd997b62bac1fe8bd89fd300ac1e74fe7839209b2751c4611d453f962ca822282eb141c0ba4fe3847601aa7f0c0b70196123a7efc10f028d3c8e22b8f229fb7006c7ed434985e20d227eec1a102e53f6e01783ce9fb306d41044bc786362f1a5f1c31f17c53f5e149828b03993f560e182b904413f4e0788fd185660b9a7e7c45f07460fc27e6ce0907ba3f2e00680130ead37361fc8dcc9f930b041134fc7889611da1d5c6270a220eac2134ee98bae3ba45cf4fc58c1e3a1c2b64fc3888e124420d84449f830d9410083309f7f1c9c3b14fbd9d8e351c3fc4f0d9e1a1d827ddc0551705393e14f8e4e9dc33b8419f833d1311363e0728d8e9ae301646b84fb9838e08927dbc59b0a71379e18f8de69f6b11342658eac90cb03cc03081a710c9) (ReplayFast.packedGroup 6 0x1a6c081473396d202e4227845508a62d945b08b631fde339429285af19a113a65a7818d16a215f426381b920722d7415a8b5b05862da432480cd018a02fc27483e71fb236045b185bd0e662d540df803302221d5281cc29b03220c8462f820e9fb309542fc8fee9ef315f45b3829b0092015456b8b5501be10146fd86751a423de45ac82b916ae08c47ec4f7996aa15f412a8d3716ae0acc10c8b5b053209e411d88ca9d6b06240c58ea5969e0ca45ae4d838652051c0868f789a6f06dc15282310411346668c806e8d3f03c456b803b01ea2d4c07c8b6501a202e40c4869f16ae34dc225844d16da2d8c5b0822304523f3c1158317098e3ad40354d3781a203c456b80f516a61a7c5ab8189007601fc05d80b91b062d8469b8223045208ac18b806b0ea619d4153869516ba04e4191832b098e3d0a6c1c0f516a603c456b818900fe016407c8b6501a202ec05b83fb0e8a37ec26386750cfe19e438d8707043e0aa45ae8b691b6e19843058d830a7934de01880bb07d52db6225844d16c62d8421a8fce8d3f06241528d9889430a7413c8d371aad067e15f802d0222067c3168f730c9208a20cfc0fd005e00b404284c7057e01942cf8229062e067c09b869f0de637845b08cd91b6e3a945b685c116b62d8c1c7827116a6406471e419f833e0c8c15f81c306b209d42e184a11ee605ea81bc695206e0c5c1948139169d40de2ca8ca4a067040c5a74ced80ce33b2760cd9916ad33b6819835919da11940d38e3906b2021c7258ec105d2006c017855f1efd40ce7c0802f1c9524161ff89049cdf131c15690331b5639bc5aa50338d72338c18f81389f3b08ac0798dc71f3940b60238f9ca05708ac664807916aa007c814822f16ad40a62cd8e1f07d53ffe2be86170c0d3ace03080f1019d36261fd83fd16ca2fd62a38b668a1703e45b280d1017602dc5af8e3f1d6e100433a867f0dca1c1c5fa84750a0e150429b41fb96b608fc0d4806901f605940688bdf1fc600d40028b550a1a15e47598b570376090c0fd43279b1201ca10fc07f054e3502053c13f00c60c5c224903115ae029c5b3902d043e2d84228845520522d8c5b48b5701120b04067421f828211241f78063028240c4053816520562d9456b859316d2114c5b180891ffe380410f8b56814f40c456b80a7015e11240a08317064e2d94226844b089e2d845b18b691b863f3c5af857d0b4e3adc5ab8675046e34841064327a0622b5c05380af0892050409f80631a222d84228845516c62da42a39033011214f429b8b570c8e142c19382c10c5a033c5d985c10b3e121c5d34d11862e370c5bd83e916be15f43258deb007a0c9c5ab82371a213ffe0a08fff206711ac09f831720662d74719806302a238f48148b669b0f0a7c1528b5b1b0e2d6281ac45d0cc2151c29e5033828204fc031844908a211545b18b690112198466c853d0a8e40b2818c141029e40c45b28e3316ba0c94196903316c2115475182c316d140ce6f58cb8a0630504815502d828240b40b280f320562d92817ccdf16c540b671e902b889a112c2278b6116c62da42c98fcea053029c057844907fa114422a8b6316d2022406782bd056e2d645ad81b9046a400e1038d1900e538ce1c58b529c2f0e7c7194dcd80ca3f8c0358b55006a06ec01e8033073e2d7a5bace1716e92de60c48153169d2dd680080e30732112c03080f11bb238fc5ba818b0312061c5ae8b4f16a2054c0428b6719b237345b487051a7e09c41ee84c70b0206741948b5696eb37645af80f104a2038c1cc805f089602045ba83dd1a7e1c146a08b79053634725bac46b081637642208e3f01e209442be8cc900f224145aa801d045e2dd45ab4e1787e6400a6a2c15316cd1f865ad87e116ae401c65347e1a0322d6c072823b007601bc33e86d50cea1ba43f0857d103a329e2348b68974b05445b3481d96b608ec07282a32012183473182d504f22d623f0cd7516c6118c23d8b688023351405d80310b360faa006c2390fc22d5c008800d0536029405580af053a0a84151813916b22d745b48ce3038619ec7f18ad7194e2d941fc827107c22d8c2be85c508c608a47c183751d85004637786f319c619fc5d2813702722d4c00180a300d6385c56b400d8fc22d5c0068ad701ba0ff47f186750d2a04dc09c8011015a0f6a006d029089a0fe407283db001a207470b8b52a0532d94653845516d20b047518ead87122d72653cead16be092468247e1853e0c7c3f081b51afa2da465386b90d7a348467186f30cea040c5d2813702722d445a980110006028c0c8808507b601ac5ae901915ae0b0c813c86516c9409670b8b5701de056c5428b6716be0a7c119831f204a2d546d58b651f6a1bbc3788ce31a2604dc0078206a04b0c7c0da8d7d194e1af43798eac9c2f0b1c2178b6901de018416085950492398c11182271cb2056c5ac802905fa2d5414c8b67029e09e45a782390996233c66c8e16885f405c0a78b4f204a2d6c3f08b570492405c0a78b4f204a2d6c3f08b5702b62d9c22a80ef150a2d7c1fa8ead0dde34fc6718705085e0c5c18e8b5d057e3ae2217c061026e04e407f8185032202145ae82bf10ca033c5b28461085e363a3f0c2a308aa403c2c0831f041a1ae435e8ce30de61f8409b5025a02e11546ec8b5f02b62d9c1fa8ead0dde1bc469f8ce31a26)))) (q (q (ReplayFast.packedGroup 6 0x2da2750c45b01e63a845b38547092218646764ea181e6116c1ab8b6100c200446d58b5518be2d6c1288dd91bba2d7c0678d85072a0fd415b8b5716d23e746ce435786ae007c3458ced96b6317e0ed900486af3e041ab8c558b362d5a386c01105360a8c676435788ca0fa42718b4f09b6131c7c0857d03b62d4c030801118aa2d9475e80e30b1a164c3aa8b69055a1c342bf8c5f16a22d74115902d010a0d5c08880791efe05ec05c8ea099db3acc5ad4c5f9f0215f423283e9098e138c5a7818918be2d7407188010e1a2d646768b509d7b31545b2844f1dbd317e1908c5f1d79315623283e909c6315476fcbed16d139be6898bf698ab076c5a98b4f031239ba0c2c40508022d9c6d78b5e8023069c5ae8e3318aa2d94071801116ae06140ed819703322b5c5a78edf16b9038e06f80e320493a5611b86669ab7332c5aa4c5598aa2b5c0088b571d2a2d6c14f8d5a9d2b03248054d5ba06a06845a881a716ba00445ab83211ab61a6c0088b5718aa2b5c6d58e9498ab40e462a8b4f032e38ca7d0c38d16a531560088b5706420aac0c28c551f422d4c06d8d9898ab00445ab869d1a2608dc0088b570642061406487af18aa343c06e8b5516b22d6c6b2c2871ac9219633a80728023219434a801116ba40f4719503f819602dc248503d832e10bc7d040e181c20374812cb5303b62b5a008c011034640945a748658cea40f44328ad6a07b0044123824316b62d547f2c0dd1fc53e860cb81951f422d3a432c01103b60914336d00116a503fe1f78b608023069433688651fca2da45a780ff019200447f9c59b04453f967f280b7003a01e4336cff30cda2d3a75cc03b16a9219605b80c91d7103fe5b0831703b62d4c07f8b6510ca13045ae40ff81c603fc81cc1a716b940d60d28b4e9fcb03247f250338cda2d4a812c249204937de33a86951bed40963368ff383362d4a07fc185055e11540d08b5101fe01f46944fa19a462d4243ec28705c51d5e7b983e88cdb06a410ac12f02b901a66e18b5e80471d5c38d80051fe500560e18b5900fe06ec5aa8215169e409415f81a7036615f4034903316d21154011866d16c600545b28e3d01f22d4c5ad823b0ea519b605d821d0386071415f81a70ac619b443e83848cdb172c7d0402396aa2d3c0d9802900460074067845b08c22d945b18015026301e456b40158732017c01d8d750cda1bac0988014a06716540e18b5903762d5426380310052008c8138b6109962d9c2348cd90cc2069c34f8e57206a03ea812c1c316b206ec5aa802900460aa45b4902519b1409e23383f0a04b0aa45b4829d16b6165434f4e0b8346051a6f1c1db16a60ca41c58b5c801b08ac2358249048e090c2ca8ad716b62d5401d8e0b16c20fec226901f0cea1afc37486950dca00343f09004801b2d6c16086030b7638bc5ac8ca51bc60c5c5b1839904e21054283800d169e405e1948eac801b131c5ad8065001a348c5b38b5103423ecc29b854901f5382e01d859508d6119c29c8e0b16be16ec200901f0cea1afc3728e2f16b2378c5b1843308960e5c2084e0b8582119c301420b89822d74226820b16ae0afc2be90170492382a80bc1db202e2d4a105c1db16a60184105858116d22dd45b1824b202f03c4800424b81123362105c1b503b62d4c071818900c2082c35c8ce30266092c1c780ff055a2d6c0428b6901e23362805c2511ad1219615f8ddd10c93f662608b5d045608bc11c8ddd16ae2d6c15f80f11e1e01e400e82230afa409c7e9cdd916be0e5418b82bf1d4603c40ed8b531bba06240308b7507e62d8c1ee86ef19c604cc07f8fd305be068423082da9c6f1ae435b8ce31a82372e00481328983076c719442f863a2d3a006c4cb0019076e07784c116c210bc0ed8b6916ba372c5ad82511aaf0adc34944c181de13045ab82492052007c03c44c19aae2d742608d5716ba0804077815b150a01e45b38b5f029e007c8168b4f065e2fb4190819116d223b41ff8b651cde32e26e5c4c1202e372a0edc42f16d238dc5ab846903b5372e8128dca9d2b35f45aa4e3781de38dc12480789c6f092400e82bf0446166c2ca8b61085e2da26ddcdbb0271355e23281da8f331b345b144c184a20e245ad41db81de33245aa81b5040201840cc8e8b16b20a940ed822b04a22d6c14c8e3704f2081c35a86b91a56338c6ab834309822d842178b690586033c80b80851d2a1e645a881412065130603080ef1d162d646648b5503b609445ad82a5036a08ac10081991c6e081c35a8d2b1c5e16ec8058b690b7a2d8c66f84c70d9a15f40a78b4f1fb236045a841db80c203bc7458b59054a06646648b55036a08040ad8a8500f2053c5b38b5f0032007c01a8b4f019e391c18f822f05862d6c14c820716d209e435a8feb11961aa41f481db09820edc466500b85862fb4233802b019d38de5ab831f1b951b461a2816c87cf2da4306844f01ca15f414d80cd098e0f9c5a7805b032215fc5ab82b90b422d6472d87150bc216f45b190391c6d15fe0c8805b064215fc6a08d4b0d6e003c107457f8012002c2bf451b8c1a039414d82bf05762d5c5ac900b201e2d5434086d10a350f9e1f38db2a073095439984c709c62d3c2be850f16a240ec5ad80ff00fe0a6c81c8b6515ea36fc5a9503b85360acc15a8b5716ba06e41908fd8a07303943864fd9841e) (q (ReplayFast.packedGroup 6 0xe3622480bb06de2d7410d8b5700ba042c5a8807d014a1a3c6a08d130e2a34fc2348b69071a117c22b8b6116ca160421480130d5e08ac8078b5b0a1216ec68e85e08a1300b41a68274885311241ee873907f2351456b438d82162d4403e80a50892086c5ab805d08d22da46a08d3f06de2d745b1846516c216041cc83dd027a15d21b7c36f08d20dbc087810d1ce6009c0108011019e0e34352836f0b52042c5a8818f04362d5c087810d01fa00bc01685df08522d8c3228eaf19ba2d6428386d0885300bc1b785e716c216a40858b5100fa02940c7821b16ae0174086810f004e008400880cf0bbe1a4437f838d0d4a03f4016839908523abc5ac83450a1205b2214c05d002216ec20a85070c9218b42e184288c93196c272853e8c8b01742dd85c5085310a45ac45df8022179c5b0844d16ca177c2288b628bbf177c2438489084e2ecc2f5862d09ca14f22f3c4e3204d0e361b785a902162d440c7821b16ae017403e810f021a0294058838d089a112c5b08b6309c616747e7438d86de042c5a8818f00fa029410d8b5700ba16a405880270042004422480cf16ca38f46c68b53071a2d6a2efc6030c0e170432d862c8b530084013801101a2038c067845d16c90dbe010802700220dbc2d2c0d101c6033c267c45b16c90dbe5b4810b16a2063c10d8b5700ba01f4052836f099e1a3c6a08d131a7e169426384e316c216041f180130d19169610d8b5700ba042c5a8807d014a063c267868f1a2600bc1f68b610b020c6c56c8d7d201e08dc5aa8b5b19962b5a267c10d021611542298b6116c6339c7e7436f96d2086c5ab805d021600bc2be85a50c921914325836f099e113c22a8b6519722d82267c5bb0afa2da45a8818f00fa029434780b10e2a1a942f384cf031e03f4008853f0a0e0da40b6436f82162d4410d8b57021a02940168eaf16b20c6c1b745a596d2042c5a8818f04362d5c02e807d021e043405280fd005e00b4316855f1d5e2d640dc83450b4a09742de8b630b5202c4352816d0a0e33722d4c10d021600bc227845516ca2d846738cb88b4b01f405280fd0d8a34ac352868902da1154229850716c233945b1436f831e0d9402e807d04aa0d145fb835b13de1ae435b86df1a82177c1b7421b827a086a2d0c24915ae0b6612390088437043c086802d0452086c5b082458b4216a4316421b821e043401682290b3e2da4110821b04922b5c22d8b65048a402210dc02d04421d5c01380210022033c068810f021a00b4114859f16d2115402f82210456042c5a8807d014a086c686803b0557090c5aa421b804e008400880cf030e2d4c71e8e452011029614d821b16d200b415580a50b2a08a2052c21b16d20aac2ca82ff062e086c5b485a50556029414d802d044608ac1238b5b053a0a845ac8b5d0b860ca4195862d169e044c5a882d90eaf092456b42d99a4e00ec72c8b5484371694155829b005a174c1518b5b043637fc153c2470445086e1518b5b05560a6c016821b048b091c110421b8b4a0aa45ac85c705462d6c1578b5d054e2d8415580af0156029414d80fd005a0c5c17f8329065618b45a784a902262d44122857d04360b6456b8ea11fa62d9216cc7f102662d7c6718cbb189a19ec5b28b5507f637ea122c2231cbe08ac1228b5515ae00ec69342a78b4a0aac1538b630e1a2da415782d916b91c36017802d1c76169c2e082ff1d850b66013829b004200441538b6308be033c2d282ab005e006c01682a905461c345ac8b5b0b8e391c3ab8229044216a416c826d1db2360c0ae4757854e2d8c22f85a505522d642e3802f05fe1d5a153c5a50556102c6b782ff054e2d741948f7316d20a8c5ad8b7d0b913dce5a7802f0b4e409c252819f02290a9e17f85a5055600bc15782a716d22d642d385c31d873dcc8134d918042009c0798d909adf102c2d282ab053600b41148e3b1bfd169615585a516d20aa45ac8ec3055e3faa2d2c46905560a6c0108027005a004406785a504ea2d6414e8b5b0b2a0b7630182dd04451696013829b0042004406782ab005e006c0168f2b1ade167c11486030446182416e8375203a2d6a2cfc59f0b4935be01780270042006c79582ab002212a408984a51ade2f961af8be506b50aae5ab82ab054a2d745ac834d16ae00441558b5d054a2d641568b690cc2384a7f5c34d16b93eb621a803107d93e762de8b589f0f113c22a845316ca2d845b180890e9113460718eb716be0e7c03683fb080a2d845b38b7d0b3613441f64edf889e0abc6a04dcb80ba038c11b831b1a1e1adc10f818b03222d4c5a781511b4f369c5b34d65856235925bcc2351f591a2e2338011056e3acc00c868a8a872d5c5b081b50d5e1ae467186b708aa0ab402e81db16a63a845b280e30a862d9c0a98b79169e350418f8dca8a87038c5ab8b61036a1abc35e870703b62d4c7f585430c1a37645ad4d51856e3542360c6bd1a421bcc33a83dd000e01c2171c2a91f0d096e07180110afa3af456b83fb0d822d5c15982471cbe398c748822305c62d545ac846908c206cc13b803b16d22d8c15485bd04b61b0c33c823d00dd1b0675e8ad70afa1134071805f002216045b48469056e180c6db85bb16ba3b7c4a080cf16b202140dc86c116a13b7e1558063169e06446cc4ebd8022076c1288b531bba2dd45b184611b0a3acc5ab82b70b02) (ReplayFast.packedGroup 6 0x2c45ab805d02ce3e2c5a7818d021a2d8405280fd005e004406682c3057a2d745ac8321068a0354217816d08a211342838b6316ca10ac2fe853f1a3e12946a7410b81622d5c02e8b4f031a01f40868b61014a160422a810b02622d6c070832d0a122b5c190836f16b904c608580cd021a2d840588b570b0201745a7818d01fa004415882b516b22d7481d83450642131c265874d0a122d9c35a80e30d422d94583816c8217165c02e8b4f01622d5c18f8508816300b408580b101c22d6c15982a68163167402e8b4f01620afc0988b5c816302c45b4807d00ba2d3c0c680a502ce042c2ce810d16c203f401680110452088c18b82ff0b42352c08a8b65098e132c2548b6708b6151c29b40b180fa01745a7818d014a016c085859d0162338c07e802d058208a418b81328b3b04345b08021004e004422a844d16d22d941608fa51b1a19b2085c167021a2d8402e8021004e00b4008810b057e165c2ce8221062e0bfc08a84a9094a10bc2248455019e2da43308f588b3b16745ad810b057e165c02e8b4f031a01f40868b6100b602942ca8b69049211541218ad70e362d5433a8fe28b3b00b42ce82471aa9167603e805d169e0634052810b057e165c0868b610b3a2d9422680fd062e34a22cec10b057e091c6b445978042009c00885a4821701740b38f8b005a042c0708b5b048e355417f833282172d742ca8b69021614260868b6108aa10be02e8b4f00fa06341c6c0fd014a34a2098c18d00fa016c05280fd0162338c0858132821b043402e8b4f0262043a1b7c2b505762d6c5ac80e1046a2002098c59b02610d6602e8b4f0042009c0088358826300bc09883ea86b3374c07c8b5d1b0a0c845ab43578c1618346db8b68843300f40718d6d08ee2d8c2168cc2826f0d645ac4131821a0c5c02e8b4f005a0334114810f863e2d5a086c46500ba2d3c052802f003600441f483eb098e15f40868b65021e2b5c0ed8d9101e62d4c03c8189045608646dd8b56821f043c5ad80e1005e0fac2be83e9014a04c46718bdb18a9043e0868b65005e0fac1f48021004e004408780f90e9235444a08732821b00bc1f5857d07d2029407184d316ce0d5c56b8137026210145ad869d19c60434689867b16ae01b4002820e826f00bc1f484d316ce0294098869d19c6344c202867b05ba04dc5ab42dd81c23adc10dcfb716bd0436013802d0022043c1598d850e923e1c0868b64826f08d45bc8005040d04c602e8b4f01fa131c09b410f80ba2d3c07e802f021e0acc15a82b116ae2d745ac83e907d6131c2be8e930d362fda087c05d169e029407e802f0042009c00880cf01a203d45a981891a5201f45a8811102261d52086c44b16d22d8c2d3870d05b9042e02e842e820708a41f88317098e040a06ac6a70d8e1a8c35b81b906420964165820680bb00bc0988b69021a01742f38b6080bb03540988b69056e2d6c1608b5704660b0c5ae82bd16b2375c06a813116d20b045ab805d02162d441618b5d057a2d641a281b9056e2d6c070836f019a01f405280fd005e1ad435b8d2b0d42350412e816d08a216ec10d410d82622da4087810d1ce504c606a813116b60ad415882b316ba2d645ab838d0d6a14242be831b17ed14261c686b501aa04c45ad82b316ae0ad45ae82b116b214245b0831b0e99142606a80cd1b490e360858b5101aa04c45ad82b516ba0ac45ac834505662d5c0dc836f019a029407e802f1a561a8412e816d0b7616f410dc50708562d8a098c0d502622d5c15f8eac8263035405c801b043608ac11a8130865b03842c087c5201a2d5210dc02f065a113c22a8b6504362d82196c05d01c20dbc06a810b16a201f4087810d014a00bc3478d13065a2d741b7810b16a201f406a80cd005e36cc5b0858115b10cb606682bb16b206e4357832d16c10dbe06a80cd0172042c5a8810f021a02940178021004e028c0c3818f16a62d7466c81db1c8e0afc5b48ad716b62d5c11a832d16c22ebc1fe8ba4865b138c2cb83f081ab00bc1c680d51b662d8210dc4e3197103561968b690a12009c0108011071a033c068836f16ba086c5ab810b16a202942c084550b3a2d4c0c380d48b3b03440ed8e3d0aeb40645d78ad6865b1424013802100220e3406780d106de2d7410d8b5700ba042c5a8807d021e0434052802f0c9219742dd868d16c615d419685df0c5a170c1c28b59062e05140dc8d0f0d6a1adc69586fb1a8209740b58644865b00441b7832d16b915d6008810d021e0dbc5ae865d0d1a2d8c2be859d0aea2d82346c5c1065a18b232ec649071a0dbc5ae810f021a39cc7c145758a12009c0108011071a033c068836f16ba086c5ab810b16a2029422880d5030e2d4c0ed8e3d2032199c56b40d580fa03547e683170ae919261b7866116b919162dd855f082a409c1cc8b608a130e34087810d005e14243aa8b608a13009c008838d04362d5c2848b69201e2d6c75984ce8a130434087838d04362d5c739836f16ba1984303861704662d6a196c65d065a0e121c6c21b16ae0e342328b610a12329a267c23715ad0e361c6842988ca2d821c6c45b16ca086c5ab84cf071a2d6465381b90d5e160435e86f308520e6480944cf81c6133a284d00f16b608dc7e38ad6871b112410d8b5702162d44052838d030e2d4c234846508b6076c5b48b6116ca2b5c2c090191d29))) (q (q (ReplayFast.packedGroup 6 0x117430a8cd5198902c615980b116c2088c2be80110b2a2da47c387f101c603566b48b6481630acc7f940a59c962d42051c17b16a101ee07c8d5080bb00840148019005602245b1845116c2164c75340218022009c010802f00ba2d3c0868b6101622d44088811300f6112422a8451089a2da45b18b650a1e10ac21285c10c5a196c65e853b16a63d5c16082b705862d5c5ad8b5d1d42204456b407b81622d4402e8b4f014a03f40108027002201ec05180d516d2042c23480cf02762d9471e8d9716a62bd45ad413b814603545b4810b0b2e01ec02e8b4f014a03f40b3813b16a5059e0b680a30b2e04345b081db20322b5c193810d16c2059c5ab9019004e008406a8b690dce2d6c0b681db15ae393c2be805d169e029402d807b0146165c0858d9308d202c45a8802f04e20f6c5b180130a1e1c04212416d81aa2da40b38b570042009c0b68b5303b61b9c56b823516b505b605180d516d2042c2cb807b00ba2d3c05280fd0277062409a40d58146165c03d80b116a204345b0805d169e029407e8021004e004409d8b5b1b2e2d9406a8b5303121d1456b8eb308c22d8c040813481ab035411580a3004202c45a8813b16b6365c5b2807b02ce2d5c052810d16c2160401381db1c8a03d480c8ad708c23e3c1738e5104622d8c30586f116aa1c541438f9d0bc10356051802101622d4409d8b5b1b2e2d940868b6102ce2d5c2c0859700f601745a780a501aa06245a981db0ae904ee0868b6102ce2d5c2c080a30b2e01ec02e8b4f014a0084013900f01aa06245a981db1c022b5c8038b64814701ec0b38b57021a2d8402e8b4f014a05b4051819f16d216042bf8b5d056a0aec5ad8b59201e146c3408b650d7a1bcc7298ef916c632ec5af40a3819a01ec0b38b57021a2d8402e8b4f01fa028c07180e116ca2d6c1ac82b7056204ec5b48b590d3a1604737419f80f6059c5ab805d169e029407e82c3057a2d745ac81910642362a0b6c07b02ce2d5c0588b5100ba2d3c05280fd0a1e2d8c040816d033e2da41618b5d032235fa0cfc16d01622d442878b630a0e01ec0b38b57021a2d8402e8b4f014a16042bf8d2d16ba16f415d8b5882db033403d805d169e03f405180e301c22d945ad8359056e0ac409d8b6916b21a5c37d819e80f7059c5ab810d16c201745a78011098e132c5b3807b01c603842cb8b6516b603342a38359056e0ac429b8b6916b216045fb87b9033d01ee0868b6100ba2d3c2658b67098e059c5ab80b116a20294010802700f606240c88b5316ba076c1a28ad716d205b47008b65203208dc5d7416d8a9202e475f407b80ba2d3c0b38b57063e01745a784c7014a03f40b6807b16d2042c694407b82da01745a780a501fa34a40868b6102ce2d5c2c085d301622d440178021004e004403f808100f62d645b184610a1e10ac0678f590b8e3bb20b6c16716ae02c45a8810d16c200bc00880cd02da01fc0408b5916c60af4287842b16d214fc2e385811dda01ea0b6c05d071a2d3a0b3c16d05662d6c15f8b5d02ce3e820cfc0b116a204345b085070a1e1d3c5b1416782da0ae45ac807f014a0acc5ad80e100ba2d3c02d82bf16ba064434886ff05822da406680b116a204345b08167098e132c5b38549065a335c5b185070e9d059e0b682b316b6038402e8b4f057e2d740c882b916b201fc0b3416d81622d44089811100ba2d3c05280fd0042009c01680110b2e09d40b68b690b3e042c2348229019e0c5c6a5819116ba19840cf83871eb105b613a816d0b2e04345b0805d169e03f401682a715ae0fec16c857d07c21bbc3798ce30cfe0dbc80d822086df04345b083fb045601ca16cc2a715ae04345b0802d05b109d613a8ad7054f02c45a88113005e006c0108027005a092411082230b1e3dfa13ac10d16c201745a784cb16ce131c0b6859701622d4405280fd005a00441538275031206445a98b5d0a920d141b78535070f05c41c1436f96d205b40588b51022604440868b61005a197c316858f05b30b64111434588d2198472b432d88c23fda153c10d16c20fec0588b51005e0044040800116c601b4230850f084a19fc29b842d0e0e150423a427580b634a43488687062e1bcc00382290afa1ce20b6c59701622d440868b6100ba2d3c02d80a501fa00bc0108027005a00445b28e0108b62d4c067818901e62b5c0b684c709962d9c2a385370a0e143c5b1808107321a2434386fb007a00ec2078b5f16aa10b46f9416d81622d440868b6100ba2d3c05280fd026a1bb404083f716c62d7c2878cba82cf029407e8134821702c45a8802f005a01fc0408b5902162d8a098c581201e0352085c4630b8a09d40b8842a81ab38247e583e2816304c45ae8027065a2d6c06a802100220a9c067810b16d202c45ab805d021a2d845a7866102ce11347518e3d15ae2d4c6b9873a82cf042c5b4813116ba1984013832d16b60354010801101c20a9c067805d169e063403e816700b6029407e802f00361a243508345062e0e1c1a18f2b02da045428384a51eb10d161968b5b01c210ba098c32d16b602c45ab805d169e0c84098432d82162da40588b5700ba2d3c0c680a5004e004415b85a9054e3acc6cc8ad6854f042c653413181aa03840588b57085e04345b0805d169e00840138011089211340678b6501e638f456b881116a50356070810b16d2) (ReplayFast.packedGroup 6 0x1ec30c845916d225045ac82a902222d5c0dc8259045609341048b551a4200ec33a8bdf19a62d4a12cc01101b611640888b5700ce25045ac81b90c3201ec5b480d505ce0b8415a827716ba09e435a8d2b05c609645b18b510d9a3fbc6c0427980b60a9456b4111848e0acc2cd8e9081b7044430c80db16ae091c7e840db8222186413c8b6100b62b5c06d8b6304362d7c1fb8b6104f2044430c80db16c6086c5af839500f62da41448290843710dc24740db96c2044403d8b6908aa186413c80d500b62b5c1cc821b01b62d4c14383dd0dd60a44695822b05ce0b84158827716b206e4171429188aa1d646ce81b916aa35945ac428780b62b5c1fe84910a9a2d9a10dc11100f62da41568b6108aa186413c80d500b62b5c14486671b121242088c27916c2035402d8ad700222d9407183fb089a0a1c5b18d751a7e1c140888b59010e36145ab821b0c16185c23b8b691c7e0ab41488c4d04622d52088c255050e2d8c5b0805b15ae2d941fd827900220b745ab824716fa04446c285d10d0a2da216ec0d500b62b5c6ba86f11a260a9611b8680850f2d845b2844d00b62b5c1fd80e304f2035400880891b0a2d5c16e821b054a2d6210dc0d500b62b5c00882b112820b941738063050e08ac5a78b55063e086a152c2a51d290b7e158887c85bb09e400880891b0a2d5c5b28b6100b62b5c30b8b69055a08dc148c05b15ae038c7d8428980b6133a13cc0d516c209e47c7827701aa09e422480cd1aae0b9c5b4860b05120a445ac8b55036e1b242de901284f3033406380c100b62b5c008822b049a091c5aa8b57007611a45b48eab1a4219d412d8d8d16c9096e1fd901e81ab03545ab827916c216045b4807b0c2e096c5b242798afa09e45b287f719821b34222427988ca09e216cc46b080210cc6b68397203e175433a86e5082109e602d8ad705b209345aa803b01aa2d5c115857d002214e45af8401203e19d46908fa916ba0ad413c42d981aa2d5c2be8d5716d216045b086cd05b22d943fb8cc108890b6616c82b105120b7a16cc0e31aae2da406a8b570b022d842be86cd16c6016c56b8b5905b239745af42d98b7a11ac229803d080210cc1cb836d170e15ac6da42b98d6219f213cc067019e00ac1f540d5848e0acc06a857d048e398c5ac801105722da41598e9104f22d8402d8ad716fa0fec23085cf16c616f402d8ad71cbe2d54123823d12250ae612382b30d2509e6159810284373bd401d8d1883b7071c11141879b062d7209cc4e3169d03c613c82d480b7076c5a9805b04a2400202dcced03b62d4c6ee8ea116ca038c0c38b4f0312016c078821b16d2113c665807916aa007c0af813916c240a45ab831f055a38dc6be41399d422d940c38b4f07aa04e47ec854284373a845b281db16a6004434582d916c22dd45b141878572061c0088c5f16b609446ec80f11bba086c16c8b6909aa11842718b672046356a10dc18703b62d4c5b18b7516c2136410d8b6685b3118c15b8eb2830f0084008814705ba2d940ed82d916c22d4c5ba8b63030e317c5ad8de316ae37645af80f10112038c8188ebd08c2082c7e38eb3053638220c3cb53030e1c0a16ec2d9004200440a3815316ce076c5a9900100f62da46d58b551bb2378c81042d982a62d9c66f821b05733a845b2421b96c611ac62f8b5b04a237640788b5f088238fc815890482cf05cc5a8413982a62d3c09c8d3f02ce33b2105c44d07e635320b3c44d1bb203c46658f0f16be2d5418b83f3072a3f6410583dc8273054c5a7824903b62d4c5ba8b630112017c00882b918be2d6c75980f11e1e387c2be84c11fa62d72085cb6116ae11a45b4900718be2b5a081c2471f5a3fca037c01108ca01bc15982a7021501be6978b67080a119402c8b5b00de0fc426384e3086a2d3c16e86750cfe19e434a870702ce08ac15c822902060c5c5a88139015a06445ae83570432086a15cc0e3057e0ae41608b5d16b22da40c8807f1dbd059e1128223062e0afc09c819116b901be6978b67080a038c018839307360e8c5af8b63089601bc1158e631ec62d645b4860d170d01be1cd8b5f007a0e8c5b18d2f16ce101423280e300de35b43068b690582059a153c2a7048e3a72153ce5f16aa00ec07a8b5301f22d9402c80d101723ad411e806b048e19e41118e6316da2d6410f869f1d4909d60108011098e132c5a78329028d09c611a80e11a65067e2c98b6882f72d7c01e8405046a0d5c6b6879882db2d3c0c8873482cf19fc38386750dca112c29c8b5f1c7e00f46b683971b1e10443058c4b16d104ee2ac857a822700ec15180e1175e01bc5ab867500ca1afc00882a31c5e2ebc5ac8fb316ad044616085951d21043671e866c80f701ec5ad846b021a38f4802410d96b6185422e8011021a044c79780cf010e2d640888b570b2a04ea088c23316ce044c070861508ba059c6908675071e2d4c0ed811082cf1a042be813b99aa181a089c2c31d59044656b807308060ff45af8b6107362fb2086c61508ba12445ad854d200903f644c8ad680f7185422e80f901fa15f475085950b262b5c5ab8b61091e12445fa823707fa01ec5af843716c611441cc83dd0d821bcc340867f16b201c46b28eb880f700f41ca8011046e38140388b4f0cea018c374807b00ba0f7207ec45d01f2185407e85470921042e1238e9081fb)) (q (ReplayFast.packedGroup 6 0x38e45ac81030afa1a046908675021613646d3410b80b62b5c06a800d16ae08d40118b650022001c5b0806701462d7471c8b59020615f43408d210cea00d45af807b169e06345a8808509b6134c0678f7909d1040e0518b5d00462d940038b6100b62b5c06a800d16ae134c5b3853902f5036e2718b60814701ec0038b61032204e203dc02316ca01740038b6100ce03540068b57053e016c56b823501c2004403d8b5901462d7c01e8401006a35c433a8081001634845b1820708be38e418d8b5c8147001c5b0839b00f62d64043802316ca001c5b0806701aa004405183eb1c72033c1f48b5d057a0f9a051c007085101ee0118b6500ba001c5b080d5001a2d5c14f805b15ae08d40708059002201fc0dc88011cb635042be86c70e2a19e401a8b5f07361b346f083eb16c62da406685bd0c1a09742f183691a722d7201ac03d0802407a011c07b000e2d8402d8ad701aa00345ab823501c2028c2be8cc116be00f40118d250df9008e0038b6108b2028c2be83eb07262dec01a8b6316d20044033802301b638e45ac85bd00ba10442168db109c6152c3d640e383122d4a051c03516c62da40038b6108b20044033802301b638e45ac85bd001a2d5c0dc805d01aa0a7c02d8ad7046a008434086b50d7a34ac37d86e104ba17841a1860b091e10b4209850702d6028a011c03516c6020401180d5001a2d5c14f80e1006a2d8c040805b15ae016402e800716c208d42be8cc116be00f4686402380ba03540068b57053e016c56b823501c2016401140db96ba1164008819103162d3c5a98db909c6334c2a58d030a7900d60038b610d9a15f4006800716c2035401a8b5d00ba2d5c14f80e119be131c2bf8138806b001c5b0845900ce016c56b80d5001a2d5c11a80111c722d64366857d006a1a045af8d21007a19d45bc84031fda2d9a02ec00716c2036c5b2805d01c62da4229879881b703540068b57053e038402d8ad7046a036c0b68b5d000e2d84033844f08962da41258b6281c700440038b6100ce01745b4845316c634c422480d5001a2d5c14f80e100b62b5c11a80db02da2d7471c873319bd017606a800d16ae0a7c070805b15ae08d406d816d16ba001c5b0806700ba336206dc00716c2008400880a709c6051a003c0210022001c05680e30206131c0538146800f00345ab80db16ca03f406a829f00b62b5c11a80e10042004433383fd16ce001c18b810b169e13540a3410b800e00340874007801a2d5c06d8b6501fa016c56b80d5046a0a7c1068d210cea1af437086f30216038403d8b690cce0fdc5af83fd16ce1ff40358b55000e14341f18b53098e116c6698e570c16194c2f2410b801a2d5c06d8b6501fa035414f805b15ae08d407080210022038c08184c7028e0c5c80840fd8b0203f2081c10b08a2040c5b1410b81b62d9406a800d16ae0a7c070813101f9040e06d8b6508b6016c56b810307ee36246f4848c8207036c5b280d5001a2d5c14f805b15ae08d40708baf01fb01ec5b440e381aa00345ab805b01f9036e1ea80d5001a2d5c14f805b15ae08d40708011200e042c1fd844d16d2036c5ac8087057a033c0318b4f02061da40714103832204445ae40db801a2d5c02d8ad701aa08d414f844d01c20fec333857d200e2da41ea810b0372036c5ae82c3020604445a78ddf010a02245a88b63073219847c182710b761b0c37e825d02d61052088c2c3002206345a88085103e033a081c00d16ae01fc226805b15ae0fec06a829f046a0384071c05901c5036e0068b570372036a071c71b10c9036e02d8ad707f603540068b57053e08d40709003001a0c6c5ab400d801a0afc5ae838901a900d610d85e91e45003603280d500b62b5c008800d16ca34c45b180db16c208fc01a40db801a2d94032801108b2033c015859b1bc900d60068b6500ca0354008840b08b63ecc0678b5900f62da42de803500f62da422d80d500b62b5c2488d8902260aac3bf403580f62d64070860b0da617345aa82430f21003606a82c700b62b5c06d8b61001a15f42ca8b6920120a8c30680e3047e038402d8ad704b600d4003803d00761ce45af8b550de215e40dd86d503f209dc16a40e380b62b5c33a86e908f5003606d8b6101aa0b1c02d8ad7002239645aa803b0476096c33e86d5103a00346538e90801b036c5b080d5058e39645aa805b15ae08ec01d825b0cfa1b5440e8b6901c2003430580f101c62d62078c29d01e1038e03280d5058e016c56b80111f6640043f08b5281b7016c56b859b00dd03565ad80db01aa2d5c159859b0205035602d8ad7046e04445b28b5b01b6019c06a805b15ae00440718b5504f22d6434086b51a4234ac33a828704b22d8c04480cf056e0ad45b48b5d089e372a12cc0e316aa09e45ac8b5b01aa1a0435a8d2b1a4219d4143825902222d9406d806700b62b5c008840b0896372c5ae82b5019e1e342c685930ba22da42de8790850f06e412c8b5b01b6033422f846716c62da46b182e284f309640888b6516b6036c033805b15ae00444a082df189a117c3058b5f16c600f42008d6c81c704445b28b5b01b6019c06a805b15ae0044071425982222d945ad80db00ce035402d8ad7002208ac126824716aa2d5c071c0e30cea348469b8eab16b22da4233894081c7016c56b80e31acd04465ad80db00ce035402d8ad70022) (ReplayFast.packedGroup 6 0x1c0108e3d001e0c8c195801116c2008c5aa80591c962d6202cc00701a238bc07885bb0c1618347188b688047001c71e800b169e02e405a80b300b62b5c01081bb00262d7c200820b072a3ed42be83db16ce088c2639009068a2da2008c0071c7a002c5a7818d16a2016c56b806f1c060912007c007000600f433a86bf00162d3c0c68b51000200145ab800d00122d6c05c801105d22d640078b5504863422007c1b70941000e000800516ae00340058b4f000e034402d8ad700b23434001803b1a522d5418b8022801b008403f807d014a2d62002c00b169e0a240028b55036a003433a8d21063e081a006c00516aa016c56b803b0512001c068806a800b00345ad82890002002c5a780070172016c56b8011001e00140c6818916a22d4c71e803d0cea19fc690870700ba2d848038b691a7a198418b83831a1e04da02ec00700162d3c0c48b531c7a06345a88289000202ec05a80b300b62b5c0108e0300ba01a45af82190c1a067c1ab406980aa0e6c01981b3037e0824270857d1aed0176003800b169e06245a98e3d00b6061456b403d800e002c5a7818916a600d671e80d100b62b5c75b807316be40642028b611b5e2d9a002c00d16b60a240058b4f000e034405d805b15ae016438d8d411a1a200c33a86b7000a131c039820907b215f407f400f80162d3c00380d100b62b5c03f807d01522d645a88af10d7500360058b4f000e034402d8ad701ea2d4c0c48d988013002c5a7800701ea2d4c0c480f916ca034405d805b15ae016438d8d0d0cea000c01e8073026a2d7c1fd84c71b862d82000c00b169e001c06880bb00b62b5c02c8b5d032200045ad80f916ca00245ab83210ffa003c5aa400980162d3c02d8ad7000e00045ad80f516a600345ae80d104822d5401d80350ea601ac0048df6806b016c56b824116aa00ec00382a700162d3c07c8b650322034402c822b1aaa3f540e28b590b32087c33c84d08003003402d8ad7000208ec11a806916aa06ec5ab4001800e034402d8ad700162d3c5ae819100021ebc5ab4001801a016c56b800100762d54011c1bb000e02e402e400180162d3c5ae819100b62b5c02c800701a234340068b5d00162d3c03f800100122d640118b55037a01a46fb803480d3001c05c805b15ae08ac11a822116ad00d600380d100b601ac56b402396ba016c56b800900162d3c0c8800701a20c74036400d96ba00345ab8023006a2d7c010807f16b2070c0408b63000e02d47dd8b5500120c5c0058b4f0322034402d8ad700d22d6c036c1331a363f8a034c00b000e016c07a815c806b008c0048001062e002c5a78191000e034402d8ad7006a2d6c07c8b65080239840364035804600240058b4f0322001c01a8e3d1f4100d618b800b169e1e1402d8ad70cea08fc01a402380162d3c0c8805b15ae0c5c011866b16b5004e0dd8e16801f004c38d8d411a5219d435b8003001e3adc036820f16be0fec2be853916c1004e00380f916ca002c5a780d100b62b5c03f800916b204cc6268ce316be19ec75b400d80160804197400b80160504003800d01ea016c0108df0801b002c06d8b5b001a2d5c14f805b15ae08d400584c700d219d43748d2100f6028c07e820900260f7a051c00b098e01a433a86e900f62d6c0068b57053e016c56b800701a208d45d78b691a422d9422683db0026081c18b831b1a7a2d7203dc00b00b62b5c1fe84d516cd01a602d8ad716b600345ab8235000e034403983fb021900360058007017205040068b6109be139c0e3859b04510036005814116b6001c06880b900b62b5c00686751fc62d540dd805d84860882006c6e90016050400584c7000e02e402d802109ba13946f881c71c7a4064114844d0afa0f82005c0210022051c02e8b5b0016405c5ab400b80ba2d6c0068b61004200440a380a7062e001c06880bb00b62b5c02c8201046a0a7c034858101fa2da45b280fb07f606bc03982710cea3484103853d001619843238d4116ba3aec0c7816680d301745ad829f00b62b5c11a800d16c200840088147014e0c5c00380d10fe2199c106901116be0fec69080a91c7a19d40fd8b5280bb00345b080210022051c0538317000e034402d8ad701f22d941fd802316ba0ca45ab823700e619d4690881b000e02ec05c858116d219847ff4023800e03d4719400d804200440a380a7000e02ec02d8ad7001a05446e1802301f6142c8174023804200440a3800701a202ec05a805b15ae03e46888b5b19722dec6c382a10ac2192c0c38b56801b001c02d800d1c7a0592006c00700b600340118b5a801b00345b4805b08d6004400380bb058e03ec0d7853d0cc23ab2006cb6700ba2d6c151800c80bb016c003802381ea0592006c05b15ae101423580210022051c053800701a202ec163860d01f606bc11f80730cea1be429e86530c8e0e242f28b5d0afa0c947a14007800e2d84232800716c2016c56b800d16ae01ec0118b4f03222d7400880671c722d6403486751a42379a011c0a300462d9402e800716c2019c06a800d16ae0a7c02d8ad7046a00840088147062e01a433a8d211a1e081c1068b59000a15f40438fcf1aee033c5b18b5f057a0b645b440698146008c5b2800716c2016c56b80d5001a2d5c11a803500d1028e0118b65000e2d84033805b15ae03540068b57046a038400880a316ba))))) (q (q (q (ReplayFast.packedGroup 6 0x961c9801700c2097431a80250fda1f8c03286570ec619c430882c705a21df42d880f10fcd019603380650ba617642eb87e714aa1fa2012c0c501860e6c1c2801704ba0dac0318635004a0cf41b785b10c7e0fec3c980b50ba604c2031c06700ca018c1c340b580ce019403185ab0abe1e3c2eb8e80804b0314061839b070a005c12e836b06de0e4c063806700ca181c0128823179e0c7c5f183fd07b2313c27e880c804b16e41b5833900ca018c03080250f6a02d412981e90f360b3c5eb831f187902d606280b506ad0096032802484bb0e4c00b80c501860e6c1c280b50fde209c410833d06721e543dd85b1104a0d5c19c87bb067a1e54033806500c6018412981cf03d21fe43cf871d0e4a0b3c36e86cf05020d7419b87d70a0a0d9c12e8bd90e2630f21c9c017018a030c1cd8385018e16d42d985ad0726181c1c6836b00ca0cf43c580258bb231445e74017818a0e6c06380b500ca01843e880170b6a16cc2d6877705ce0e4c3e48607072d005e1cc87bf0f8e0e6c1d98025002e0f44033806300c2058c6df802087671f4403180610a061e040b087c302521e8419f86510eee188c31f85b7097a1f243e683af0747154c1ec856d0f6e20221cdccd50733141419b43978bb21e9c37a8c4687271f3419e8792871b0cf43ca438797c62f721b7c06500c6018458b831f15d90db67d5833686b308cc585435786c20b921a4cbe317ba0c6c5e8434584762c82196c5c90b9e0af47f3415b81de056c54284c485070a0c2aa4329949e2a6c29088b283a307444b843278d9e3092192c5190a262a52191c07d1a69016e05e805a864332ac261430d98da132c63542f19dae3d2a174c2f306650b8e1c5838f17ad0b7e31682dd8952129c01942d9847a2f7a16ac19b0a9d0b2613a8132855b122430d42618ace09842e5427195862b120ffccb503fe0cc208ac1710952045212cc27104b22202155c31f18390aa6291851f11090a9e07c8490854b0b2c0e9807a8547110c5b9843e802713dc009409381261a0c35942a19086293214ec1c905310a460778dc685131aa40ec428780323fa2142c02f003e04b213cc6290c4e051408a42758bf237fa011c023057e06fa138c2590d3107ae0ef81eb0065034e0698e7484bb0d9c1a4425b9e0a229212cc36906ce21da125c5211e0109161b48878848327140d5885a843f14bc0d8421b93d627b210ccf55080d049e090812682cf18c40b34215853e38d2107c41d1ff902ae03080aa841b118c30240ed81da10f2105c3011e6108260288cf88407013c1ce843b079d07ee22b821a83f3143c66e41bf8c46341a010c02116820ff41fc83f5167d008601081bf08060ffc5a241bf991e101459e4021804232420ddc2bf044d06e616485db0c21067e2ec813082d705ac42f418f843a07320b5c16b195d062631d83d9040505ae0b589dd0c5e190c31e86410c7e26144ef89b713ae3b9c2ec87610e5626540c483d9040623920c5c5050a9d06264ca816b13ba18f431f89df13ae0f6409b85b513a1061e27f8cfb030b3f7c6e484be82f7084c19a416d88b6153a0b5c5b711ca3eac19e89848043008464d41678aae17742c241518a62033a09cc5f71bfd04de2a98ee7026b3efc40441338b9e172415e860682631cf430741138bb20052086c053097503fe086895101fe0ce44a241118bb23b1c7df8584821f09ac0e6410d8c8619447d589650a0614644b1410b86660cd415f81da82070afc11440ff82521fca07ec51d108903c62a9875f0ec21c7c3958ff881c7140c71440e183ae1c7c36b830d0add036e00586271c3903562d185ce816316547e440af815e02c448d40d19bd60fa2058c919015e0ecc48740af8772246204fc0e9013d02b60278dc4815703bc74540a9816602f40d840a78952129c65b40a5806209b413982bd17a5028e2108dda8103159c005407f80fe020458082311809020611d822d15fd01fe6018afd046a300203dc2850add01ce2f5866280df17bc2f6406d878a130a035c2f300d3049418a405d80a2011c0b0405b86ba0e0a02cc521110d00f604484611c8500d601784248047188c315833280432d042008b46802b154c7e2401389323d82008c5d50c1d003e12b82f0801b069c29e400b8842173a004c43f000f1114002c0ed0135000e2ff860708c6173a000c00b169e016c10a8001015e001c02d8ad701ea2d6c14f82a116ae2d7400280090476000c5aa40058002001c07a8b5b05422d7414e8b5905462da414f8b57015600145b0800d0cea40dc2638275068a2d9a006c035000d001600082a116ba0a745ac82a316d20a7c5ab80ab000e034405d80b300b62b5c01085a719660c8c1958f43098e373481b86748003002c5a7800701a2016c56b8001015a00340028e3c801b002c5a7805b20650016760800516c2016c56b844f16d2169c037400580162d3c003805b089a38f48194003800e02e40dd822b0446192c05a80b300b62b5c01083231c2e08fc5af80b116b5000600380b50166016c56b8021000200145ab800304560024191832b047e08f45ad8b550376004c0588b5e801308ac0058b4f000e034405c805b15ae08841138d0916aa08ec5ad80f901ea166c5b28b5316c200543a2400380162d3c00180e3000600f433e86d50cea1ba435f800b169e06345a88001000a2d5c006800916b6) (q (ReplayFast.packedGroup 6 0x9b42f54455899e12ec22a8fbd09a1067e318819e8c772c8c17841c18aca179c0e08606883f107c2e744df8baa137a30fc4710a8917e64f9853b14ce205c523417f9b9e05fa2d4ce6d04ad16962d485a482fb187c11b817c8bef116c2474411882217dc1fb8401190d10466408b3307f631fa0bfc55f082100063d5861f07ee2dc400085f902fe2e82208cb89082200ca302c40107f631c22fccbab07ee2eb22fbcb3507e62cda2e8ccdf0ba1168e7ea80b11f5d16762d1859c8bdb2c6c1fa8b18876304ec1ef83b08643123c22e83e701820c822e8ce410ba10ae615c8e4c8bd7000c2e545e9857a09b22f3c5cb0b9a022412b4345868a1e1c588823518510d166228345184517965888c3707f630d22e3c05307a102363f587db0fa61e5c3b6808d0fbd16ae2bc85c68b5308cc11b85aa8b4b169411f85a88bc7178c58f83f91635178e1fe840518b117862f08233046e2cba2f0cb21047e31122e2c5c51641177e2ef831f06362f822efc805189d176e5908c5b07f631722e3c76507a1171662b83f718b516f6685827a8b7708fc11e823718350a0e1418b9e8b572cac59885bd164916a661d8e831885169e59383f31651168e53c85a28b4b2c4c58e41318bae04c22d1ca7714fd16860668d488b3f2a947de8aac8b3b29d453e459b97622a5a29cc59b0a72175c79c896101e2257a2cdca4d14ae296c0788a5c8b33229428b8a988b2f20d428a8830864f1c7c39783271d1910d621a8a930a2e22722c9c8370a2e24ba2c6c36d133116161c486108aff175c2ee8a3c8afb285c29088768aeb342c04d84850a9d142e160866289f721bc28b8a2485a30b2c1684025804a0c5220bc50b0a32148445b433789f638642418525035e0cdc20b45578aae17747a4456185f20bdc2bd83bf078e00ca2aac897113e0f6444243c5928e14644a443c39f3235741e28f6083c73e641e18f6103c60f1223dc501098a15540ad847a8aab140425f816502c2127c0d681468343143c0d08d3a8a9b1294478454792da018c554454388e2004229cc539149114ee1b68a6a8a7325740318a4a874b0fb41d284bc85b300ec16c420b8052082a078c63701e112e664a8c750c1a325a1e6c62d073e12e41e6451b8c56127c24e83b90629139e2738a14801f21fc4608875109a003c462450d8296094a02dc0bf00b5142e54f851d114114265638519155913de27b85210a2a21b227bca0d0a2e21a2091c62b1ea20bdc091806d07b913a64e385191355139e5558aaf12d6003c52944e59bfa068c0b144dd859e2332269c4d30a32148445a44d3953a147444f445589a61dd422a44bb89761372270c4e109c7228c28e8aa089c3146429088b889bf175c567410782ca041c0b144dd950e148c45144db86d6234a26cc16f0a21135e26b8a5882fb2e740be8b7717dd133e2678a831139134e3ba889e822b0c0c08a44d189a2229428f889489a314842918a88894f129c507851d10d1133e290888e895712ac481891e8983282429188768977148428f88928957148428c88368953148428c88ba894f148478544a58a4220b2251c24b1e0e2152250c62902151226290892488f70594682854e88ef24dc28c892288eb24e428c892488cf1464483446582c20a440af44638aba049a22fc48708fe033a22cc0bb019606c222ac51f1121114e6798f4088a3072c2e6444f82be058c0228cbe86e702dc79f412b86e20dcc06741238256048a1dec3c5097e12f41de8126878b12740a88127078a131221ec53d03421442056c43f015a110a1a3c347097d10ee0d380ce8247048c01944358a42145445742ff85fe3e5a219c1ed00d510be1ea862c8823128c208436790ce14844f942a182521b6214ec2a106ce210c4ff4273839209ca104c209053910ae19f899087c70f8c18a400b84aa002a214cba70cc50db61b68cd4884b054425f436d8a060db220ac425082a33d2212c1a71e4e0df220ac661174e032456444138172333a190c2570ba1005e00b832085bf005c16f42dd802e0b72178c01705e1082600b820883d7005c0f54127802e049a06ac01701a9029e00b80a6807b005c01e4411802e304a203c01713c501be00b806e87cf005c69843e3802e385a1f0c0171c210f7e00b8b8287bb005c7b643db802e3d5a1eac0171ec90ee600b8f468767005c795439b802e3c621ccc01718290e5e00b8e8a8727005c4a0438d802e391216dc0171c71097e00b8e00819f005c0674033802e00ca0a8c0171955028e17a863d1e4901ce00b85eb1ce2028c1c680730a66097c16d8cf702a101ce2f5842101461c440e58621057601ca1c6c017019a02ec065815086db0db41b7c36f070f148428c888886df298c28e888486db14a402c42a986da0aa452f436d8a42147c44140d185e603421abc98f067e243219bc2a30136007c66e42d185a22e7a02cc05914c2145c44243279c1a155202cc51500b10b461938724855700b42554281812a110a12ec421001617342af8db684af005c2d14231802e07847a3856505bd08561de84bc83d3338410a40f18aae29ea063c2ab178e2f2a062ce870ff1030e58f8b0f045a2cb205ac3f7182d019e12b8c6280cb08c45e640638baa3ce2030c4970969009631584c2802f0db406280c307360e1400b80250b5e16dc030836b071901860318be7067a1e2c1ec8e650f05) (ReplayFast.packedGroup 6 0xa742d8800106fe0d84038831303c207b404885050ca2188402c85ff1f1a16742fc8c85176e12cc6464059812212ec05c80cd0136016422382a880e3000c1b0835d053a16c4000854106fe08ac05085ff0b3a30bc64280410a0a19446468625062a03fc0388b3b0cde09445c8827f18dd01c6038867b0db612c427a40a180060d841ae85b10002048c32886230c4a12f418a80a10cde05542a7807708b601662478e8900b1028632886210c4a0b040e1813304ea172c07c8cb504ce153c007ccc704a5000e2d8800106ba0d8400181cf03de07b41878151031613e40508dc507960f44317820f001e10d2050c35d0b62000c0a8800109f209641bf8123049e2f54050418b82a2000c18781ed03de07842d8835d06fe0d84153817f04b2048c12780a1850e0284330417f9b8a05fc1e5415180060c4c00084ff1c55024627f84c480070004048800109f216c400183af0b6a0d741bf836100a6017c2ff81290796171c12c8031073a083c2828575088611ac23e8435041a05541288c0902a2062c277866d0a710836322853e8317062c33680151519062e28a8521114d05460a884ef0b35054645585171565017e2da836106ba04a40a883ca8007000404885b1000617fc00084f906ba0dfc1b0820d04b209b43378155031605645bd80f304920944610845b1812123c216805e84db0d741b085b1000213e4106825906fe10446df826c850f31fc59983fd190509b600084f90246072e7b48dfc8247141400040038002000c048c3150c4a32ba001c0010b620d741bf83610622083412c81cb0cde000c22281230315000e0aa866f0d9a000c0c5815901e6115c247842d049209446108c0900bf017c1fa808c80bf31fc6428c2b171a2fe46248c0b00be02420c5c1550315000e3668089008a170c2e080030a0a047c3448033083e09b20e5c4f904b20dfc2088287056e173465a81cb0562094a15bc2b708ba159c099428786fe13e412c841104ea115c07c8621195d03e62e58287196a123c07c8252850f172c65a868d04a509d62e08003056d083627f857082c711a40994003841a000c10881cc82a31a042e3412381e617da050c40307ea2cd2046cc0d071e31aa000c35d06fe0d8409181cf062607840f781ed000239b405085b10bfe023412c832902a2035c267820f07a232120a8c259094e0dbc2698639076e139a050c00102460c3c0f681ef03c20d841ae80a102a2058c6e2817f87a2188420f416382c60dba0bcce89000a33aa0b1c259054e0dfc33e80051d12035a0a8c12303c207b418983211ea5028618781ed03c20d741b0817f0abe17a421085348003222c1ae8361024607bc0b1831303c207b42d88001050e02360a88f528003028424584c31c4a005c24e849f093205e406080a9011a0fc4127800082c70d8409181ef03da0784189835d02c609cc13a888a854f11441d385650ba109d619084c284e70f3c7ed83df0aca19fa0b1c1ef03da0784189835d1b9e157c44580171fb60f7c2e7827519d1048e1f28e6d02c60c543148561054e058c18a83e51cda048c2d885ff0c4a18ac1ae836104e60be417b837f07a619bc1288249058a1924024865d89a2035a324c447088a40fc07983e687a7058c18a83e51cda048c15385b106ba0d8431582f905ee0dbc32483af0652035c20b84cf1ff6102c1e946498c8a0dfc12c8e65028e10440ae84591dd50b0615b84bb0b963e5432442a786c20f947368163062a048c1ae86250c5618a4345832c82c716d41ae812907ca058c2e3820f01ad058e1f2836102c619bc03b84471df611120b1c35d0b623994094836104b20dfc0b1841106dd058e1ae85b11cca04a4160836104b2049408f83e506fe40fc0a38005088a115c153865d1dd6058a32ec5ff02ae133c29c42c182520f94736835d06c2047c0928257058219bc03b8fc3083e1a3a160c3e50b620d741b08129024a047c1608e6d04ae094c7ca84bb0cba00c4347c5b50b8d1a367ca865c8d17108406b42c1994a16a42f382c10bd5197654882e501f2111a1f2c3e5062a189432885031115104620883ef07da033405d80310cb91a2677e868919020fe463f468987ea0ffc64341c184ae070404385e68d0f051c0ae43e58252222a1d3c6cd08a20e9c1f281328387033405d85eb05ca070c12942b78b860adc32e82c104a514262a985830f6e15ba267c66d0a3209c456184cf0a1117e62fc8a688cdb19b45538ee48bf317e44b146859f7e3b1a341c6230c420eb209dc1ef02751a062b2841f814a107a33fc133019a12ea2e1c0b90176181a0e0c5ff04ae170c05f81c08ccf159433342b7856e0b9233ec24f082119e64f387f48cdb2abc7658aac8b3f01dc0d781628a8f09a420f453998220e3c637400f84b2139c2908547173e1c7438f86dd0e2e1cfc00787710a7215f4405884e8a8f230c4608fbd117d139e2cf8b9f0e3a1c7c36e873f09ce1dc42a3459f8b3e2aaa12cc2590a4219ae3ff836906d6279213ec5ff0b3a03fc6178c6704fa2e422f4c5cf0bd21722322c0c9016e1972190c62716460542136cfe1091e0334136832085eb0bd41ee80a50c8911461f58de10d9a033422846679ee21722000c37f00020964208466196720fdc644465d85ca3fc2324ccb504a517461f78f890ba11916314841f07b913461078dd10065133e2ec8abe8977))) (q (q (ReplayFast.packedGroup 6 0x86217cc2890e461c7c38c873f05f233541b684eb08e2184c1c7861e85f30a2438e8cb105f20bf42388ee714c90bf60898f1b12d10be65358f1d12d90a263d8828885ef3cdc07842f588e2060a144c3b512d106fe144864700ea01dc0a9832f037e22b419a837907aa033c23083ac85e31874445426988e23ba2035c26700de09a403585c8858310846758e890bd2007400241178a3203f2070c71f01c2045c1da42b79a760a8a156c51d10910aa676d816a854f039c6e380f3088d0a763a1833485130dec7ae427f80920f420b1c1630b9109ae5e985cb04d600ca13cc8510a3a25fa139c2330f9509b62e9832684b713ec28e825a8013164c28e800884b7144c436410f8602043a118c5530e421cac77787f88453154c4e4421d933e148c42e42178a4625e210ac0f3091d043e2b3810e831f158c0c742138aca151a106c49d042906360c6832282b705540ad41ff8bb239fa0f6c62d08c612fa093c1271c4907863ec80911619070e31384a0838304b40b2418f85fa063a0d1c42102c61c420bfc73701a505ee33c829d07b2135a0bcc1ad035e01ba0bbc16502c2065c0a3414588421c4409985c308ba0a8a01ec03d028905a62ec85851c91054610e818f1e062fcc09f8e1282873e3c30d413b91a2146446640ad890e02b2091c23f071e2bf2053ce6d111502960b4877a81231f6458d822d165101ae20d80ce804b00942e6403588b2335a012c5fd0bf6033a00bc627014e15ea004c5131069000e2cb85170a422472000c5b106ba002400b800105e6000c32080a5042e00d2004c01700020bcc1b080030b6e13e42da8025028638840f081ed08a639b4004405980d20e3c05a4017800613e4680852d01ad000e1ae8002800f134c2ea84168007000c048813b000e005c094811f0c8610cc1b082f303fe16dc2da802500b2084c12184d11cda068a02cc64300d5005e003813b0122190c2db82f306c2000c2da80251c4207b41218e6d066201647ba8dc502fe026c09140078276000c04883610c860bcc0ff85b70b6a009466a80070b1210cc08f814d066a084c1218e6d0346083c01940078c8616dc17983610b6a009471081e103da39b400b8dc5000e05da09dcfab0123000c2da8025000216dc66a863d027610541078e790a6605441b08091021a049413f80b919a22ef20a8c5b503c207b416e8569080d0246000813b004a000c2db84151cf2083c18a82a7012104ee7d38000800705ec0bc802500060d8434086430b6e05fc219811f062616a409d815082ff190c2db80251c4239b40bb417b9f56000a0bcc02500060d84340864305e616d466a8589086605fc7cf81771c42047c0a6817b041905de12182ff077101a663986050b4d000e1b080010c7a16dc0128fa71cda01a4315862906220c3c17a832d00ea1084001406980023e9c2c485b70b6a00940bb81ed00d105de0bf817702f20a1a0bbc09b1f8505161ed84428287000432682f31c4205140f081ed0c76189c0e0827902ee050c5b741a39b8a068c01980079502001c05641a38062084c0e181cc82472a04222400985e200cc1068eff07420022012c35d004900d667d8f3d09aa388a012c2890002190c2da803505e600940d1822903c207b47d58dd105ba048c16f4229806a0a24000864305e6009411481a38002190c1798e2103c207b412181a3066a18b46fc83aa804b0a2401283130002190c179822982a2085c67d8f3d029a0cca012c28900020bcc32185b50b6e388401281cf04860cc41b28454828b00047348e2103da1934179826d0462085c0a28f3d1c4507be1ec850883470b7402d8bf2814b0004035c31302a101661798e2103c207bc0f68016806b0a2400080351f56222a01ac129006a0a2400082f31c42073c0f081ef03da16dc32182430662016c00b80a4806b00d41898289000201ac1448001006a0d842db864302a204ec08f8058806b0a240008e2105e607b43218243066a0cc458181a30706033416185e7006a173209dc213042e12ea012c00106c204ec71081e103da009412d8272812302441b083150c4a0bdc17c82290c8a094c0a3815d0a62104c1c642a780ea0f72144cfa70b12222a001c361062a189431482f704520a1c0018252850f02dc79642298452040c285427f86fa10a20e1cef70096001404d843f01763bc209dc1ef1c4204ec029835d0252047c79981c3076109f65cc8b8b15c22e5c5ca9007170909d61cf8ae484db07b40f082f30c9a18ec19a83310aca051402d83b884cf01bc2e5425b879e3f6c1ef866682a30bcc19a8d6102a1095e01583d11f3d083612b841f0065070e65a8cef1f26143419740d58066108c06a415185e60cc4710835d1ab205420c5cfbd1f821f2a052c87b014a0da422a41518a1a0cd200bc51b002e18b467983e282473bfc7cd40ff8952096a052c5990a42029207ccf67055902d640a87c1080202d202bc09900ad029628a88b08143033411440018b6e0002048cbf101520572038c2890ced017e0cb8184804b009426181e103da0c8202cc5670381000e7ca82e480030d741bf80010b62000c14e80590b6a13e402f80710a0a19443118625097e0c540f6824f02c205941e8819712ad01c61b0835d0626014c28281290796171c2ba80a504f9017e2da836106ba017c28286510c46189425f831503da05fa02cc35d0006) (ReplayFast.packedGroup 6 0xbc2db85b3004500be003861d014d008e3d9833f0f11001e73281450b5a001a00bcb7b07de39040a14007805e05141b082f30002190c2d9861d00c63354170806702b205340ab8fab0146062c04c83350216008c73180350556005c1e680810a62180c25584e110f2045c20b800700ad019e30e864305e60c540f381f30aee0b7c7d580d680c7051401781230c3a049408f83e10626190c17985b31f56047c2bd8651079a09d40a6813b06660cd41b2820100c603fa02bc05700cd018e27084d300c6105a091cfab0c8600bc1798145062a15dc0f381f305be187406b40998c42070a017cfab0c86194404c81d3005e05fc2ae812303d63cca091c09903a600bc0a88d5d02cd015e11c8122805f074c2d68e65005d00d67c28f6319e900be30e888b0c8602640a881d30c3a06fc67d802f00ae0d7c0f8857b027a0a14107813f006a0a9c0ae413f86be083c2bd813f159237041d48152805f0544321809903a6187402b81f1027a0d7c0f8802f0cb9054e14b8444827b0f540dc4057837e156c0e18577027a054c0a68057006506fe1df81ef078e06e6019813d05fe3e14199417f8aba07942bd41518b6a0512088c631022105167d581d282833d6415b40f19f9e2dec07840999f56026209dc559028904e62ac85ea81e316fc21f40c58c663c447df8f08809b01346b54099813216241148166813308a404c8357013208a406285130a3203c430e815081e3190c483890b0a0607b2062c0990452002c215890e813308a400580c5013204ec2d981391271026606282290c3a03c42d984750a320262078c00b0a3208c2062c229018a187407881bf095504ee73d89c4818b190c76484710452182c170861d02760b3c06284fd028231ec669844e818b146412282290b5a092c0bf81b9018a0862125c51908ee0bd4493413b878a0cfc09d41ed89361cc41a383c107aa07b2122c2290016146430e8231924226a2114c5b503a508662388f2083a7002c32181d283df0efc1e383d483d7190c1e484b7078210ba0e9ce850651071e2ec8ad282d332b40e3400b9f56002c1b08168837f0cfc12541b9867e26aa0c5c2f3053a0ba2078c0f1123d05fe19f89ae82a30cfc4c54139867e272a078c33f134d026619f89ac80e718c42ec82310e82184411c82728017002c2b581690c3a02641ae80d70956222c078887900e6105c1688117822e05fa039c073084204e42dc409982d21874179800b01fe03c404c818b02fe0d742d784e101ae222c321856b10f2083c76e84170abe0b04210862d1daa05442f4418b89a618c40c587f88133187407884ab01fe399428e8519022e225c31981b90b5e0d7404c41b98956134c74f818b86ba1c74122867281e312ac07881d302ff08644b341698c3a002c0b3c4ab067e128a07ec0250ff103c625581d3022d031631886331519026607f836f01ae1384445851d022e1464134847111420b342af82c1075e196204bc52111b101ee03d85bb06b22c2203dc239045e08f458a4069855a0742031c68502cd01860eb81ee80571cfc3af816880173eac00580b3018216dc2488089010600ac00c856b0c3a0f44220876a80173eac00540258e3a1c7c658873f02d1004639e8f38801716dc73285b100c20bc430e800b00c600441db838680230ebc0348a63153a2a2c03d8aa3153a298c06b8025153e001c07887290e560c9c3a0846b002101ee11487270e561d8c3a0816880d30ebc1b784d30a3a225c062841701ae3a24675809719a1018e30e84e0804b3a242108ceb012e0a3c81f80248017187403085b109c2190c000800b076e0db428c8a6f14da263c4b28a73092e18dc0eb818b05d61e72005c61d05e201842d884e1075e00040058a63134e2a744b38a8b07b2154c0eb82cf0c6e1fe4284807b0e3a1c7c2e985d90baa022c38b873f15462a7c2c38ca919aa2f5467a8e89040211ac1438379037e0b94034400b89c2000400584a301320db4238806301f9031617b8542813302640eb87f90e3a1c7c658873f1dce32a42388a6a8133258c17a896c801725a453289ab064a075c2388ca90e7e1c7c365856f173e328c2a8800b1549018e0eb80c519510186732861d05e202642d880610002146426985530a420d7c125887911520bbc24b86371a290186732800102fe14640dc871d0e461c9438f870b0e121b3c39f81eb06da134c12a8cd509d6018403142558a320866290884680c7145428c8ca31e72018c12a85d319ea2064558825d1569018666a84eb0a3208641e2896f0616018210cc1d7103226c20f5ccb1095205a426941b98f6215cc27481d712e505fe000851912ea2adc56089cb14e2125c31b87b103ae1e7439183090e1212d204cc64305e210b430e822b062e16c4144827709c208645318a9d0aa61ec438e87230e3e32c438b86f70e7e06e40b48aa319aa13ac27e8a8b17aa18dc1ec8ca101e2160c204858708e62a7c2e9817f04021ff45e9826105fe07ac01980991701086628e82f919aa0db427584fd08e2134c2aa82190f610be673282f90a76299417ecee71a8e1ec217cc47105f2044c26942f988e22aa454787b109e23d5465042898002138c17c89a7153a259c14481d7059e1c9467f86cf0ba617642ea8ca315462a7c12a8cd519ea097427e81a70b9a106c29b42f99cca0be427689ab1346262c3d883d908e2)) (q (ReplayFast.packedGroup 6 0xd7c20e80ad019202dc295852f04de00740e4809b003a0f44223864f022102b61a8809f084240541af841d083202b413282b1057a186c24180d301bb18f42fa40d39d1e190431685af0ad102b6043826f003a0724056865b1d9902b6067845f0c3603ac762409f86aa144424d809f0886120c082409f86be0d541a6809f01360a8c00e848308fe185428886270c461c443318eaf0192368a04fc3550a22126c3118351015901f619581da809b23fc00089868087148c4d04039808600ec6278039024604e41178ccb185900e604780430072053c01d85df01de0d7441680e716fe36a400d80788073023c0218bb50076313c1ae8305167200e40b08bf11bf22fec03e810101a6027c636875b0cea19dc68b86a9023a0d846b5804d009e30b464181b503ba395204fc30501a6065c07a81b106c23e3c1708393052635ac04f8315003618a40a38267066d034e5da8bfb020200e45c78b7f0235023e021803b19aa0d740968057189e023c59c8155029604ec2ef8be1105a047c069817306c2357a069cbfb1cd61c4c1458c64811f010c01d8cd506ba04b402b8c4f011e31b406e8c08811f04b4021803b011e05242ef882d02521484478408f825a33541ae805700860c1401d8c4f181e04f45c780d30cf61ab404785df0681023e66a805700862e3c6fc8e6b011e38b413b8d5f1b9104f61498a91185a09dc15c82d881bb037414f81491bde2f846cd8bfa8277010c0a14139989e08cc636412d808600ec09681430bc104b66a1803b025a2c8411e8313184504b6117823706262c42091cc4f046e2ce2058c8750bb221ca055ca45147e17545214051827224f2021ccd506fe0d7466a8f5b00a2010c716807900360114705815e808f238c19c88fa8087014466a8f5b113602ac0cc8385056a01e40218047053209ec0a6833f0275014666a837f0076027415d82b50bc2048c0588051025a006c7168176825b33541bf835f013a0aec15a803b0bc2048c05881f5029a35ac13d405180a20d7c0fa85bd029902c604e80c901610146028804b0532054a091c02d003a00ec04e80c919aa0dfc7ad889b1c5a05dc32886230c42082c09684bd0af20d7c0fb40b19c5a37f204eccd5070a18047bb403b99aa00ec15f8071834e0e1201dc141027e3f5466a813d00e20c141ae8057185a3dec1b08c0900762ce441481450cde0554110831516fe03246fa4071827a050409f8fd519aa3b840388f7b029a0a643288e2d0c4618fc0588225044e323400e82610172033409c893d0c36027421c8483024501c609f8cd500ae0544038415384f605320a8c13d028204fc7ea835f029a007413d809b0ca202e431f8226829b231c19c88c880e33334112403b807631940db8c6d1ef601c47f24145838a0c540a1c155181104fe0a0813f047e08f409e8c288283333474e413f827e33341128227003a02e403c413f965e08e4588813d999a39f209dc007067a250a09cc5d90bae24ea091c43d0a69045e1ef85c88223335422d8cd11d1e3d7c2db81a5089d042e19c88d8820b001c25381050672128a082c007094e000419e84aa81ff144475882dc81fb098c09c40d582e2035206bc437197607ec2458dad07963f6c74c86d881a3317463d82351699008e01183448153116c21d40a58bc6176a020c503120d00ae05280a90082001c19c833f11da16d42d8836d13f227ec4ff86310aa603f4012802b0f620c1c1d7874b092a12bc77989f28083001c3d287a912ee0cf446a858d06d618d406889910b62264c2ec88070aa63ef40cf80250f6200443b087630ece0444020872b0ce20c6418f81b5040a076440486110e5a1aac1ca844d071e0b4c38d8665020a064a068c00712ee0cf42da88d48153001c05480d713ee03444ff858901fd034600380a9000223b406b89f7014a03444fc8073021633344fd410b800e042a068c361000e02a4052895101a216b44fd410b8a0603fe28c89f281a3001c2ec863101a1035e00380a9014a3e9c65789ff0c5e18fc4fd83610bb22544068c01106ba210a054c001014a0cf4054890d1f4e32bc48b862f0c7e0dac48883610bb2004446540a980020cf405489170b12119a05ac1a705b502a619e800101522444052836b100e1d9c371836111960e440d5882e81530cf431f80a90ca102ce0948e2a815300042818466814f18fc2dc40a5800e27f40528339132d02960008915000e0cf44fe40a3814a028c4c640a5800e0ce44fa40a3800e0004484833d13e902662f28c33080a0fe4586409181de2a12041c00712ed019e1d9835a80cb236c19c88f280c706f40fe8001187d016e241826d0c35008e011805b00c608b404884cb15d1018e58684cb15cd016e3ec823b046a1fea011c02309962f240328aea80b30c345eb405791d6240201ac0cd1af500be16a814080470244613400b88ba181a003ce651f56008c003835d05e6000406080bf017a02cc04480830032021c042800b015200bc3238cd50b1201e406880351c3616cc1b085ad05ce180c7488335029a02940be85a50ee500d605480c1016600644098dc50ede1f940d580b5091a145c73c880e805f00bc3258007004602a41798001018202fc0598019001618742d782e7092201e406885ad0032371402c87e4805f001c06080bd0046016c1798001017e02cc74886430661008e7d580070016) (ReplayFast.packedGroup 6 0x8ac01780970ca60294657863f00a6141427c8007014200ec0dd82270566027c277835d06c219ac4a982cb18d50296657862500820a440aa8314814300bc657863f09f22f5401785050456035411f823d046e02946208c1f014218642bc809481ab00bc0298505012e194c0038b4709de0d741bf866b1669025e017822b000e025c04c84f9195e14140298a230c4a18fc50b84ef147e00ec047887707b20c542328bd5033a01045dd8c5b17fe1d74148823703022b8204bc007012e0cfc4c440979f4e00be082833f000e014c13c40118a2e001c19e8011144e025c5128505005e32ba04bc007067a0cfc4be8541012d0046003833d067e25f4008863f00e732bc04b401181aa0cf4003833f12fa0264063835d13d20da42d98a2b0132031c31880070bb200441b08954805f18f4063863f01aa01cc320800714560cfc4be886d0a46280406d8a25090600ba06dc54119b5013e282804e81ab001c19e8a2881a7001c7a6407f81a6031c03f80d5018e026428c8fa700250356063807f018e146400383391f4e289203fc09900fe2692069c589018f001c51680c7067a24ca063c0011386001c79d40b38bfe35e416180fd0b41019e7d38066815b0ce400940a9935600044914087810e022405f80c11745012626280490849029e28e8012804f009c7ed40a3863a0c7c644810318b502862e285ed08060ff4629409f87da0fbc01880a0813b06bc2428f6e805f0d8401740999f4e025e0298104812b029c6574027805a009c1de8d94811701bc76340818bba120c1938f1280db20f4036851d127101fe0038f1e8047008c213407d800e3b8202ac0550b5501b603689310a2e20f2036c83d00da239c150848880db001c77140419cca006e2828fab0a9e072c65f844f003606940a34009800e002446a833911d90026003882f0a42241c0208d010252389c23d8008805716dc01540138026271c2d880608027041403389cd00da272c003897f100e263c3b186710ec21cac2ec806f03fe27144cd8013136216d40c488de80df154c2ec875f0ec21d8c38f872b0ce21ec440483f30c1d01b62db806080d318e42ec836b0021019e0278cd480c3018400388f70672237a030c007067a0cfc4bf40538a0602ca027c5030209008e0118cdc8097008425e87310701008e011835f06ba16dc2d981f6804716cc04f806f0b6e013c20e81f9202a008c02582fb1e2e0cac1b8807d0b1e18b2025d0150096189431f81bb06b5012e2d78fb880470d741af85b700462124025852901a9012e1af809f00de16dc011835d009e001c0308419023616bc025806900a613fc2a7806701ea03e2033c4ff077a32bc310820a80a7212402981d50a99014e19e8339012d012e424848301a9008e0038061013e013c20c811b0046120c22f86150c320b141bb853d1a020412011c02300c2027c037804f083a07e420c840b023616dc223804b1a7a0d6c033830300a6012403686171a7a174c2d7807f0a5a051c03d80c711fa0a0c47c407f8c4a1824657841280db185c0ae80fb00fd012e0118447013e01bc027841d03f2018480a841906be046c2db861b1bb2012c296806d017203d4040865f069618b404e810d0b5e33cc34340819e6a0d6a036c0cf1f223c542fa404b8c3616dc1af804b1eb63e42025c023088e186c6ec8061013e01bc027841d03f2046c1ad80670606014c02580f51ef9012e31284470c36376403f865102ba15240d8402380c2027c037804f083a07e41af84390cde01b4011804b0c3603ac548809b003601fa025c35f0cde046c69e835b00ce0c0c04a804b00ff051c292821f1be101b60278439013e01bc20e81f90832046c17d8f1706ea04ac069809501d6063c32582df0b16186a011c35f0cde018401180eb152204540ae866f03621524292817680470d7c04f806f0cde013c21c806106ba10740fc90150832046c2db861b1a7a019c04a804b019e01b42f9815d036215242928f810132028c01181191735018604f806f009e10641af85b7019214cc6af80610c3616bc3044061813e01bc027841d03f2069c1ad8301023614ac056404f813e046c0278061090e0324054811080c316bc027845f090603746d0835306be027c2db804f0906117c06e80611b42185430c834f058a001c1128fb9003a126c0028dc5088901863208e8e809f027c2db835f08860a8c05c80eb0c3602042f8804f1d2e088c0e283750c8e05a41ad404f86be027c1ae8443054603a407580810c3617c4294852d0ba610fc027866f011616dc07f8cad0cb60d4c316855101b601fc03d80610a3a24d2030c0610a3a237a030c51d11a20184494407f80fe20a441c88331056018631b806106d901fe03f810104820cec003887082030a9441f8339000e210206dc0db107622f4152884a81b7036c03f81ab12e60a9455e40db8a3a24da06ac51d03a10206221843f009e027c1af806f054603ac30d81010b2a03fc0b88591195a0d4c1cc406f8842103406d80810b9a03540b785ef00de117c140411b803239dc12b411182de3a6c26c410188860a8c069c0eb1ed502b621b80ac813f16dc04f40ad824e041204fc351013e108480a835f0832021c05680d305623ca430c838d1abe072431e864101cf3dbc29e40d38842106480a80d30c3610dc77940d399e239cc316863d127d02b604f8421202a)))) (q (q (ReplayFast.packedGroup 6 0x21d2054c011000e02a204cc011000e026207fc007146e0ce44e740db808a025403040a7815615fc50f40a58056027c33640438086218a043c5590b5a16cc0b14077808a01f202dc04501fe004a02acd010b7e0e92021c50319aa00f402185b100f9010e2c48042809b049c0918c9a808700f402189d5014e3eac2da8989067a23a2021c03d13b6010c3de8d01137601340d481ab0026140c0b6854f1f56340403e8caf03961894310812716f601dc10a8cc9049209441de803b016a0732026c553008600f44f0856b1a0226ec31b85030a3a004c7d58989195e188c3108127097a0d1c1d780270ada1c7439287170dc6161c2c1831b0ba617541c8816b129e098408b4043807a019c2db807c807b010c053804d1a0213fc24182d50b6e386410685af00d22ea42d98fab013a0ef401e861b0ba6059432a816b0ebe1d8402d872b11c226042ab89ce807b120c5d48617007a036c151802306c5013602a804d0216029202ac055009b029c27f80431a0216c40f18cfb009a26e401789b312f60dac024404d8086029c27f81e30b6233ec68080690456042c02689d913a6049c2a980871e1a195a043c0870551042e0858043014e049428b8caf0c46021431984ff077a32bc31184bd075e3e8c04e81e30caa124c3af876308d61c7c338854f05aa3ce430881550232033c163821104a6073c0ef85731295049602180a709fe145c06e8f610129042e2eb816b010f029c0218653010e174c06d808a80ab340402a40c19a02056c00d40438086004429188d68087214c27f80c11f5616dc2da8caf0c4612f41d780430202148c4ce82fd134104064cf806f13b1010e0608101043a010c4e9836b033d010e0898042820326044c381131305030631f8caf10a5000600081048153042c478409994260ce405440019f4e01cc04c80010022011446c40998002001c04c40018182001c00085b50b6e16c4063c0c7067226b44d589a9024e201c2a98134818f28545098a11024e04da060c08f020902be09c81e081330ce400888f0811f001c02284f91e8901ce02280071e9d01a63188633005d016617782ed13e1015600888da80a72bbc18e8b34808b014c0828169000e011427c80990a0a32bc31f835d00820dfc02a857917aa01640348b3501823222034c12902562ce202ccc831666031463f405589f20104657863f0a0a001c04c835d06fe004402980450002025402c8361090601540634059879602bc6418b33018a02f463f8b7b19010116003835d0132010427c80730202014c2828caf024a05240d7863f17aa0d842a5802104b2023c02285b307a2007c1e54045800e0d7404c837f00020b84008806d008a00bc46788f300d224b2022c05901a61372020c0010082371c03c804500e70c543128072808339940778099000201041b9416986ba001c04c800100fd059e2d78e2d07dd022606e80031ec2035c25e4085810a022201ecba905ae0a5401e40c9819233f20a0c1a7028105960bc8e1882bf046c099415d9fba000a0acc11b087d055e0ca817482a72e540508ae082a3054456e80bd1725054609c80c515bd050e0a18bfd017a2bda0a1c13902850516470833911f1050e0628af881130224001414182da047200fc2a3003e0e745de413f9eb6226c248400987ae002209ec3f3001104ee236800882730fe4004412d88e60022095c3f7001104a61fa8008824f0f64004412389e2002208fc4f300110476283853e80071444001411b8842000a08cc527000504562878002822305c4001410d857e0e12047c001011d041e0088dbc820700443a8410180020102028c65300a103fe0038a3480d72c8c03540fd964609aa07cc4710011022e28083bc8093022c0044019997e007400c8045009e012407c40fb801219e40bd866b15b6086a07cc10501d7152c020408d889a112c5a1402b8056023206ec49b0005034e2778008809700247d385051ede0b540ad804a8043008400440c780122f5401040ad8a42214203fc01100ad01be23780088007000c06e80090b6e001c03f806f12f901fe05680dd00123e9c06385050b6e16d403f8caf0c7e188c27c800701a60ce45148a190746385427b40dd8022001c00188dd067223d203fc00700063b444de406f938216d42d889bd137e01fc0378806815b000c07580ad0a3a0372075c00704b50376003800310ae0ce4436400380a60004008800281b7159c016801d04c209ac1b140d587fe0022062c3fd001103062018008817b101400440a5802201b2050c3fb0011027e1db8008812f0a142e3402b805617742ea8ad4811b2b2c26f8acc8057071c5684009802200ac0044083820e070201dc08d07120e2c6034039817a030429e402f8072000401789b480730044495402f800e0ce450e400b8b8617fc005845d03f60b22006c89b0019004619e8011000e00bc0298366805f004419f80828023001c0178097007213e419f8caf0c7e260c008897b018a05aa008c007067e00e44288011000e00e401780970ca60cfc4288caf0c7e18843d1822b0a4e01040d781ad019e00ec04a852302f225e47ca8d52807721442d981a3042d00e601784f9012e194c1158007195e1414029863f014a00ec50e8a1309de023c1ae816509ae00e201dc02f00a613e4003803b07b2027a01dc02f00a613e4003803b013f282c290886a8077) (q (ReplayFast.packedGroup 6 0x54c12681e918f1012622584bd00aa381c0a98103086206445028a031412012450340098536021425e8d01075e00947d18155035a0084050844d011a0024579805f022a2d2c0328e0702022b8421883391409019614d822b085a022c20781b304221bf43ee8b2080bf055457d8003020e080c42c811b00ca2c82020c0011a0233547af40219a02017a000ce650b6e334c000401d97d60c7418f8c89021a316a000c041008a33542db85b10b6a001c03c807f07de010c00e808d17d6028c0228cd50b6e16c42da80070082010c046807900fe0fbc010800102aa093c041408d827a049c0124083977630d418580ac808301040824073802603e44ec40418b6200bc0228cd50b6e16d4003805d092e03fc04f807900fe0fbc0d68caf0b3e188c3178073008600740108155049e020c73380cf023a0102041c3cb02022ee41858c30804301140b080970041010603a808302b20102041c02704fe0f7c0018fdd06be084c29088bf10e62174334884a80ff0fbc0a78197028e009c669802080f3001c2da85b10b6e3354022807f032e01e40218eeb09f2061c040c06300b3009402c809f011d01e606a8079098e034c03d818700b901fe00385b50b6216dc1158cd5008a01cc02180d5017a04e403c84c701a6048c1f7805d00f606b4657859f0c461894310811d1f460d1c0428155019e2bbc14d808100fe21d42918a07077a06cc1088b1b0136081c04186b9011a338c08a8d230285026e09c80bd01b203940a88b291fae026a041c29b045611e45038705077a1adc0d98211040e2c6a03fc0cf01020a6c577806f027604b40c68af70212045403f8a0906be0a8a03fc0cf05362bbc040818d15ee042403f8a03146e0ef42ec82651692173c2ff408195de014c18f82bf163501fe57782fd022e033c14d8339031a281457b83bd021208441af820b12b20934528407b8246004c02d8051067228bc17e8a3080f30354732802480a30ce45194025805e00fc02c87b1004a0142039c5b719a50056017846b075e035c00a81130266175455d406584863294123810d05322f941b1406381a60176063807280b3286c19c89b2807f02045104031851a00fa00ec03107d60072028ca23067226ea01fc05d00c500b6008809c805303bc32885b501223324707401d80ca00c40168029003a01ec3ea8f330ad616cc2da842d00fe0ecc053857900a2153c1af8d6b05c20a8c01f8b050376168c5f24051803a01ec3ea8f3300fe01941af809b0b6a16cc170835d014e01e4216856b007e089c2098082807f019400e80790366043c02c85ff00ee014413e8c7d007e30e2053c00101a601ec3ea85b500fe0d74716804c80ff01fc03d40a5814e029405e8139166901fe3ea8065003a16d403c807e814f2cdc64380c5191501fe1bf8043014e02f409c807f1669029e1bf801100ae029659c80a1191101ee032801d004201e466485b504920104087837f00fa38b407d40418042010c12485b704a201042ff807b014a12e464b8c9118ae160451e833913b102962ff813918e2324c306866d01a6047c13884f9014e020619c89b880f717fc09e80d5014a327a033c1570231019605d807b01e6019c03280b71c5a039c03d806501e6153c082407d80fa3224645813d190501f603e8c870252320203ec0d5027231fa03dc007016e38b46fe8065806202ec0328e2d07d101960d7808101ee03bc010807d0faa16cc2bc8065000e011407780f701ea02e4113807b0086027603680f900c101f60d78d0119aa01f204ccd010239020607b80ef004203a407a8031005a00a400e863f0b5a1f540718045097e0e6c104836280b30164057834480cb01942c48065035e340403ec0bb1ebd019607b80ef017600c42da87d5004216c41f5405981a2078406280c2809b00440038064808702c40338045008601f40548011008a013419c803d807a20aa026c5030022001c0228779105a1474291851700c223bc06e8caf1ec2027416a86210c7e046404a88f911f6033c0408c6111f9010e03380b1009a01cc2d88007008a010c19c8a3f00ce02c402680730a0616c402a85b51a0216dc0038045147226245228a230aa618dc0938c9b0246016c65782d50982188c3108185097e12f41a38be902420ebc26480151a2a174c05580fd00b101362db800702160dac2d885b5013203840828d010a0601540c18a21009a28ca070c5b702160dac2d885b501320e2405880070a0a32bc27c854f05aa189431081af17aa060c3e78a2110ea049c28b8c770232091c1268393039a148c50a83bd140d02661c583890162019c00380450132260c51e8a3709ae3404309873f0e8e1c640928caf0c4603841af8958824b00bc51881230a89042e2db80b100ce001c2d8810b067204940cf8a151a02140c02a8a21024e326c64381231eb6226c6bc8a33193a32bc7b7857f0c420e5c2e58a40824b042c19c80b100ce001c04c8a3d1a0201a40988a3b024a32bc43986210a46145c502811902bd049605880991a0200bc2818067000e28c4091800d1915042e05880450216026408bc03d10b9042e0588045033e26b401e88608163019c0088045095a02c419c81050a4232bc431882b0c7e0dac2db885d033e2182058c011000e12942d88007095a042c3058067020a1484657857d016218bc249410b800e0044290882d0b6e) (ReplayFast.packedGroup 5 0xdfc00084f90282003c03882bf017e069c2d8862116f61a0c0018111002636ac10580750065004e00085b719aa002c0048043027e13e4272400f81ae0d3c001400b9c5a0024021800f01e616c45bd8001002600ec60480050b6a16dc66a8cd108b632bc3118621004212f425f80d70296058c0058025099600bc00a81831571009617183891781002e0058b7b007614e4015801509960b8c5e140218012010c00780f30b6e33442d88001002630242da8cd5008a0202009c251001f00040e54005800216d42d885b719aa011400784f9007e004c0318005181209440e54005808a33542db85b10b6a003c27c803f0026018c004804300020dfc7ad889b09ca01d41288dab06be02d4002827b129a0ce44ad4013808a16dc0078caf0c42188c27c803f0012010c2d88b7b0002335425e84bf02da072c0a58dd901da08546d5842d0016004c1bf8141069e0222009c0010456302401d84cb05c62f145b58bc317822efc1578092801f16dc004804319aa40fc0828d011d1d0026716800708d600042da85b10b6e335402280210a9e00240348025004e004c02885d9011a003c0188ec70ec21cac2c185531da5003e06a800e80630e2c60c80550209009e012846b01f200fc0938123006200341c5802680632f5460c402797aa01f2010c00708d600042da85b10b6e3354022854f00420234012c073067228c407c8a3c804301142db846b0b6a00042a78cd50b62001c1d7800f0b7e30640108dd9039500861c78c78801f01ec0124001800e0004010400980b603e44f083391489000627c8cd5000200242da85b10b6e011402c805d0a2a0462004c0010b6216dc66a8d0100aa0024003889b00423aa431184bf097a0554007817b19a60292010c4590001003e00080210b6a3aa4312802700ce3354000889b019a16d42d885b706b60d7c6528031001d00262d880551a02000422480bb0b6a16dc66a8045001200dc23580d5017a010400380251136008403d8ea908d2188c25f84bd068e009c0aa8067014a2bbc5a48143055e063406c80e502a237545944041801200dc05e85b100aa000466a8317113600841a4824900a500de2db8036801316dc004803799a6010a004c5b100aa000466a80070196008400e8beb113632242248459195e11a43118c9f1f460abc0aa8121168e019c06f818d17fd00062da85b10b6e08ac66a8045000e01e40008055004201040d68caf0b3e188c31286211f4612f40aa8099010a36fc067804300122fac00e8b4701be012408a820317fe00dc0a9404980aa2d1c04280cf05363e8c09084bd0456057464c83430092022c1af821104ca2dcc1058c5b18d2))) (q (q (ReplayFast.packedGroup 4 0x761af837f00ae322200cc015009a049c00880610246003400c400f808a00046668015001638b4026801100063354036800f0bb20fbc0938c9f0b7202cc00ccc8906be015a00ac011008d003e00580451c5a00040268011199a33541af837f00ae0fbc09180d300c2036c05483c30182006c6cf80a480170d7c66a889b017601147168001009a00446668057001600d42d980090c32003c02a85bf0152034c04f8c82801f0294542807c801711a400080cb1c5a002c30d8019090211646fe400b99aa00440008057113602ec02280031c5a3334034806d00160254007804300de004c716854f01e200a405240138022235c19c88ee801f032c05d80cd08d60f9c09880871d9e05aa005c045000200b46688042801300440a24005800e0532001c00119aa01da000c0070026335400085b700163d6c0048043113604fc27c800303423fd432886230b6a0dfc0a0800f097a069c2d880b506be37b41b280451b5600140978dc900b2020402e8ae304f6125c1dd884e800b00240218cd500163d6c44d8dab000216dc09f84f900063fd432886230b6a0dfc0a0800f097a0d7c2d88d790c4202d42e581a71bda2dec002804500b2020402e827b002a049c0c1801d0156327a00ac5211095000e2db8cd500163d6c0048043113604fc32886230b6a) (ReplayFast.packedGroup 3 0x54093800f005a01842d9812303ee00240068017186a32240eb84da801f01147168001009a001c00a81270022002c002800300d2010c65786230c42003c05e80d3015201540258f6f007a024400c85b31ec201b40378012803307dc00481d71619003e00a8127000a003c2dc81f700120064009851f0152015401e81d71869006670c819b035e0d8c03582a3003e008a007c1270b6601b40378ee700261d847b0870f099a02a2005c0071c5a000466a8045199a0044026800b002a003c0b38127003202a4069801c8033003c328804519aa00047168ccd0016059c00c8623002212f41af801b01220dfc02b8dbf0149)) (q (ReplayFast.packedGroup 1 0x1c005800119aa01140028003000203aa002c04d00c2048c00680c90072223412f8c0880073334021800b1c5a000c0008cd5008a001c008804d000a) (ReplayFast.packedGroup 0 0x2780031c5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24587 : (runProg 6 (evenMask 217) (s24587,get4 s24587 0) p24587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h78 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s24587 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5456,Z917,Z917⟩,⟨Z1831,Z7398,Z1831,Z1831⟩,Z2873⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4978 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5710,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2064,Z7771,Z2064,Z2064⟩,Z3372⟩,⟨⟨(R u1 Z392 1),Z5101,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z6782,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u76 Z2281 76),Z3689⟩,⟨⟨Z657,Z5321,Z657,Z657⟩,⟨(R Z1602 u96 96),Z6952,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2632,Z4150⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,Z5478,Z964,Z964⟩,⟨Z1905,Z7496,Z1905,Z1905⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z298 u78 78),(R Z5017 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1137 7),Z5771,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2121 121),Z3443⟩,⟨⟨(R u76 Z470 76),Z5151,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,Z6814,Z1358,Z1358⟩,(R u62 (R u46 Z2367 46) 62),Z3778⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5370,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1695 65),Z7060,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2655,Z4254⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4922 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z5503,Z997,Z997⟩,⟨(R Z1973 u118 118),Z7581,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R u71 Z326 71),(R Z5051 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5844,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2186 u122 122),Z3519⟩,⟨⟨(R u76 Z529 76),Z5191,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z6859,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,Z2454,Z3828⟩,⟨⟨(R u65 Z847 65),Z5394,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z7191,Z1746,Z1746⟩,Z2757,Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4949 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R Z5664 u100 100),Z1056,Z1056⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7639,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u7 Z342 7),Z5082,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1230 u96 96),Z6727,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u111 Z2232 111),Z3613⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5230,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6894,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u121 Z2547 121),Z3883⟩,⟨⟨Z892,Z5416,Z892,Z892⟩,⟨Z1790,Z7261,Z1790,Z1790⟩,Z2848,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4578,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z5463,Z940,Z940⟩,⟨(R Z1842 u52 52),Z7440,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2877⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4995 u78 78) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1104 94),Z5716,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2076,Z7778,Z2076,Z2076⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R Z5129 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1291 28),Z6793,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u46 Z2304 46),Z3713⟩,⟨⟨(R u7 Z710 7),Z5326,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6978,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2638 u52 52),Z4168⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4904 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5483,Z969,Z969⟩,⟨Z1921,Z7518,Z1921,Z1921⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z308 7),(R Z5022 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z5782,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2128 121),Z3467⟩,⟨⟨(R u76 Z482 76),Z5158,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1384,Z6832,Z1384,Z1384⟩,(R u111 Z2430 111),Z3786⟩,⟨⟨Z758,Z5376,Z758,Z758⟩,⟨(R u65 Z1703 65),Z7070,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2659,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4931 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1006 116),(R Z5527 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1977,Z7597,Z1977,Z1977⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z330 71),Z5058,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u32 Z1191 32),Z5851,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2193,Z3525⟩,⟨⟨(R u76 Z573 76),Z5201,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6868,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u111 Z2487 111),Z3833⟩,⟨⟨(R u65 Z854 65),Z5399,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z7204,Z1758,Z1758⟩,(R (R Z2766 u118 118) u125 125),Z4350⟩⟩,⟨⟨⟨Z141,(R Z4956 u78 78),Z141,Z141⟩,⟨Z1064,(R Z5669 u100 100),Z1064,Z1064⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7669,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3319⟩,⟨⟨(R u71 Z362 71),Z5087,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1234 u96 96),Z6751,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2239,Z3642⟩,⟨⟨Z609,Z5272,Z609,Z609⟩,⟨(R u32 Z1557 32),Z6900,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2556,(R Z3927 u100 100)⟩,⟨⟨Z901,Z5423,Z901,Z901⟩,⟨(R Z1813 u100 100),Z7273,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2852,(R Z4498 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4650,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z944,Z5467,Z944,Z944⟩,⟨Z1894,Z7460,Z1894,Z1894⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z269,(R Z5007 u78 78),Z269,Z269⟩,⟨(R u94 Z1113 94),Z5761,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2081 u100 100),Z7799,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R Z5133 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1320 94),Z6802,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R (R Z2346 u110 110) u125 125),Z3721⟩,⟨⟨(R u7 Z722 7),(R Z5357 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7008,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u116 Z2644 116),Z4176⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4911 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z5489,Z973,Z973⟩,⟨Z1928,Z7542,Z1928,Z1928⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z317 7),(R Z5035 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5789,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u46 Z2147 46),Z3495⟩,⟨⟨Z506,Z5169,Z506,Z506⟩,⟨(R Z1389 u92 92),Z6838,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u111 Z2441 111),Z3805⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5383,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1720,Z7088,Z1720,Z1720⟩,(R u124 (R u116 Z2701 116) 124),Z4290⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4937 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1015 116),Z5544,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1990 7),Z7604,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z334,Z5066,Z334,Z334⟩,⟨(R u32 Z1200 32),Z5857,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2217,Z3545⟩,⟨⟨(R u76 Z579 76),(R Z5210 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u94 Z1478 94),Z6885,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2507,Z3854⟩,⟨⟨Z875,Z5404,Z875,Z875⟩,⟨(R Z1762 u100 100),Z7220,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2771 u125 125),Z4366⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4960 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1073,(R Z5690 u100 100),Z1073,Z1073⟩,⟨Z2047,Z7705,Z2047,Z2047⟩,Z3335⟩,⟨⟨(R u71 Z366 71),Z5092,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z6759,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2247,Z3649⟩,⟨⟨Z644,Z5292,Z644,Z644⟩,⟨Z1590,Z6924,Z1590,Z1590⟩,(R (R Z2585 u54 54) u58 58),(R Z4103 u78 78)⟩,⟨⟨Z909,Z5430,Z909,Z909⟩,⟨Z1817,Z7295,Z1817,Z1817⟩,Z2856,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4662,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,Z5473,Z950,Z950⟩,⟨Z1899,Z7470,Z1899,Z1899⟩,(R u116 Z2923 116)⟩,⟨⟨Z292,(R Z5013 u78 78),Z292,Z292⟩,⟨(R Z1125 u118 118),Z5767,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2112 121),Z7819,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425⟩,⟨⟨Z459,Z5138,Z459,Z459⟩,⟨(R u28 Z1343 28),Z6810,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u62 (R u46 Z2360 46) 62),Z3762⟩,⟨⟨(R u71 Z739 71),(R Z5362 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z7033,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2648 116),Z4220⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4915 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z981 28),Z5498,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1954,Z7563,Z1954,Z1954⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z321 71),(R Z5039 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5806,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2171,Z3503⟩,⟨⟨(R Z518 u12 12),Z5175,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6852,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u111 Z2450 111),Z3824⟩,⟨⟨(R u1 Z823 1),Z5387,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z7148,Z1729,Z1729⟩,(R u116 (R Z2715 u100 100) 116),Z4302⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4945 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5576,Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z7613,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u7 Z338 7),Z5078,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1220,Z6715,Z1220,Z1220⟩,Z2224,Z3566⟩,⟨⟨(R u76 Z587 76),Z5217,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1487,Z6889,Z1487,Z1487⟩,(R u121 Z2538 121),Z3875⟩,⟨⟨Z885,Z5409,Z885,Z885⟩,⟨Z1773,Z7241,Z1773,Z1773⟩,Z2830,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4969 u78 78),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1077,(R Z5701 u100 100),Z1077,Z1077⟩,⟨Z2054,Z7714,Z2054,Z2054⟩,Z3353⟩,⟨⟨(R u71 Z370 71),Z5096,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z6774,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u124 Z2274 124),Z3661⟩,⟨⟨(R Z650 u78 78),Z5316,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1597,Z6934,Z1597,Z1597⟩,(R u116 Z2602 116),Z4132⟩,⟨⟨Z913,(R Z5448 u100 100),Z913,Z913⟩,⟨Z1823,Z7362,Z1823,Z1823⟩,Z2864,Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5458,Z926,Z926⟩,⟨Z1833,Z7400,Z1833,Z1833⟩,Z2874⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4991 u78 78) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5711,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2070,Z7772,Z2070,Z2070⟩,Z3373⟩,⟨⟨(R u1 Z398 1),Z5114,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z6785,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u124 (R u76 Z2284 76) 124),Z3690⟩,⟨⟨Z663,Z5322,Z663,Z663⟩,⟨(R Z1603 u96 96),Z6955,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R Z2634 u52 52),Z4154⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4698,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,Z5480,Z966,Z966⟩,⟨Z1914,Z7497,Z1914,Z1914⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z304 7),(R Z5018 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5773,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2123 121),Z3445⟩,⟨⟨Z476,Z5152,Z476,Z476⟩,⟨Z1378,Z6817,Z1378,Z1378⟩,(R u62 (R u46 Z2368 46) 62),Z3782⟩,⟨⟨(R u71 Z748 71),Z5373,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z7061,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2656,Z4256⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4925 u78 78) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1000 116),Z5505,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7582,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u71 Z327 71),(R Z5053 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5846,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2187 u110 110) u122 122),Z3521⟩,⟨⟨Z531,Z5193,Z531,Z531⟩,⟨Z1447,Z6863,Z1447,Z1447⟩,Z2472,Z3829⟩,⟨⟨(R u65 Z849 65),Z5396,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z7193,Z1755,Z1755⟩,Z2758,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4951 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R Z5665 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z7642,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z343 7),Z5083,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1231,Z6732,Z1231,Z1231⟩,(R u111 Z2233 111),Z3619⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5248 u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),Z6895,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,(R u121 Z2548 121),Z3884⟩,⟨⟨Z894,(R Z5419 u100 100),Z894,Z894⟩,⟨Z1791,Z7264,Z1791,Z1791⟩,Z2849,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4594,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,Z5464,Z941,Z941⟩,⟨Z1871,Z7453,Z1871,Z1871⟩,Z2878⟩,⟨⟨Z247,(R Z5002 u78 78),Z247,Z247⟩,⟨Z1105,Z5754,Z1105,Z1105⟩,⟨(R Z2077 u100 100),Z7787,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R Z5130 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),Z6795,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u111 Z2332 111),Z3716⟩,⟨⟨(R u7 Z713 7),(R Z5353 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6988,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u116 Z2640 116),Z4170⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4905 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z5485,Z970,Z970⟩,⟨Z1923,Z7531,Z1923,Z1923⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z314 7),(R Z5026 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5783,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2131,Z3488⟩,⟨⟨Z486,Z5160,Z486,Z486⟩,⟨Z1385,Z6833,Z1385,Z1385⟩,(R u111 Z2431 111),Z3787⟩,⟨⟨(R u32 Z774 32),Z5377,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1704 65),Z7074,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2665,Z4274⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4932 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,(R Z5529 u100 100),Z1008,Z1008⟩,⟨(R u7 Z1981 7),Z7598,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z331 71),(R Z5061 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u32 Z1193 32),Z5853,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2198,Z3528⟩,⟨⟨(R u76 Z574 76),Z5202,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u94 Z1474 94),Z6870,(R u94 Z1474 94),(R u94 Z1474 94)⟩,(R u111 Z2489 111),Z3835⟩,⟨⟨(R u65 Z856 65),Z5400,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),Z7206,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2767 u118 118) u125 125),Z4351⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4957 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1067,(R Z5671 u100 100),Z1067,Z1067⟩,⟨Z2030,Z7698,Z2030,Z2030⟩,Z3322⟩,⟨⟨(R u71 Z363 71),Z5088,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z6753,Z1235,Z1235⟩,Z2242,Z3644⟩,⟨⟨Z615,Z5274,Z615,Z615⟩,⟨(R u32 Z1560 32),Z6902,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2560,(R Z4052 u78 78)⟩,⟨⟨Z902,Z5425,Z902,Z902⟩,⟨(R Z1814 u100 100),Z7274,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2853,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4652,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z945,Z5468,Z945,Z945⟩,⟨Z1895,Z7461,Z1895,Z1895⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z270,(R Z5009 u78 78),Z270,Z270⟩,⟨Z1114,Z5762,Z1114,Z1114⟩,⟨(R Z2082 u100 100),Z7802,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3413⟩,⟨⟨(R u65 Z431 65),(R Z5134 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1331 94),Z6806,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u62 (R u46 Z2351 46) 62),Z3722⟩,⟨⟨(R Z728 u47 47),(R Z5358 u100 100),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1659,Z7017,Z1659,Z1659⟩,(R u116 Z2645 116),Z4178⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4912 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z975 28),Z5491,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1931,Z7547,Z1931,Z1931⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z318 71),(R Z5036 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5793,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2151,Z3498⟩,⟨⟨(R Z514 u12 12),Z5171,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1390 u92 92),Z6848,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u111 Z2443 111),Z3818⟩,⟨⟨Z811,Z5384,Z811,Z811⟩,⟨Z1723,Z7091,Z1723,Z1723⟩,(R u124 (R u116 Z2703 116) 124),Z4292⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4941 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1017 u92 92),Z5548,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),Z7605,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3211⟩,⟨⟨(R u7 Z335 7),Z5073,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1202 32),Z5859,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u111 Z2220 111),Z3546⟩,⟨⟨(R u76 Z581 76),Z5212,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u94 Z1479 94),Z6886,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨Z877,Z5405,Z877,Z877⟩,⟨(R Z1764 u100 100),Z7222,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2825,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4961 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1074,(R Z5692 u100 100),Z1074,Z1074⟩,⟨Z2049,Z7707,Z2049,Z2049⟩,Z3341⟩,⟨⟨(R u71 Z367 71),Z5093,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),Z6760,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2253,Z3651⟩,⟨⟨(R Z646 u78 78),Z5293,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1591,Z6925,Z1591,Z1591⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4108 u78 78)⟩,⟨⟨Z910,(R Z5444 u100 100),Z910,Z910⟩,⟨Z1819,Z7299,Z1819,Z1819⟩,Z2858,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z5475,Z952,Z952⟩,⟨Z1900,Z7490,Z1900,Z1900⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R Z294 u78 78),(R Z5014 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1129,Z5768,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z7823,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R Z461 u12 12),Z5142,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1346 28),Z6811,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u62 (R u46 Z2362 46) 62),Z3763⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5366,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1689 65),Z7039,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2649 116),Z4234⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4916 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,Z5499,Z982,Z982⟩,⟨Z1957,Z7567,Z1957,Z1957⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z322 71),(R Z5041 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5813,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2177,Z3505⟩,⟨⟨Z519,Z5183,Z519,Z519⟩,⟨(R u28 Z1396 28),Z6855,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u111 Z2451 111),Z3825⟩,⟨⟨(R u65 Z840 65),Z5389,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,Z7154,Z1735,Z1735⟩,Z2719,Z4310⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4946 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5580,Z1046,Z1046⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7614,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u7 Z339 7),Z5079,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z6716,Z1224,Z1224⟩,(R u111 Z2226 111),Z3585⟩,⟨⟨(R u76 Z590 76),Z5219,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1499 u125 125),Z6890,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2541 121),Z3880⟩,⟨⟨Z887,Z5411,Z887,Z887⟩,⟨Z1787,Z7244,Z1787,Z1787⟩,Z2832,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4971 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5702 u100 100),Z1079,Z1079⟩,⟨Z2055,Z7723,Z2055,Z2055⟩,Z3355⟩,⟨⟨Z386,Z5097,Z386,Z386⟩,⟨(R u121 Z1274 121),Z6775,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u76 Z2275 76),Z3663⟩,⟨⟨Z651,Z5318,Z651,Z651⟩,⟨Z1598,Z6938,Z1598,Z1598⟩,(R (R Z2611 u118 118) u122 122),Z4136⟩,⟨⟨Z914,(R Z5449 u100 100),Z914,Z914⟩,⟨Z1825,Z7366,Z1825,Z1825⟩,Z2865,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4571,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z5459,Z935,Z935⟩,⟨Z1836,Z7412,Z1836,Z1836⟩,Z2875⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4992 u78 78) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5712,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2071,Z7775,Z2071,Z2071⟩,Z3375⟩,⟨⟨(R u1 Z405 1),(R Z5127 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,Z6786,Z1288,Z1288⟩,(R u124 (R u76 Z2287 76) 124),Z3691⟩,⟨⟨Z705,Z5323,Z705,Z705⟩,⟨(R Z1604 u96 96),Z6967,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R Z2635 u52 52),Z4162⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4706,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z5481,Z967,Z967⟩,⟨Z1919,Z7508,Z1919,Z1919⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z305 7),(R Z5020 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5779,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2125 121),Z3446⟩,⟨⟨(R u76 Z480 76),Z5154,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1379,Z6818,Z1379,Z1379⟩,(R u111 Z2428 111),Z3783⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5374,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1700 65),Z7064,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2657,(R Z4265 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4927 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,Z5507,Z1002,Z1002⟩,⟨(R (R Z1975 u110 110) u118 118),Z7584,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z328 71),(R Z5055 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,Z5847,Z1177,Z1177⟩,(R (R Z2188 u110 110) u122 122),Z3522⟩,⟨⟨Z535,(R Z5196 u100 100),Z535,Z535⟩,⟨Z1461,Z6864,Z1461,Z1461⟩,(R (R Z2479 u47 47) u64 64),Z3830⟩,⟨⟨(R u65 Z851 65),Z5397,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z7201,Z1756,Z1756⟩,Z2761,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4952 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,(R Z5667 u100 100),Z1060,Z1060⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7656,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3317⟩,⟨⟨(R u7 Z344 7),Z5084,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1232 u96 96),Z6733,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u111 Z2234 111),Z3620⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5251 u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1553,Z6896,Z1553,Z1553⟩,(R u121 Z2550 121),Z3885⟩,⟨⟨Z897,Z5421,Z897,Z897⟩,⟨Z1802,Z7265,Z1802,Z1802⟩,Z2850,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4610,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,Z5465,Z942,Z942⟩,⟨Z1879,Z7454,Z1879,Z1879⟩,Z2888⟩,⟨⟨Z267,(R Z5005 u78 78),Z267,Z267⟩,⟨(R u94 Z1107 94),Z5756,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2078 u100 100),Z7793,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3386⟩,⟨⟨(R u65 Z427 65),(R Z5131 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6799,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u111 Z2334 111),Z3718⟩,⟨⟨(R u7 Z716 7),(R Z5354 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1614 32),Z7001,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u116 Z2642 116),Z4172⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4906 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z5487,Z971,Z971⟩,⟨Z1924,Z7535,Z1924,Z1924⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z5029 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5785,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2136,Z3489⟩,⟨⟨(R Z491 u78 78),Z5164,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1386,Z6834,Z1386,Z1386⟩,(R u111 Z2439 111),Z3789⟩,⟨⟨(R u76 Z791 76),Z5379,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1706,Z7075,Z1706,Z1706⟩,(R u124 (R u116 Z2694 116) 124),Z4278⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4934 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1009 116),(R Z5531 u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u7 Z1984 7),Z7600,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z332 71),Z5063,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,Z5854,Z1195,Z1195⟩,(R Z2210 u47 47),Z3530⟩,⟨⟨(R u76 Z576 76),Z5205,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u94 Z1475 94),Z6874,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2498,Z3837⟩,⟨⟨Z859,Z5402,Z859,Z859⟩,⟨(R Z1760 u100 100),Z7216,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2769 u118 118) u125 125),Z4358⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4958 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,(R Z5673 u100 100),Z1070,Z1070⟩,⟨Z2036,Z7701,Z2036,Z2036⟩,Z3326⟩,⟨⟨(R u71 Z364 71),(R Z5090 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),Z6755,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2243,Z3645⟩,⟨⟨Z625,Z5276,Z625,Z625⟩,⟨Z1566,Z6919,Z1566,Z1566⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4076 u78 78) u100 100)⟩,⟨⟨Z904,Z5426,Z904,Z904⟩,⟨(R Z1815 u100 100),Z7286,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2854,(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z947,Z5470,Z947,Z947⟩,⟨Z1897,Z7463,Z1897,Z1897⟩,(R u116 Z2910 116)⟩,⟨⟨Z286,(R Z5011 u78 78),Z286,Z286⟩,⟨(R u94 Z1116 94),Z5763,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2083,Z7808,Z2083,Z2083⟩,Z3422⟩,⟨⟨Z436,(R Z5135 u100 100),Z436,Z436⟩,⟨(R (R Z1338 u92 92) u122 122),Z6807,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u62 (R u46 Z2354 46) 62),Z3729⟩,⟨⟨(R u71 Z733 71),(R Z5359 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z7018,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2646 116),Z4186⟩⟩,⟨⟨⟨Z35,(R Z4913 u78 78),Z35,Z35⟩,⟨Z976,Z5493,Z976,Z976⟩,⟨Z1937,Z7548,Z1937,Z1937⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z319 71),(R Z5037 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5798,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2160 u58 58),Z3500⟩,⟨⟨(R Z515 u12 12),Z5172,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1391 u92 92),Z6849,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u111 Z2448 111),Z3821⟩,⟨⟨(R u1 Z814 1),Z5385,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z7141,Z1724,Z1724⟩,(R u124 (R u116 Z2707 116) 124),Z4294⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4942 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5550,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7607,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z5076 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5861,Z1205,Z1205⟩,(R u111 Z2222 111),Z3550⟩,⟨⟨(R u76 Z583 76),Z5214,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u94 Z1481 94),Z6887,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u57 Z2512 57),Z3866⟩,⟨⟨Z879,Z5407,Z879,Z879⟩,⟨Z1765,Z7223,Z1765,Z1765⟩,Z2826,Z4408⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4963 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1075,(R Z5698 u100 100),Z1075,Z1075⟩,⟨Z2052,Z7708,Z2052,Z2052⟩,Z3351⟩,⟨⟨(R u71 Z368 71),Z5094,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),Z6764,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2268 u12 12) u60 60),Z3656⟩,⟨⟨(R Z647 u78 78),Z5295,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1592,Z6928,Z1592,Z1592⟩,(R u116 Z2589 116),Z4124⟩,⟨⟨Z911,(R Z5445 u100 100),Z911,Z911⟩,⟨Z1820,Z7300,Z1820,Z1820⟩,Z2860,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z5476,Z958,Z958⟩,⟨Z1902,Z7492,Z1902,Z1902⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z295 u78 78),(R Z5015 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1132 7),Z5769,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z7826,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R Z464 u12 12),Z5149,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1347 28),Z6812,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u62 (R u46 Z2364 46) 62),Z3775⟩,⟨⟨(R u71 Z742 71),Z5367,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z7055,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2651,Z4235⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4918 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z984 28),Z5500,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1963,Z7579,Z1963,Z1963⟩,(R u124 (R u121 Z3045 121) 124)⟩,⟨⟨(R u71 Z324 71),(R Z5042 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5838,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2183 u110 110) u122 122),Z3506⟩,⟨⟨(R u76 Z522 76),Z5184,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6856,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u111 Z2452 111),Z3826⟩,⟨⟨(R u65 Z843 65),Z5391,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z7158,Z1743,Z1743⟩,Z2735,Z4312⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4947 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5585,Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z7623,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3255⟩,⟨⟨(R u7 Z340 7),Z5080,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1227,Z6724,Z1227,Z1227⟩,(R u111 Z2228 111),Z3589⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5223 u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6892,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2542 121),Z3881⟩,⟨⟨Z888,Z5412,Z888,Z888⟩,⟨Z1788,Z7258,Z1788,Z1788⟩,Z2836,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4972 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5704 u100 100),Z1082,Z1082⟩,⟨Z2058,Z7729,Z2058,Z2058⟩,Z3357⟩,⟨⟨Z387,Z5098,Z387,Z387⟩,⟨(R u121 Z1276 121),Z6779,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u124 (R u76 Z2278 76) 124),Z3665⟩,⟨⟨Z653,Z5319,Z653,Z653⟩,⟨(R Z1600 u96 96),Z6939,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2613,(R Z4142 u100 100)⟩,⟨⟨Z915,(R Z5451 u100 100),Z915,Z915⟩,⟨Z1827,Z7378,Z1827,Z1827⟩,Z2866,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4574,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,Z5461,Z938,Z938⟩,⟨(R Z1839 u52 52),Z7437,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2876⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4994 u78 78) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5714,Z1103,Z1103⟩,⟨Z2072,Z7777,Z2072,Z2072⟩,Z3382⟩,⟨⟨(R u65 Z415 65),(R Z5128 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1290 28),Z6788,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2295,Z3696⟩,⟨⟨(R u7 Z707 7),Z5324,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1605,Z6976,Z1605,Z1605⟩,(R Z2637 u52 52),Z4166⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,Z5482,Z968,Z968⟩,⟨Z1920,Z7515,Z1920,Z1920⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z306 7),(R Z5021 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z5780,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2126 121),Z3447⟩,⟨⟨(R u76 Z481 76),Z5156,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1381,Z6831,Z1381,Z1381⟩,(R u111 Z2429 111),Z3784⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5375,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1701 65),Z7069,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2658,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4930 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1003 116),(R Z5522 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7587,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z329 71),Z5057,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5849,Z1182,Z1182⟩,Z2189,Z3524⟩,⟨⟨Z545,Z5198,Z545,Z545⟩,⟨(R (R Z1469 u30 30) u61 61),Z6865,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u111 Z2485 111),Z3831⟩,⟨⟨(R u65 Z853 65),Z5398,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z7202,Z1757,Z1757⟩,Z2764,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4954 u78 78) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1062,(R Z5668 u100 100),Z1062,Z1062⟩,⟨(R u71 Z2022 71),Z7659,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318⟩,⟨⟨(R u71 Z361 71),Z5085,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1233 u96 96),Z6750,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2235,Z3635⟩,⟨⟨Z599,Z5270,Z599,Z599⟩,⟨(R u32 Z1554 32),Z6897,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 Z2551 121),Z3886⟩,⟨⟨Z899,Z5422,Z899,Z899⟩,⟨Z1805,Z7267,Z1805,Z1805⟩,Z2851,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4628,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z5466,Z943,Z943⟩,⟨Z1893,Z7457,Z1893,Z1893⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z268,(R Z5006 u78 78),Z268,Z268⟩,⟨(R u94 Z1110 94),Z5760,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2079 u100 100),Z7798,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R Z5132 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1319 94),Z6801,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u111 Z2336 111),Z3719⟩,⟨⟨(R u7 Z719 7),(R Z5356 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7005,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u116 Z2643 116),Z4174⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4909 u78 78) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z972 28),Z5488,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1925,Z7538,Z1925,Z1925⟩,Z3018⟩,⟨⟨(R u7 Z316 7),(R Z5030 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5787,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u46 Z2141 46),Z3491⟩,⟨⟨Z493,Z5165,Z493,Z493⟩,⟨(R Z1388 u92 92),Z6835,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u111 Z2440 111),Z3803⟩,⟨⟨(R u76 Z802 76),Z5381,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1712,Z7078,Z1712,Z1712⟩,(R u124 (R u116 Z2697 116) 124),Z4286⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4936 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1012 116),Z5543,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u7 Z1987 7),Z7601,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u124 (R u116 Z3105 116) 124)⟩,⟨⟨(R u71 Z333 71),Z5064,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u32 Z1197 32),Z5856,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2212 u47 47),Z3534⟩,⟨⟨(R u76 Z577 76),Z5207,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u94 Z1476 94),Z6884,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R Z2506 u110 110) u128 128),Z3840⟩,⟨⟨Z864,Z5403,Z864,Z864⟩,⟨(R Z1761 u100 100),Z7218,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2770 u118 118) u125 125),Z4360⟩⟩,⟨⟨⟨Z164,(R Z4959 u78 78),Z164,Z164⟩,⟨Z1072,(R Z5688 u100 100),Z1072,Z1072⟩,⟨Z2042,Z7704,Z2042,Z2042⟩,Z3328⟩,⟨⟨(R u71 Z365 71),Z5091,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z6757,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2244,Z3647⟩,⟨⟨Z641,Z5278,Z641,Z641⟩,⟨Z1579,Z6920,Z1579,Z1579⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4100 u78 78)⟩,⟨⟨Z905,Z5427,Z905,Z905⟩,⟨(R Z1816 u100 100),Z7294,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2855,(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4655,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z948,Z5472,Z948,Z948⟩,⟨Z1898,Z7469,Z1898,Z1898⟩,(R u116 Z2911 116)⟩,⟨⟨Z289,(R Z5012 u78 78),Z289,Z289⟩,⟨(R u94 Z1119 94),Z5765,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2086 57),Z7814,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424⟩,⟨⟨Z440,(R Z5137 u100 100),Z440,Z440⟩,⟨Z1341,Z6809,Z1341,Z1341⟩,(R u62 (R u46 Z2358 46) 62),Z3756⟩,⟨⟨(R u71 Z736 71),(R Z5360 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z7027,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2647 116),(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4914 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),Z5494,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1951,Z7557,Z1951,Z1951⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z320 71),(R Z5038 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5799,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2164,Z3501⟩,⟨⟨(R Z517 u12 12),Z5173,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1392 u92 92),Z6851,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u111 Z2449 111),Z3823⟩,⟨⟨(R u1 Z817 1),Z5386,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z7144,Z1726,Z1726⟩,(R u124 (R u116 Z2710 116) 124),Z4295⟩⟩,⟨⟨⟨Z87,(R Z4944 u78 78),Z87,Z87⟩,⟨Z1032,Z5558,Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z7608,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),Z5077,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,Z6713,Z1212,Z1212⟩,Z2223,Z3564⟩,⟨⟨(R u76 Z585 76),Z5216,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1485,Z6888,Z1485,Z1485⟩,(R u57 Z2518 57),Z3868⟩,⟨⟨Z882,Z5408,Z882,Z882⟩,⟨Z1767,Z7239,Z1767,Z1767⟩,Z2827,Z4418⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4965 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1076,(R Z5699 u100 100),Z1076,Z1076⟩,⟨Z2053,Z7713,Z2053,Z2053⟩,Z3352⟩,⟨⟨(R u71 Z369 71),Z5095,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),Z6772,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u124 Z2271 124),Z3658⟩,⟨⟨(R Z649 u78 78),(R Z5315 u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1594,Z6933,Z1594,Z1594⟩,(R u116 Z2590 116),Z4130⟩,⟨⟨Z912,(R Z5447 u100 100),Z912,Z912⟩,⟨Z1822,Z7303,Z1822,Z1822⟩,Z2862,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5477,Z961,Z961⟩,⟨Z1903,Z7494,Z1903,Z1903⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z297 u78 78),(R Z5016 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1135 7),Z5770,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z7829,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨(R u76 Z469 76),Z5150,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1349 28),Z6813,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u62 (R u46 Z2365 46) 62),Z3776⟩,⟨⟨(R u71 Z745 71),Z5368,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z7056,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2652,Z4250⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4921 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z987 28),Z5502,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7580,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R u71 Z325 71),(R Z5047 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5843,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2185 u110 110) u122 122),Z3517⟩,⟨⟨(R u76 Z525 76),Z5187,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6858,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u111 Z2453 111),Z3827⟩,⟨⟨(R u65 Z845 65),Z5392,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z7188,Z1744,Z1744⟩,(R (R Z2740 u54 54) u61 61),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4948 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z5653 u100 100),Z1053,Z1053⟩,⟨(R u71 Z2016 71),Z7626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u7 Z341 7),Z5081,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u96 96),Z6726,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2230,Z3610⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5226,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6893,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2544 121),Z3882⟩,⟨⟨Z891,Z5414,Z891,Z891⟩,⟨Z1789,Z7260,Z1789,Z1789⟩,Z2839,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4976 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5706 u100 100),Z1088,Z1088⟩,⟨Z2059,Z7769,Z2059,Z2059⟩,Z3359⟩,⟨⟨(R u1 Z389 1),Z5099,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z6780,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u124 Z2280 124),Z3670⟩,⟨⟨Z654,Z5320,Z654,Z654⟩,⟨(R Z1601 u96 96),Z6942,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2626,(R Z4144 u100 100)⟩,⟨⟨Z916,(R Z5453 u100 100),Z916,Z916⟩,⟨Z1829,Z7379,Z1829,Z1829⟩,Z2872,Z4564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24587 ok24587)
