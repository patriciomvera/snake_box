import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s35290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 53328528744465) (lf 1035911484695953432) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819308705) (lf 8412670160794827784246) (lf 12819308705) (lf 12819308705)) (node (lf 128108474425541) (lf 828750302432985110) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 106507) (lf 11543085067) (lf 106507) (lf 106507)) (node (lf 15503646887) (lf 85770363600924) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 13691125836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 999917875672842278) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 14228185172) (lf 10805715081) (lf 10805715081)) (node (lf 95119165653132) (lf 8486484153190006341676) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 116555749523540) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 8781695132953935151192) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 7822194189957278826520) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 954862083492184116) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 122058139828232) (lf 66526963769429) (lf 66526963769429)) (lf 3359031))) (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 7527082315773431414812) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1035927978309894198) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 999917874599100438) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479093893) (lf 94567060717612) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637880997) (lf 7822239236948668891180) (lf 15637880997) (lf 15637880997)) (node (lf 44535388921925) (lf 14362280022) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 1071957878195994672) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 1053954470104891403) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 1053936878321745964) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 8486529214475047567450) (lf 14698569875) (lf 14698569875)) (lf 3260685)) (node (node (lf 85232590957989897410068490) (lf 810731503327019032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 8486484157588052852788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 190221619183642) (lf 101164465160204) (lf 190221619183642) (lf 190221619183642)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 8633913981795782049820) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8043699252721969889338) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394310) (lf 122058140024864) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647215) (lf 98965107114036) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968211596) (lf 128658162139236) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023603) (lf 972886383511928902) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 119855828156506) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 102266661453876) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 126451891175526) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 15944730714125) (lf 128653061865496) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 8634112153373526245428) (lf 34638576050203) (lf 34638576050203)) (node (lf 1004422578034032798) (lf 828755799320117260) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391829))) (node (node (node (lf 581639) (lf 774704907143184412) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 8412634117704157593628) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504854511622) (lf 981886980865081402) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076604459) (lf 828755801064947750) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 12483354682) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 8043735273822407524396) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 954875278705459276) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 127558248497256) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 9060728952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 8559964864919107715080) (lf 135804653068487) (lf 135804653068487)) (lf 3162407)) (node (node (lf 2080595991) (lf 954846692342661144) (lf 2080595991) (lf 2080595991)) (node (lf 368669) (lf 116560447045686) (lf 368669) (lf 368669)) (node (lf 15504023779) (lf 936836688792256532) (lf 15504023779) (lf 15504023779)) (lf 3318163)))) (node (node (node (node (lf 548869) (lf 3457387) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 83571340410904) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1564833) (lf 963870383332311094) (lf 1564833) (lf 1564833)) (node (lf 127558718603428) (lf 828755799991205910) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1155211) (lf 94564442800139) (lf 1155211) (lf 1155211)) (node (lf 11208532105) (lf 7527082324569524437036) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 14227865684) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574799) (lf 909828291207708714) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027071633) (lf 15301927012) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 981879285223211052) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 1035944470044786772) (lf 5839151171) (lf 5839151171)) (lf 3514795)) (node (node (lf 119307817394313) (lf 774702706844860440) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107859607) (lf 954862084565925940) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565912) (lf 999907978054778888) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3244351))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 8412526031313100505116) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 112162668904506) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 828759098794573850) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7526974222789667537028) (lf 12080701492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637815433) (lf 819749698637578284) (lf 15637815433) (lf 15637815433)) (node (lf 1495239061920104516) (lf 126458467762266) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129454063665) (lf 8781623053369664536624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004497941) (lf 963886877550231636) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 94566456623148) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 1035947769519194202) (lf 48933972254741) (lf 48933972254741)) (lf 3211535)) (node (node (lf 120407060603027) (lf 102264782405656) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 981883683269722164) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 909804095509004300) (lf 122610245066955) (lf 122610245066955)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 774702701744422919) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 112160655638556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 7896161328929044070458) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 828753601907441700) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 98964502642695) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 126455380754476) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 128658296356966) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 936859785516154954) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84023517546408279781031942) (lf 128649974775819) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 837768493180338228) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788950) (lf 8456700016) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3490073)) (node (node (lf 2214830101) (lf 7822338305145354944536) (lf 2214830101) (lf 2214830101)) (node (lf 105015911211163) (lf 1053941276905127988) (lf 105015911211163) (lf 105015911211163)) (node (lf 1004422578034032798) (lf 936849886958714892) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359063))) (node (node (node (lf 1630343) (lf 10470088732) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 918820094346887196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963883583311200390) (lf 102263037886522) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545428901930) (lf 882806693175001126) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473613) (lf 963872580610506763) (lf 3288473613) (lf 3288473613)) (node (lf 3020251173) (lf 8634031084182186917932) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192783) (lf 1026932872743518284) (lf 62128917192783) (lf 62128917192783)) (node (lf 206716307161192) (lf 8781623061066245931070) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48929945346069) (lf 6862891440528599253016) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187621) (lf 12080578612) (lf 3557187621) (lf 3557187621)) (node (lf 8191327264458147414166) (lf 7969714090555602108424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309863)) (node (node (lf 10805829783) (lf 8412697165899917639704) (lf 10805829783) (lf 10805829783)) (node (lf 69823216672815) (lf 125356540198966) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772475619) (lf 101166881308692) (lf 15772475619) (lf 15772475619)) (lf 3473761)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 88521223381137) (lf 7527046286976412385308) (lf 88521223381137) (lf 88521223381137)) (node (lf 1450145) (lf 8634058111277509328950) (lf 1450145) (lf 1450145)) (node (lf 1892455) (lf 909828289865531414) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 1053936877918584843) (lf 1155085) (lf 1155085)) (node (lf 15637815463) (lf 8412526040109193527340) (lf 15637815463) (lf 15637815463)) (node (lf 129207314800843) (lf 14227996756) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 1071957877793341482) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 15704342535) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 94566053838892) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 116556689178708) (lf 14430150867) (lf 14430150867)) (lf 3211529)) (node (node (lf 972878685320454294) (lf 7527082313574408159256) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 105015642841239) (lf 963869282746941492) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564376788) (lf 8781623031379431981064) (lf 14564376788) (lf 14564376788)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 810733702887145500) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 12483035194) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 972878684917268506) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253969) (lf 954862082686615563) (lf 253969) (lf 253969)) (node (lf 1044931881714614408) (lf 837764095133827116) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 14630764634) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 122058542874686) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 117656804655190) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 7527091336166825705524) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 125351842578528) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 837753101091291160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639129) (lf 98963563479092) (lf 12416639129) (lf 12416639129)) (node (lf 122060489244874) (lf 1044912086343385100) (lf 122060489244874) (lf 122060489244874)) (lf 3391821))) (node (node (node (lf 11074084997) (lf 10201653272) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 125354795368476) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 954865383100809274) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 936849888569327652) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 963870384875814966) (lf 1433739) (lf 1433739)) (node (lf 129205167038635) (lf 11543756844) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 15704391786) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 1071967774337515594) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 8456503307) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 837768494254080052) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 101164196724744) (lf 122610110881991) (lf 122610110881991)) (lf 3277083)) (node (node (lf 10738704538) (lf 918817895323631640) (lf 10738704538) (lf 10738704538)) (node (lf 104466155389082) (lf 98964503199796) (lf 104466155389082) (lf 104466155389082)) (node (lf 193520556703776) (lf 1071957875780075532) (lf 193520556703776) (lf 193520556703776)) (lf 3178841))) (node (node (node (lf 1188959098322862084) (lf 1053928081825431559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 954848890426392604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 102263038017594) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 972878685722574886) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 1053944576715079738) (lf 5435957257) (lf 5435957257)) (node (lf 3288702989) (lf 8043744281021662281772) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473473078771728) (lf 1035940072937799756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1720444884563640382) (lf 999917877686108228) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143619751945) (lf 8486204919017992585240) (lf 18143619751945) (lf 18143619751945)) (node (lf 12349513906) (lf 918833286473154612) (lf 12349513906) (lf 12349513906)) (node (lf 9076798001593970114710) (lf 8781397851398063046664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244331)) (node (node (lf 12819095707) (lf 981868290106933272) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 12214796342) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 118759604551700) (lf 15772442787) (lf 15772442787)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 725166411895472272) (lf 774704905331245084) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5033730115) (lf 100063075106870) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 1044936278686892054) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 95118293082253) (lf 94567329038380) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589989) (lf 810742499382820908) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478226456714) (lf 125358687682646) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407344877742) (lf 936849889374634032) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1812127763) (lf 1106040) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 1026915281094344748) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 1026938371241181270) (lf 14698602707) (lf 14698602707)) (lf 3326217)) (node (node (lf 1269787) (lf 810731502253277208) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 963869284357554228) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564376728) (lf 738667307118788620) (lf 14564376728) (lf 14564376728)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 7527109337371195686940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565910645915652) (lf 12483166266) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805726941383) (lf 828753601639006240) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 1026919677798285323) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 837764096744439852) (lf 1400875) (lf 1400875)) (node (lf 114362968260804) (lf 917600) (lf 114362968260804) (lf 114362968260804)) (node (lf 679987) (lf 936856486981271620) (lf 679987) (lf 679987))) (node (node (lf 47830433718291) (lf 117656804900950) (lf 47830433718291) (lf 47830433718291)) (node (lf 1369155862660497424) (lf 8633895980591412068404) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 118761551708356) (lf 1053967665184194660) (lf 118761551708356) (lf 118761551708356)) (lf 3277077)) (node (node (lf 8043618172539877081226) (lf 119856968712216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515673) (lf 8634103146174271488052) (lf 1515673) (lf 1515673)) (node (lf 999919527894007962) (lf 828747003226963980) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 1035911486239457304) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 10469965852) (lf 12148121765) (lf 12148121765)) (node (lf 56630687883331) (lf 963872583295090746) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257893) (lf 1071957877390688292) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695879) (lf 100064618807350) (lf 1695879) (lf 1695879)) (node (lf 6862972516324592599178) (lf 918828889500385324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 1032304) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 1071971072872398928) (lf 8523800631) (lf 8523800631))) (node (node (lf 6715326495144419672198) (lf 128650914381835) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 828744803935240200) (lf 135804250415255) (lf 135804250415255)) (lf 3244321)) (node (node (lf 1302559) (lf 8486457120597125791768) (lf 1302559) (lf 1302559)) (node (lf 483373) (lf 8633913996089433210934) (lf 483373) (lf 483373)) (node (lf 7181475939) (lf 936831191234035732) (lf 7181475939) (lf 7181475939)) (lf 3391835))) (node (node (node (lf 10268778629) (lf 810742494416699403) (lf 10268778629) (lf 10268778629)) (node (lf 11745419427) (lf 8634103132980131954716) (lf 11745419427) (lf 11745419427)) (node (lf 58829979623499) (lf 13690994764) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 8781532975879558823974) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9731940489) (lf 102263037575179) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 963864886311043116) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199888) (lf 8486466160781729382484) (lf 114912791199888) (lf 114912791199888)) (node (lf 3187075) (lf 1044957173300133968) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638421454868) (lf 702645113209454616) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 34638307581975) (lf 918833287546896436) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 855785093397463048) (lf 48934106603545) (lf 48934106603545)) (lf 3244337)) (node (node (lf 14966841503) (lf 8486529178191163850776) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 8633995060882726027318) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727339076) (lf 936859778536783892) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359079))))) (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 10625473221738958618640) (lf 1053925883205468184) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564857) (lf 954863184077553718) (lf 1564857) (lf 1564857)) (node (lf 125909316706469) (lf 7674566193072293806102) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 6715425585324827770924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 13691191372) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574827) (lf 8781623047872106397734) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456905) (lf 14362402902) (lf 11879456905) (lf 11879456905)) (node (lf 96768634421388) (lf 8634058105779951190060) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839167571) (lf 1026937271326900308) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 119307280507017) (lf 8043555118842196099096) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107957911) (lf 8412670159695316156468) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1044936277747367944) (lf 53332287332377) (lf 53332287332377)) (lf 3424567))) (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 7822230220953321111580) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 1053942375879884854) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 8781623039076013375510) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552835717) (lf 94566456066059) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637717129) (lf 8043600165833586163756) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921869) (lf 14362329174) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 7969885249331675054128) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 112159246712908) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 1053936878858616876) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 1026940569861783642) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293453)) (node (node (lf 102815008792731) (lf 810731503863889944) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 8634058110177997701172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 190221619118106) (lf 855760899175251980) (lf 190221619118106) (lf 190221619118106)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404677) (lf 837755300114546716) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377247941) (lf 8486421110491804434490) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 1044936279357980704) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590002182) (lf 98963563118603) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 119858310889516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 15301738596) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 122059079745606) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 125351037239307) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 7527109350565335220276) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 126452293894246) (lf 47834326425623) (lf 47834326425623)) (lf 3277079)) (node (node (lf 1946378261) (lf 10201464856) (lf 1946378261) (lf 1946378261)) (node (lf 11584834533905444192282) (lf 1035926877858742324) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610177982622) (lf 828759097855049740) (lf 122610177982622) (lf 122610177982622)) (lf 3424597))) (node (node (node (lf 1122439) (lf 810733698323546123) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 8486421093999130017820) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768159698950) (lf 981886981401952314) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 828759099599880230) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 12483387450) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 954857685445673004) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 8634058123372137234508) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 130856783380590) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 8456699915) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 828747002958528520) (lf 122609976533143) (lf 122609976533143)) (lf 3211559)) (node (node (lf 4228112411) (lf 963853889584152600) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 972865486348091412) (lf 15772459235) (lf 15772459235)) (lf 3375457)))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 10625756950164750401552) (lf 6641602571436743295004) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12416589985) (lf 963870384271835190) (lf 12416589985) (lf 12416589985)) (node (lf 1044961022799544484) (lf 828759098526138390) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1269899) (lf 1026915282100977708) (lf 1269899) (lf 1269899)) (node (lf 15637733541) (lf 7822230229749414133804) (lf 15637733541) (lf 15637733541)) (node (lf 129206375243971) (lf 125358553464916) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324327) (lf 936849888971980842) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 15301959780) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 1026915279752134700) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 1035944470984310868) (lf 5839151123) (lf 5839151123)) (lf 3547567)) (node (node (lf 119309428007049) (lf 774702707247513624) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669479) (lf 954862085102796852) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495457816) (lf 8781541966586139164680) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3277119))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 8486313007608072929308) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 116560715481146) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 891813891624452122) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 12080021515) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637880969) (lf 102266124582956) (lf 15637880969) (lf 15637880969)) (node (lf 1495239061920104460) (lf 128657491050586) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792662138960) (lf 891817192172601406) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46731190542357) (lf 116557293027412) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 94566456688684) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 1053962168028708954) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244303)) (node (node (lf 120409073885339) (lf 7527109335172172431384) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 1026919677798645812) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 936825693675880460) (lf 122610245066907) (lf 122610245066907)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 819738704125280280) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 116558702215196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276964839618) (lf 954865382027067450) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870067985174806694) (lf 8781397866791225835556) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 98964502642699) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 128654404042796) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 15435956326) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 972888582535184458) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 9060614240) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 8412553066105004310580) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713690646) (lf 630578715964833800) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3162395)) (node (node (lf 1946329101) (lf 918817893310365720) (lf 1946329101) (lf 1946329101)) (node (lf 102816351084699) (lf 1053941277307781172) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 972878683977744396) (lf 53332287299617) (lf 53332287299617)) (lf 3408215))) (node (node (node (lf 1122313) (lf 10469212171) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 8412670146501176623132) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 1026922977138868282) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630361895557480490) (lf 891813892429758502) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 981886979388424203) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 954857686519414828) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1026932873280389196) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161176) (lf 7674737355146901635140) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 85772107743256) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557072917) (lf 12080627764) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 8781388844198808289288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326247)) (node (node (lf 12819112095) (lf 8486484142194890063896) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672799) (lf 126456051843126) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007363) (lf 104465953177620) (lf 15504007363) (lf 15504007363)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 7822194192156302082076) (lf 10805813401) (lf 10805813401)) (node (lf 104465954111648) (lf 981884781841825846) (lf 104465954111648) (lf 104465954111648)) (node (lf 61029942616135) (lf 936849887629803542) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 94565516541959) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 8486313016404165951532) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 14228062292) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 1071978768514269226) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 1106032) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 8486529189186280128556) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1026938369496318038) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 972878684850667656) (lf 7822230218754297856024) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 100617327796375) (lf 8412679166894570913844) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647448) (lf 675616911396077580) (lf 119311374647448) (lf 119311374647448)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 810733703289798684) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 125356808634426) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 1044936278955327514) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 963869285364187188) (lf 385041) (lf 385041)) (node (lf 1044936279761125512) (lf 8486340038001930223660) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912724082829) (lf 15301640288) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 1044939579503476798) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 1035945571099918422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227842879504) (lf 7896026217641687826484) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307530437) (lf 125352782102624) (lf 119311307530437) (lf 119311307530437)) (lf 3178773)) (node (node (lf 8043492070650799079562) (lf 112160387203096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515701) (lf 98964100350004) (lf 1515701) (lf 1515701)) (node (lf 122060489244826) (lf 1071933684510261260) (lf 122060489244826) (lf 122060489244826)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 10200743947) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 126454307012636) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 963872581281824826) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 972878685588357156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 100064618610742) (lf 1695883) (lf 1695883)) (node (lf 102816082649251) (lf 7822338316140471222316) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 15704457322) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 972891881070067792) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 1053967664244621323) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 837768494790950964) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 936823494652624904) (lf 135804653084887) (lf 135804653084887)) (lf 3293467)) (node (node (lf 87971467575436) (lf 7896161310237346398232) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 102266795671606) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401054597152) (lf 999917873928011788) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227993))) (node (node (node (lf 1188963496369373188) (lf 1053928081825431563) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 954848890963263516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 116561923440716) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 122058140074022) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 102263910432826) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 8412679162496524402732) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078755344) (lf 112158240014412) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 210015244697662) (lf 999917877820325958) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 48930482233365) (lf 8633778871607937433624) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148162724) (lf 8412634130898297126964) (lf 12148162724) (lf 12148162724)) (node (lf 1777753) (lf 828755799051681800) (lf 1777753) (lf 1777753)) (lf 3309867)) (node (node (lf 14966579355) (lf 1035911484024815640) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 12214845494) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 127555697704980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 774704905868115996) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 100064014630966) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1071957876451164182) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 94567060668460) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879620745) (lf 6863008545114027376684) (lf 11879620745) (lf 11879620745)) (node (lf 8634058123378647646346) (lf 126458199326806) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 972878686393663536) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 1138808) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 1026915281496997932) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1035945570495938646) (lf 14430134467) (lf 14430134467)) (lf 3178765)) (node (node (lf 50031738724379) (lf 8412526029114077249560) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 963869284760207412) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564360344) (lf 747674506507747340) (lf 14564360344) (lf 14564360344)) (lf 3162439))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 837755299040804892) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115702276) (lf 12483231802) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135805726941351) (lf 7674593220167616217120) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647179) (lf 1053941275965161479) (lf 647179) (lf 647179)) (node (lf 58827831877675) (lf 837764097147093036) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 983136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1666396739890462770) (lf 972885284000301124) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 30238650343447) (lf 119855827910746) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702701) (lf 819754095744565300) (lf 11879702701) (lf 11879702701)) (node (lf 14295908548) (lf 125352379547748) (lf 14295908548) (lf 14295908548)) (lf 3326229)) (node (node (lf 1286173) (lf 10201333784) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1026919678603984948) (lf 1531963) (lf 1531963)) (node (lf 122610245099727) (lf 8781343810401557757964) (lf 122610245099727) (lf 122610245099727)) (lf 3293521))) (node (node (node (lf 73735) (lf 1053925884748972056) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 10470015004) (lf 11611185285) (lf 11611185285)) (node (lf 12027664488512300269574) (lf 981886979791339578) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638249700) (lf 8781532974780047196196) (lf 15638249700) (lf 15638249700))) (node (node (lf 1433759) (lf 100063611633675) (lf 1433759) (lf 1433759)) (node (lf 8633859947400709554314) (lf 918828890037256236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 1032312) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 122060287705176) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 9060679792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 117659824472116) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 7674521149379438624776) (lf 122609976631495) (lf 122609976631495)) (lf 3277089)) (node (node (lf 2214846491) (lf 8634031073187070640152) (lf 2214846491) (lf 2214846491)) (node (lf 483357) (lf 837769593765707830) (lf 483357) (lf 483357)) (node (lf 7181492323) (lf 972859988789870612) (lf 7181492323) (lf 7181492323)) (lf 3440987))) (node (node (node (lf 10268844169) (lf 810742500255236140) (lf 10268844169) (lf 10268844169)) (node (lf 12282290339) (lf 1026906484464451612) (lf 12282290339) (lf 12282290339)) (node (lf 58829979639883) (lf 125358016593996) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207784521898) (lf 8781541983078813581350) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10805715085) (lf 102263910547514) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 963864886713696300) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199888) (lf 963886876006727764) (lf 114912791199888) (lf 114912791199888)) (node (lf 3195139) (lf 1071978771064406096) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 6641602569237720039448) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503578662) (lf 918833288083767348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 891813890416492552) (lf 66526963769431) (lf 66526963769431)) (lf 3309873)) (node (node (lf 1318945) (lf 1026904285441196056) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 918834387058524214) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603338648727339044) (lf 972891874627551252) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 87046200935750735069642768) (lf 83570937692184) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819243169) (lf 954863185017077814) (lf 12819243169) (lf 12819243169)) (node (lf 128108474179749) (lf 7969714098252183502870) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 352267) (lf 918828887084204043) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 6862999537914772619308) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 13691240524) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574823) (lf 828759099868315690) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026940553) (lf 14630838362) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 981879284283686956) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1026937271729553492) (lf 6107603027) (lf 6107603027)) (lf 3350935)) (node (node (lf 119309428007063) (lf 8412490000317058220056) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091751) (lf 8486457135990288580660) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 1071957875511640072) (lf 66526426865689) (lf 66526426865689)) (lf 3522871))) (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 6644097059) (lf 7896017197248293535772) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 1053942376819408950) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 828753601236353050) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552966797) (lf 837768490630152203) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589961) (lf 819749697698054188) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 14630518874) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 7969903263730184568880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 945853788618670227) (lf 112158239719435) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819226795) (lf 1053936879261270060) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1026940570264436826) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 120407194837147) (lf 810731504266543128) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 981883682330198068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 882782497342128140) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 837755300651417628) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 8633995063081749282874) (lf 117111747289221) (lf 117111747289221)) (node (lf 8781695141208057757862) (lf 999917875270189088) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187979) (lf 98965375549492) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 11543511084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 15301804132) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 1044943977549987910) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 126452897726560) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1450129) (lf 7822257255745224917044) (lf 1450129) (lf 1450129)) (node (lf 65426780905495) (lf 128650914431082) (lf 65426780905495) (lf 65426780905495)) (lf 3293463)) (node (node (lf 1946378253) (lf 10201530392) (lf 1946378253) (lf 1946378253)) (node (lf 105015911276715) (lf 1035926878798266420) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177917086) (lf 882806691430170636) (lf 122610177917086) (lf 122610177917086)) (lf 3473749))) (node (node (node (lf 1237127) (lf 837755296490422279) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 8633995046589074866204) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 981886981804605498) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 8781442903887011250214) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 918836583665713163) (lf 1140957193) (lf 1140957193)) (node (lf 3288703019) (lf 8412670155297269645356) (lf 3288703019) (lf 3288703019)) (node (lf 8781650092566125297862) (lf 981896876469731404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135805122822326) (lf 1071984267011932264) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 18143619768341) (lf 6346382606463792283672) (lf 18143619768341) (lf 18143619768341)) (node (lf 6863008549520194945170) (lf 128654940913716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068439) (lf 828750301493461000) (lf 135804653068439) (lf 135804653068439)) (lf 3227943)) (node (node (lf 4228112407) (lf 8486466127796380549144) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 119858981978166) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 101166210138132) (lf 15369789635) (lf 15369789635)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 10805829789) (lf 6862963500321660567580) (lf 10805829789) (lf 10805829789)) (node (lf 1515697) (lf 8412697182392592056374) (lf 1515697) (lf 1515697)) (node (lf 125909249589412) (lf 855785094336987158) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1400971) (lf 1026915279751708683) (lf 1400971) (lf 1400971)) (node (lf 12416589991) (lf 7896017206044386557996) (lf 12416589991) (lf 12416589991)) (node (lf 129207314784459) (lf 126458065109076) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324303) (lf 972878685991010346) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252833928) (lf 15436144742) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 1053936877919010860) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 1053958868554301524) (lf 6107586627) (lf 6107586627)) (lf 3383707)) (node (node (lf 828750302635278472) (lf 6862999526919656341528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802102669463) (lf 954862085505450036) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987481624) (lf 8781559980984648679432) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3309887))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 8633886960198017777692) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 117660227125306) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 909828290133966874) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980976582794) (lf 12080734260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 828759099600830600) (lf 7527109346167288709164) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495237412451287052) (lf 14630649946) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792662138928) (lf 936853188446388286) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46732801155093) (lf 1053958868151468043) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 6863008549512073887796) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522515988) (lf 119855224062042) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260687)) (node (node (lf 120409073901723) (lf 7822257240352062128152) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515703) (lf 1035926877187604532) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 972854491231715340) (lf 122610245001371) (lf 122610245001371)) (lf 3342667))) (node (node (node (lf 4630814725) (lf 837753102634795032) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 117658213859356) (lf 11611185315) (lf 11611185315)) (node (lf 954875284410613892) (lf 8412670162993851039802) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 828755800930730020) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 11543642156) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 15436021862) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 122059348181066) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985504407) (lf 9060679776) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187619) (lf 8486340042399976734772) (lf 3557187619) (lf 3557187619)) (node (lf 122610110882003) (lf 828739306377019400) (lf 122610110882003) (lf 122610110882003)) (lf 3195163)) (node (node (lf 88521223397517) (lf 8486421091800106762264) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 98964100481076) (lf 104466155454634) (lf 104466155454634)) (node (lf 193520556769360) (lf 122058139861004) (lf 193520556769360) (lf 193520556769360)) (lf 3424599))) (node (node (node (lf 9739988966106397196292) (lf 963856091224653852) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 8486457122796149047324) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 1035930176393625658) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411962059) (lf 909828290939273254) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731785) (lf 1026922976333217803) (lf 2214731785) (lf 2214731785)) (node (lf 3288703013) (lf 954857687056285740) (lf 3288703013) (lf 3288703013)) (node (lf 12396644407632502292496) (lf 1035940071998275660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307046488) (lf 7674755369545411149892) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48930482233367) (lf 7526974227183351070744) (lf 48930482233367) (lf 48930482233367)) (node (lf 1387137825643986964) (lf 7822338320538517733428) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 828753600028393480) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162411)) (node (node (lf 14966595743) (lf 981868289167409176) (lf 14966595743) (lf 14966595743)) (node (lf 11732412989545260630046) (lf 128655075131446) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 111063023042580) (lf 15504007331) (lf 15504007331)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 10805813393) (lf 8412490002516081475612) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 981884782781349942) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 972878684648833046) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 94567060602924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637880999) (lf 810742498443296812) (lf 15637880999) (lf 15637880999)) (node (lf 8043708269824413548682) (lf 14228111444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 891813893100847152) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3422724115) (lf 1138800) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 8634103141776224976940) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 117655261151318) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 7969822190145161576584) (lf 7896017195049270280216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642742935) (lf 8634040095779488186420) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311374647448) (lf 693631310173995020) (lf 119311374647448) (lf 119311374647448)) (lf 3227973))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 100066027552796) (lf 12013887651) (lf 12013887651)) (node (lf 11953868503918561476612) (lf 126456320278586) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143526567) (lf 1071957876719599642) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 963869282075574283) (lf 647185) (lf 647185)) (node (lf 1044936280432230536) (lf 8633913990591875072044) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713566560397) (lf 15435874400) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 1071961177267748926) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371454885892) (lf 1053959967663112203) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124826914795126800) (lf 8043600170231632674868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118761551708356) (lf 128650377511008) (lf 118761551708356) (lf 118761551708356)) (lf 3195157)) (node (node (lf 8043618172539944263818) (lf 116558433779736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 98964503003188) (lf 12416622745) (lf 12416622745)) (node (lf 122060489179290) (lf 828744804203675660) (lf 122060489179290) (lf 122060489179290)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 963853892201398296) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 128653330300956) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 8412679170193105797178) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642341) (lf 122058140057636) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302663) (lf 1026920777309929483) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 8043699245025388494892) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 15704506474) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 122059750834256) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 125351842578443) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 837768495193604148) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 972852292208459784) (lf 122610110881943) (lf 122610110881943)) (lf 3178785)) (node (node (lf 10537353356) (lf 954846690329395224) (lf 10537353356) (lf 10537353356)) (node (lf 855786745484361882) (lf 7527109351664846848054) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 792716001010696212) (lf 1859683) (lf 1859683)) (lf 3277145))) (node (node (node (lf 1188963496839159814) (lf 85769960259595) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912193109417990) (lf 954848891365916700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50033081294923) (lf 117661435084876) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857656139978) (lf 1044936279760633894) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436088337) (lf 102262634921995) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 8634040091381441675308) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027440332) (lf 8043744303011894837332) (lf 14027440332) (lf 14027440332)) (node (lf 210015244632126) (lf 999917878491414608) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 48929945329673) (lf 702645112269930520) (lf 48929945329673) (lf 48929945329673)) (node (lf 12349513892) (lf 8486421107193269551156) (lf 12349513892) (lf 12349513892)) (node (lf 53332287348821) (lf 828759097586614280) (lf 53332287348821) (lf 53332287348821)) (lf 3178801)) (node (node (lf 12819095703) (lf 83570400690200) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 7822338321638029361206) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 130854232637460) (lf 1876069) (lf 1876069)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 6862999529118679597084) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1026920778652483638) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 999903580947726358) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552868493) (lf 94566053412875) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815461) (lf 100067101294636) (lf 15637815461) (lf 15637815461)) (node (lf 8634058124478159274122) (lf 128657222615126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344681134) (lf 122058140155952) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 12013723795) (lf 1106046) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 1035922479812231212) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 117656200806486) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 85231410240267290920763402) (lf 8486313005409049673752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 981883681256456244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 765688905285664780) (lf 1794139) (lf 1794139)) (lf 3211591))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 55528357404707) (lf 8412553052910864777244) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747289283) (lf 12483280954) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 7969786161343779700768) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 1053941275965161483) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 112161729380396) (lf 58827831894059) (lf 58827831894059)) (node (lf 114362968260748) (lf 1032288) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 1044942878038360132) (lf 2023651) (lf 2023651))) (node (node (lf 47830836387863) (lf 1053962166686400523) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450159) (lf 819754096281436212) (lf 1450159) (lf 1450159)) (node (lf 14497259716) (lf 125352782266468) (lf 14497259716) (lf 14497259716)) (lf 3162391)) (node (node (lf 18143888236565) (lf 125354526933016) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341803) (lf 1026919679140855860) (lf 4228341803) (lf 4228341803)) (node (lf 122610245099679) (lf 828750301761896460) (lf 122610245099679) (lf 122610245099679)) (lf 3342673))) (node (node (node (lf 188423) (lf 83570936971275) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 7896125283639350624284) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106338197510) (lf 8412697184591615311930) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 999917875538624548) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 100064618856502) (lf 1695903) (lf 1695903)) (node (lf 8633913991695816810634) (lf 918828890439909420) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 954875277631717452) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 1044953873154637912) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 8053981195) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 7969669054559328321544) (lf 122609976631447) (lf 122609976631447)) (lf 3195173)) (node (node (lf 2214846487) (lf 954846691403137048) (lf 2214846487) (lf 2214846487)) (node (lf 434221) (lf 837769594705231926) (lf 434221) (lf 434221)) (node (lf 6913024035) (lf 122055857192980) (lf 6913024035) (lf 6913024035)) (lf 3473755))) (node (node (node (lf 684626317392527492) (lf 837764092583575563) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282355879) (lf 1026906485403975708) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 126457528238156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 8781559997477323096102) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 13691314252) (lf 11879456909) (lf 11879456909)) (node (lf 96768634470564) (lf 981879283209945132) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027440272) (lf 8412697198885266473044) (lf 14027440272) (lf 14027440272)) (node (lf 3227907) (lf 1044957173837004888) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349911) (lf 6715389545532692463640) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503578646) (lf 918833288486420532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348761) (lf 936849886690279432) (lf 53332287348761) (lf 53332287348761)) (lf 3326257)) (node (node (lf 53328528793625) (lf 1026904285978066968) (lf 53328528793625) (lf 53328528793625)) (node (lf 860289795624386718) (lf 918834387998048310) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603336999258325028) (lf 122060286918676) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (node (lf 10625756950164884652048) (lf 83571340345368) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564849) (lf 963870382258569270) (lf 1564849) (lf 1564849)) (node (lf 127558718603460) (lf 828753600967917590) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 614411) (lf 981879282806915083) (lf 614411) (lf 614411)) (node (lf 12416508069) (lf 98967589650476) (lf 12416508069) (lf 12416508069)) (node (lf 129206509478091) (lf 117661971955796) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897071) (lf 891813892698193962) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879587985) (lf 1106016) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 981879284820557868) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8634112170965712289876) (lf 6107619411) (lf 6107619411)) (lf 3482023)) (node (node (lf 101715631349897) (lf 8633850929201975492632) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091735) (lf 8634031088580233429044) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 8781532959386884407304) (lf 66526963769369) (lf 66526963769369)) (lf 3391803))) (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 810733701276532764) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 100064014762038) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 828755800259641370) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 6346382602072256233604) (lf 837768496066019380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637881009) (lf 819749698234925100) (lf 15637881009) (lf 15637881009)) (node (lf 44535388872717) (lf 125358956118106) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 999917876343930928) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122323) (lf 112158642372619) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 94566053969964) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 1035947768579670106) (lf 46734814781461) (lf 46734814781461)) (lf 3162383)) (node (node (lf 102814874558611) (lf 100065759117336) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 981883682867068980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 891789696731086860) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 1105931) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 837755301054070812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 918836586081779770) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076843046387410583718) (lf 8781623044573571514400) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 98964099989515) (lf 1187975) (lf 1187975)) (node (lf 96218878664867) (lf 125355869110316) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 15301853284) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1071965575314260038) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 128651921014880) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 7896044232040197341236) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 128651317149802) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326231)) (node (node (lf 18143888187405) (lf 10201579544) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 1053941276368257076) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609909481630) (lf 909828289194442764) (lf 122609909481630) (lf 122609909481630)) (lf 3490133))) (node (node (node (lf 1368199) (lf 837755301926486044) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 918820093407363100) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023109831) (lf 1026922976333529146) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098538) (lf 855785095410728998) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 954865381221548043) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 8486457131592242069548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8486529206778466173004) (lf 1712209) (lf 1712209)) (node (lf 1693419988264484952) (lf 999917877283455038) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 13745439023113) (lf 6641530511643681980440) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 12080513076) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7674566185375712411656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260711)) (node (node (lf 10805829787) (lf 963853891194765336) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 12214599734) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 101166478606356) (lf 15369789603) (lf 15369789603)) (lf 3440993)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 94568469331996) (lf 10805829785) (lf 10805829785)) (node (lf 1515681) (lf 8486484158687564480566) (lf 1515681) (lf 1515681)) (node (lf 127558718357668) (lf 891813891356016662) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1663115) (lf 1053936877918584839) (lf 1663115) (lf 1663115)) (node (lf 11879637129) (lf 810742497369554988) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 128657088397396) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324271) (lf 1044936280029069354) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 15435874315) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 94565516967980) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 1053958869493825620) (lf 6107586579) (lf 6107586579)) (lf 3178761)) (node (node (lf 972865490711134344) (lf 98966247473176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642841255) (lf 8043744285419708792884) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441764505) (lf 999917873659576328) (lf 119311441764505) (lf 119311441764505)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 810733702350274588) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 119859250413626) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 936849887898239002) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 139275) (lf 918833285130780683) (lf 139275) (lf 139275)) (node (lf 1044936280432230564) (lf 7822257251347178405932) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1495239061920055308) (lf 14630715482) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792259289136) (lf 972881985465417790) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46732801187861) (lf 116556286296075) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531270608053633044) (lf 1035953265466703968) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455)) (node (node (lf 120409073868947) (lf 7896044216647034552344) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 1053941275965521972) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 122055186087948) (lf 120410684874907) (lf 120410684874907)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 837753102903230488) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 10469769244) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 8634031091878768312378) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 7969786163542802956324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302667) (lf 12214951990) (lf 1302667) (lf 1302667)) (node (lf 129204227498147) (lf 11543707692) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 15436071014) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1044946176573243466) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171548823) (lf 8053850123) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 8633913994989921583156) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 792708304429285384) (lf 119311441748119) (lf 119311441748119)) (lf 3244315)) (node (node (lf 87971467575436) (lf 918817894920978456) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454618) (lf 98964503134260) (lf 104466155454618) (lf 104466155454618)) (node (lf 193520556769312) (lf 1044936278015803404) (lf 193520556769312) (lf 193520556769312)) (lf 3490135))) (node (node (node (lf 9739988966106397196292) (lf 1026906483658555403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 8634031075386093895708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575865442438) (lf 1053944574903140410) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962027) (lf 936849888703545382) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473609) (lf 1053944574500093963) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 954857687458938924) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 1035940072535146572) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 210015244697710) (lf 7969930296323065118788) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 48929945346057) (lf 8412417942723020161048) (lf 48929945346057) (lf 48929945346057)) (node (lf 101167217918116) (lf 8043699249423435006004) (lf 101167217918116) (lf 101167217918116)) (node (lf 9076798002144061472918) (lf 999890385868472328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195179)) (node (node (lf 10671579287) (lf 981868289704280088) (lf 10671579287) (lf 10671579287)) (node (lf 12819325111) (lf 12214730806) (lf 12819325111) (lf 12819325111)) (node (lf 15772442819) (lf 114361557975060) (lf 15772442819) (lf 15772442819)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 10805780625) (lf 8486276978811053899804) (lf 10805780625) (lf 10805780625)) (node (lf 4765294659) (lf 1053942375477149750) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 122058139942934) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 94565516541963) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637733513) (lf 810742498980167724) (lf 15637733513) (lf 15637733513)) (node (lf 8634004080183119200394) (lf 14362083414) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877774) (lf 909828291610361904) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 5570207763) (lf 983047) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 1026915280557473836) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 8486529212276024311894) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 972878685320454280) (lf 8043591147639215128600) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 135802505322663) (lf 963869283820683316) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647448) (lf 720652908340871180) (lf 119311374647448) (lf 119311374647448)) (lf 3260741))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 102265050841116) (lf 15235113123) (lf 15235113123)) (node (lf 11953940561512599404548) (lf 128655343566906) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 127008828350631) (lf 7674728324857902694426) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 981883680853491723) (lf 253963) (lf 253963)) (node (lf 1044936280432214152) (lf 837764096207568940) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724033677) (lf 15704342624) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 909834889216999492) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 117655797940235) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 819754094670823476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14497259730) (lf 1035953267077333092) (lf 14497259730) (lf 14497259730)) (lf 3227925)) (node (node (lf 8043618171440365453450) (lf 117657945423896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 8486529193584326639668) (lf 12416622745) (lf 12416622745)) (node (lf 120410617757850) (lf 6272586616372495335436) (lf 120410617757850) (lf 120410617757850)) (lf 3211601))) (node (node (node (lf 13221601413) (lf 981868290710913048) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 10469900316) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 8634040099078023069754) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 1044936279626416164) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433735) (lf 1035927978913873974) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 8633995055385167888428) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 983152) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 1044949475108126800) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782210711) (lf 125352782102539) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 6493929528659879837704) (lf 119311441649815) (lf 119311441649815)) (lf 3211553)) (node (node (lf 10738704524) (lf 8412670144302153367576) (lf 10738704524) (lf 10738704524)) (node (lf 483381) (lf 837769592691966006) (lf 483381) (lf 483381)) (node (lf 6913040483) (lf 101165136265236) (lf 6913040483) (lf 6913040483)) (lf 3359067))) (node (node (node (lf 9731907717) (lf 85770362912779) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 1026906483659112476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 119860458373196) (lf 58829174317131) (lf 58829174317131)) (node (lf 130857656139946) (lf 1071957877524906022) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436219409) (lf 102263642112058) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 963864885774172204) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791199888) (lf 8412679184486756958292) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162371) (lf 8781623070961850581072) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 702645112806801432) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 8633995059783214399540) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 7969786148149640167432) (lf 66526426882133) (lf 66526426882133)) (lf 3211569)) (node (node (lf 14966579351) (lf 83570937561112) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 7896125297933001785398) (lf 12819292319) (lf 12819292319)) (node (lf 57731139018789) (lf 122059078811668) (lf 57731139018789) (lf 57731139018789)) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 98966515908636) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1026920779055136822) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 7674728322658879438870) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293049477) (lf 94567329103916) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 7527091331768779194412) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 14362214486) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 1044936280431722544) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 1035922480349102124) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 119854284406874) (lf 14698569923) (lf 14698569923)) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 8633886957998994522136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 8412697181293080428596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 190221619183690) (lf 792710503452540940) (lf 190221619183690) (lf 190221619183690)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 8486340029205837201436) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 7822338323837052616762) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 972878685319921696) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 98963563118599) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 116559775957036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713499443340) (lf 126459138850916) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 1071964475802632260) (lf 2023635) (lf 2023635))) (node (node (lf 47832447000599) (lf 119854821228555) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450157) (lf 819754096684089396) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 1053968764695822438) (lf 1761367) (lf 1761367)) (lf 3211543)) (node (node (lf 18143888236557) (lf 126454038577176) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341787) (lf 1026919679543509044) (lf 4228341787) (lf 4228341787)) (node (lf 122610177982670) (lf 828753600296828940) (lf 122610177982670) (lf 122610177982670)) (lf 3375445))) (node (node (node (lf 319495) (lf 83571944439832) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 8043699236229295472668) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504384708614) (lf 8634058113476532584506) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076801099) (lf 8781623046772594769956) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695919) (lf 100064014286859) (lf 1695919) (lf 1695919)) (node (lf 8633913991695749628042) (lf 7896161321232462676012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 8634031101774372962380) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 1071975470918910040) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551489900678) (lf 8456634379) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 12080382004) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 999881589775319048) (lf 118211661586583) (lf 118211661586583)) (lf 3227941)) (node (node (lf 4228128799) (lf 954846691940007960) (lf 4228128799) (lf 4228128799)) (node (lf 434205) (lf 112162400469046) (lf 434205) (lf 434205)) (node (lf 7181459491) (lf 101165807435796) (lf 7181459491) (lf 7181459491)) (lf 3490139))) (node (node (node (lf 1138699) (lf 11543830572) (lf 1138699) (lf 1138699)) (node (lf 15503581351) (lf 1035913683719208988) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 128656551526476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 999913477626265638) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 14227767303) (lf 14026940557) (lf 14026940557)) (node (lf 96768634470540) (lf 8412697176895033917484) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027423888) (lf 1035944469373648980) (lf 14027423888) (lf 14027423888)) (node (lf 3252619) (lf 1071978771601277016) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394327) (lf 94568200896536) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437512780695877238806) (lf 7896161325630509187124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882073) (lf 972878683709308936) (lf 66526426882073) (lf 66526426882073)) (lf 3391797)) (node (node (lf 53328528777241) (lf 1026904286380720152) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819308721) (lf 954863183003811894) (lf 12819308721) (lf 12819308721)) (node (lf 1603338648727093284) (lf 1071975465952673812) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p35290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c3cf806f0012116a82ec0c30e4e1cac41a88250e1e1e7c82e845aa0c33ca40e9449d811e127282fc067063a038203ac07520034004104505983c6020c82c505d801201c282dc3791f85416608c905786f23fea82ac03d012d414e07784cb0dfd4146262805b08361172827c05b08b941363da84ee8e631cc4061504b81861c9c41a870f00e1412602d816b0285411e3308480a08b1c4c3dc46ff80b61bfa80fc16b203d410e39380c29f4f3e9c19c4faf9f5e09c240fc839103e1aea81cc05b207141061e083eca07f1c4c3bc503d81da40ee02d8074a0730104036503782d603b41848fc2a06b016c7e7503380b6010c0374fc380b63f9c3f0876904de004c0038fc29fcf016c38b87451fcd3f5e7eb82748f1720343c550318e821d3a3b9c7e10ee540be03281f70aaa056a815c1e3010640aa3cac8250f2940b611482fe8f4b1e3c3d2502b87da06743c687538fc21d4a394c72901853f1e1e080c31f8e0672814c03f00b603b40de806f0e6a04c2813d0010405409602d80e5012601bc811c7130e3d408628385a0857f021415f478790721e1a80fc05b01da07741018141203b1d043ac501b8f7a1e3c39250198ee61f843914ff5811203f417c8ff494df084c0e849db93b6267c5c3812b1459276e4ed8129025a29ba4edc9db025e25ca7ccc5050b0a3e62384c7090f8d405e27f85cea02b1b343744f55907e1f6641c87d8905720b4415472f8e5e030a3e0c8390f811db63b68f550665404e36b86f2a02307c41fe500f8ca23c7241dc83d10763e3239ac735106e1c42806c4d701c1402e27185c48ec303e43b0500980ca07d41c38158a00f20d43b650058442186c13b5003904a1d92800c7590e2720943894fff837a080a7fec16b04053fee02e80c31fb205227fcc76f1fc20cd238ec8370e393fde78787ee9f7317ec35d8fb90fdd3fd602a80a6940f021402f8221140e0b043b18ff3906e1dba7ebcfd70ec93fc602f8a069fa7076c0df80c3012a1c9c41a871a8ec3022402780a68e0b1a0c58e47038f4a030c38287308df31d843b486f90e061c3c3d18fd29fdf1cac06146ff81861c9c39586f90dfe1c3c3cf8fd39fa601c27f6c0c308ba1cac7f5c8250f3d3fa63b487e10f45281e110827094072804503868b14053f9e036800502810cde19b80c29fcb024c1998fe38e3a3f8641b87769fbf023c7eec4d101c13f6e7ec80c29fab3f540614741904a1d027ecc7411faf20943954fd58e5a3d340a043378e5e0cdc3bdc7030ef53f4e004845c8e7b20d439e4fd180ba0104076816b1f9f01b47d2c0c31f4a1c3a3a8c80d0ea13f367ab83329f7f3efc3b04fcb83c205027e4c8350ec11d3641b874c8f3720d43cd4fc78e9a20dc3944fc58eaa08120dac08b03691d0e3a1880d0ecd3f0e0a0806d1f831cf47dfc8350e1d3ef63ab8fbb906e1cd27dcc83d10393ede0798fa89f5b02347d64fb5809e05ec03e4f3f811e3cfa7d9c7030ed13ec641f8805907220127d7c76901861c0c3974fad864a0b720dcc08b03713eae110826e8373046c0dc4fa98666030c7d3c7751f4b20d439348198192032c1fe47078e0e20627d1c0f900f93e8636686f11e233c443734f9f89ce12e2674c26119d13e7604581b89e2b15ac2b684df0b851e163668f148e171c2c3c24f9b846208cc3644f998a5a3e5e3e386eb0e131c244184f959f061c36386883a9f2707fc2e74f9182a20e8a7c7c09b09813e3636686f28eff20e43bf470d8e1a209c3754f8b86a60dc27c4c6cd0dd53e1e7a180389f0b1f0c2964f838db21bca3c0c83d0f01084610881d09f0314442c785369eff11942174f7d86aa0dc2410c8210d751f0e41687c29ef7048c3ebc1210d911d2638487488f7f1efc41e87d69ef31f5c41e88269eef1aec3ed882d10413dd63df87c9907a1f227b9c3cf07a20d8416d4f71846e0c9c16d4f6f842a026c0e94f6d8dba15f47b5c13f0a913da619282d89ecf0c8c16d4f65888612e27b1c5050a1e10d400c8791106a1bda7b0c48d0971204e37786ab107620f44094f5f8b9a13fe415882d0fcd13d627a80cd09fd3d76281852a9eb7007c01a844c99e70f3c1e9808d04520c9416d4cef8ac6156c092456f884a15ba676c08f09b2109424e4ce987660dba673cce719d2193c32a8cee99d333cc3288cec99cf33ac674865319cd3d6619a8f578ec23d5641a87749ea7033406e82189ea301a423586df08d1000600480050002131c2a0845b02863d3e3d08f4d901a1d0a7a5c46b1e93188c31686c89e8f0d541b74f4581a6036401c4f43845608b43644f4180d213642344f3f89b6127279ec4e301c13cee35e86c30ad537de26a8f389bbb37f46ee85411bed3ce60f685c09e6f04040f4817b04313cd60808063031201f2799c4d509f93cc6190869e8adf023c26c84948ad315bc35f85689e5f135427e80c90b893c96047841f1e493cb626985c380d2107423545bf8b8603742df4f2b89a613f2794c1ed09aa1712793c063020a01f2792c4b109a21252791c4d308d13c8636985870dd53c7e11782d89e3b1ba42fd8f1b90521fc641c87f09e3318f47824f178246074278ac6e91e271bc4788c8271e1f20f441d4f0d8da215fc3754f0b824606ca68acf0b1a0215dc68a4f0b8af6160467d4f098da61baa783c5150a2e00e2782c22f06460a0a781c5070b3d) (ReplayFast.packedGroup 6 0x184c3485133812643cc102513183be01b2897c3b102c144b60ac81610aaa065a86fc41d0ac6437a895c1b1036a048c2d84ff985c6087c7fc50998be24262894c6330c721b22893c429084e1b22892c7a508b53f1e04283111f8d448e7df8270a243422c226511f8a2214d23c5c78b214d44760c2902ea2373efc137511986a60dba88bc4df08e1445601e84a700de444e8118094a22307dc0ac4fc58e7a3f12887c5e30c0d42160329084a21b039401e806ea2170c4c7f7510987820c443a590072212004c16251098782078c0ce510787e60382882c31f03f241da881c1f91e794406081807ca1ff1a7c34e90fd8bd219ea87dc5cb09d943e620b845aa1ef184423550f5840a0254879c71d0ead11468458450a1e309c400b845ca1df138c86550ed87320e4436450eb8612185435286909e7b0cb479e50e98bc619ea873c7370e3d43962f48646a1c71d0c13a50e1883a154486fc4df08d143763a5819ea03303cc0e380452031436e2538094a0330b9c80c50d9897a113286bc5cb040943563a182768033050c7a68018a1a7134c27b50d18b6e1722867c037089d3d6618486150d4a3d6413850cd90163f12826c80b2099432e196869ea19314a409950c7883a11c2862c71300e1430e27085c2a0f703bc83d50c180a201f285fc03302b542f620b845ca177175c78e50b9865a42de27080e09ff30c1c7fc82c0a16b19e464750b3806604741b88268a1631f3c35d4fcb8e7a3f2a857c71300dd42b60ed81bd007e01b2855c41d089d42a607f84b70155423e20e8450a033024c80c82c08edb0214171821f0ed9422e21184210d91421e0378fc11f9541ee35384c909dd41a63f585cca0b30c2482ac0e9008e0bbc7f25053821213da1d2c3a502b5413e0b58fcaa0930f5c09843a58dc60e7a1cec39d0d820e927f4cfe908b9411e02f908e80eb016c03a476d860e1db27f2c0811fc93ebe02f8fae9faf017c7eb4fd381ce3f4a7b1c50d1ec53d2e0348f4aa08703dc8385037810e414a381c4cb0e051be603086f89fa307747e8502981e213b2812c30b067140160439046940f021c834483d862a416241cc061200920de0899028906b0204812482d83ba422a412c06920f5208e0ee90489043077481b481d898e413a40dc08120a920461878a0680e3016c038407380b601ca037c05b00dd0676041819c84df017c13740978102025a160c0850581067e041819e8343020c0d0445f80c2117a22ec06108b9024e040809288ff021c23f445b80c2116a231c06108c51186030846084e7017c139427780be09da13ac05f04e9052602e8148828701740a1414580ba05120a3c05d028d050602e814088fb021c23e409581020252254c4eb09510b1604282c48903021c24042c3810a0b0a407c17d210d203641688208ff720b43fd47cd905a1f323c1c82d0f051fce41687f28f6320e43d846fd904a1bf23e9c8250fa51d7e412875e8e6f209439b480b906a410a37bc8350ded1fb641a880a8f4f20d43d347eb8fda1faa3efc7ed0fbd1f3e3f687ce8f8f1fb43e34809903620223fec81b0ff91ece40d87b28feb206c3fa4701907a1c02401c83d10051fe641e87f88f1f1e3c40848018f1e20023dec78f0f791e663c787988fc31f8440747ff8fc21ffa3eac80d0fa91d6e406875a8df720dc37d4793906e1e4a3aec8370eb91aee41186ba8e03207435d40198e02006237ec6fd00311bee37d80188def1bdc00c406d81da016c03650a78782078c18883eca0cf017c8334fcb823201747e5509b83b6426a835c4d320d53dc60468f709ecf02347b34f69811a3da2791c0691e4542960828f2aa14704247994495811e1252055c08901553c660338f18892f023c24b449b811e126a141c06705050b7e04682de85b3023416c42db811a0b6a16ec08d05b93c7e0468f1e88d701a4235415980ca05620afc06502bd058603281608153022405440a78112029a056c08901590576032815c82b701940ad4f0b81163c2a0d9c08b036506c604581b0836f022c0db446d80d211b2237c06908dd11a603484689e8310947a050a180a63cd2782c0671e09427e3ac82028edb1db41604fb581f601947da509d82ee0812813c06503d205f40ac406da04e01b284dc083022606f40ce40758b9601d284cc5ef007113e625b84f8a12f01940f4817b02b13f8618580f306651dbe7f0876ea12b058c7d1c04f00c63e8a849c027006a11aa848c1ed043111c60348470a083042427e4fab8b8a171c3c6c5190b6d1da63f0878c8ecb0c5402f81e320821d947d547538ea61da23b2c765104a1e223d6c78f0f591d2e41a874aa11f3eac15d8fcca11b020407482ef008e024a845c11102ca0502844c08b03e641da843c06703d20e240ac508583d20382841c03708a53e9e0a581249e4f014c79340c381861a9c7d3508189be192a138c05f04e141fe080807d80c601f2396c72d018541f602f83791fad41ee085907989a6038283bc10b20eb13540705073867a038239cc80d0e7141c635384eea0df02147fd506d8f361c3a381c05b010e1c0c828506b80ce18c4237501da03a0822834c41b208d3f5e7eb80c2a0cf0c3c7d550658f3a1ea641b87a8a0c7023418d80e08933023c24c472780b6030c39388350e1e01c40038fae9fb3041c10c479f81863f640a1472b81861c9c3958835104a)) (q (ReplayFast.packedGroup 6 0x362606c80d500d201942e392d10b89357e034806500c6363c6af85411b114b4628c856c9c03377c7008d5100ca018c967c1651ab138060328ddf00c635926efcddf02d605c46eb4ddf9bbe059c7004d5b84ee1d0c0a44d539ab605946a951d7a3ae1f8a834d06910894b360d581d09bb305ac0b88dd8a59701a403392c98bc2191a963c0d9018e13f27bac503258e3dd47b652c7825a473a962c7150f42116c004806ea58719c43398640a29b077c8a652c186123eba37cc6f904e14afe09081d0a57b0d6c1e752bb83de155c0c1815aa573087495bc31704e1431686287b8a56b008c0158031006e3c1c29c52b3898a128423e84350f2a1eaa958cf4508d54abe270846aa55b033406586a0a55712d4954c41f09294a9e08981c1033d4a9618680e91fdd16ae2d58f9ca547078408c8148a54303ec0e680a6a53f16b42b7529d861e09da94dc1e502914a66242913aa4eb49d434852978d921374336842d092d4a5640487dc92df4a5494b896f025a29aa94bc129025e275a94ac99b145204ac5c1529380ca056c01680e0a52320a43f885f8a51f1b3c373528d8a224a2e37186c8a51317642fc52878a3216c48e18570a50b07ac9015283a5021ad435986651f621bba940d1e30b3d49fe36686e6a4fb123425f527b8dc6159a8e0c6830bb247043325279814a0bfa93bc08f011a43f2891c3310d59205e7308e6d0cc239da3f9c7f3102d218693b886090672184044808d106523c612c837490cf448c038486190ce21844784dc185de3702453c08f011616d2430c3d910c11aee35d887b8f8e14aa430c08901160f6c0ea886090cf229c433927707660f5c43d5277867e497e044808d05fd219e47988670766497a453c3d907660f7445352758fc21cba939c3e70f0949c62ec85faa4df11e42cf526d8b061414296526b811e022c93352698a0615e429652678a2616da932c089011a0c02310c6210d91455e265915690670964180470b86fa1c2c419526389fa12f23c6c08f01161e3247dc03d00de408c40d48f38112022c0ea48f181a60344067808f011a022c47988fb1f5643fc33c88f10d063b8a930c80d1081497e1ef88a6a4bb40cc92dcfc102813c5602b80aa8a6b05442888f150a69496611a82370d91495e781857b24ab1f643f285cea4a70214183872ea4a3132c20d846320ca1202927c4210a221132926c10b09f5492e266841b0c36118a924c1190f3d491e0b78146a48b03f417a80aaa48707c41e481b0a4831b54378523f820e48f60f580e0a477041c91cc1ed01c148de270846ea46b0c6c179923384520b62918cdcf008a37ca917c655199548b63298651198548ae3428cd6907720ec41352298a0a1682913c6550bfe489678d86e8a427019490952238a32464a910c5d90bf9487e90180e101160f4a90ec4a30942369290dd1710ccd486635692178e0e20ba89fd13f08b548566d6816f1b253d567aa85a0a42701a42b45211821203ec6d5520f898e454c230520d807a482e2518094a41318f414152078ea21c8404a5205a08a13ba864c04b2191480e046832501c1480633b8cec8e6b14a439a806ea3ff044408c8d948e6b1cd4099479f80ba1e7a8fec059007147ee2f591f98dc21b228fbc0cd01961a728fac343013a0bfa3b7c30706661dbc15f51f3860e087c17182c0a3e3133c309845c9fc73f8c19a51ef8d4e0ce28f6c1ef023605828f5c55109be11ba8e1c4d923853f6e0ee8fdb028d47a61e48f68a3cf199c8f2c3e305720f328f1c7df108a1f7440486830cca478635886eea3bf03f405551dd87de0d6c1e6468d8d1a1bba7cac3e71f29476e05281d6a3b3138c79851d79e1e1bba55dcb5507ba2aea8eac4eb1025474e0fd85cea3a3175c2fd51cf8a0615d429647f98c3e1fe43f74fb98bae3ee28e6c5752026173c3f58844a39709641b751c9876a0dc28e3c5350d86181a8e2c4e30d3d470e212846aa38317e422ac7f3100d112e225802308a946fe25984f4a37b015c25a841f089946ee2898536a37320a47c451b786aa0f4a8dac7c10fe217e435a852aa367140c3e0852aa363144c29d51af876a0dd28d6c1ab03a9468636685e3091a468433a51ab888614ea8d4c151234f1b8c2b851a58dc60e823d7c7af0cd1468e1308374a34319fc377519f8a2214da8cec4430c19466e37181510741466616883d28cd31a0c33451978bc619d2401c48d0b611ebe40187aea32b1f942e65193835616ca8c8c5e700713e16041808722ca14147c287daa31f1e4c3db518d90521baa8c5c7e50fce1f04415852d0d661baa8c4c4310bf1461e2f385e50071461628985b0a307021c0428668a3030b4433b517f8bc618228bec2d1079945ee1aa83cca2f308a416d5177810e02048b75175810e02148b3517387660dd28b8c82b100d45be27584aaa2db40848b5c7db22d320ac37551678bb219aa1e1c35107ce0f0a8b2c5050b49404619283c92021458e02f87a31fd63ecc7f7800f04e1458604384cd1015457e04480fb01c1457620e8468a2b7015c0544e1d83c2078c70e51598e3a1e728abc41b22ab11748a9d06d00e145460f6810920e9453e0e38092a29b0c2c1f6514b808645260778070a28f17a433a51458616450e397876907d94506021845d227f41b4037513d809e02a289dc5bb227314642d8513783de046c0d851358d46) (ReplayFast.packedGroup 6 0x50561a4836ca82702949f8540f8056503aa08c281073d3e660968f98a81f036424e52f58bb61b3c97a540d846e08a4304540b85be00dc24e54098d9a16048b593e6a80f194c9f793c5a78a2102a02c581196d500e329928ea803160465c53ff8d0a194c7d053fd8742473e0f7811b03651ae635c852c8f7f3c0c3df91cea7f7195435653f990521bb29fbc3e303320f3a9fac80527e7205435553f1867e4eaa9f7c6d50d0a1bba9f6c3df14b537d66fa86a71bdd4fae341868b19953426341868b1a1125e6097812d12f14fa6341868b1785321e2bd8c86a7cf14142cf4f798a0a167c3668f78a7cb00e41b193e38a3a1b229f0c50522ca1efc29553dfa36a20a29eec0f720993f961858fe49ef33de43744f979f2e14c29edc5810a614f6641d86eaa7af1a0c32a8f10948308a43064a2d948228b29eac33f06054f4e9ad8cd0a7a3196430453cf8d063e829e6c70d20254f2e33486831012210c37853c9888e4f1e133860ca78b20ac80a53c38d0a49029e0c1e701c14efe22384c0a77b185c78853bb84ba18329dcc3af07394ede8b8928e88ab11542fd53b58b0229629d9c58119894ec63668f1ca75f097430453ad90521b9a9d5c25d06054ea68b88668a74f08bc19182dea74b2d441ed8a2ea74716042ba8ca0a6bf4d7c4ef89d38af6274a4b4c3d712d128ee1a08302944f289c1ef83d71475289e5a483db144d4e8651183db168929061ef83d714814e7e193869ca73b0f7c434539b8d9a1b4c59f53998b0215d45cc5397a4fe3c2459f4b4f8b022da2516cb4f07b628b29caca1f07b62d027cac6d91f2944ce0739132a25b07dc8964fc783c63f1a03ac0f100e93f960748fe48ff3193c3fc49318ca224c298fc0f3263d43d607390f48c3b1b5430e52c581e24b12959c41925654a9604092a4a3df03dc8f7509d81da4272907c0f1241d14d62c78534a26b133c89a5019860e40629c9c4c920851c0e07887029e7b022479e531582264c5204bc047012d4a0e3419282a45f194491750db81d6436a91fc31f247d4e460f685c6a29f01148a745a78a0e169a88ac0eb222942b60b890aca04b03cc8125005899a4012503c4cb140d20e61898838906f05c441b5347898a4d1a976c1f325d94cb60f9932ca62f011498b52bb82364aea9c7c64f23a148261959208a70f0ecc8d1482d80ba20b240dc0e5103516ae0f985aa9ee319bc7b84f1f86463c7a9bed37d270e02aa9c6c05504d14e2e24c84970a264e2620f853aa70f008401182db01be125a9c2c61b0df14e0e0d585b4a70306ac9bfc5b30d8e0f4a9bec0cb019a0b6c01b8496a6f7138c19380e0a6f313ac2e64935810e24d4781893ca6e71b041e6487387be21ca384d3730e123c32440c3dd11014dde0d5934e912f0f7444b537586b60e7a9b9c12d24d11cae3958003002244fa9b8c0ef0df14dbe0b8803f22614db61aa83cea6d7105c22f536985c63f828aac4dd064e19c434d46f9a2aa1be29b3c4e303f2171294ec22125394d961ef83e1152d4d8e6ef8d7ea6c31b6c36886d71a854d7e6ef8d591bbe05b46b2535da6b6333c3408cd4a6b71a143418cc8a6b3271432989bea6af193c32a8ccca45b33149168cbe906b00f441a45ab824616aa79ec06301f23cf29aac743028d4d4e10e831504dd44f607c913ca6a3284450a843314254d3e28985b2a69b1b24845934b8bda00e2788c6cd1e221bba9a4c41d1e454d1e20c84a108f94d161e983fca68718a49574f67845e3d9a9a0c04d0bee10da976c4db25d94cfe2f7848b0ce91a6611382828d2f1a5c06f8698a67b0b4417e46b78d0a1bc442087830ff60dec35b861e8ff3175c8e886850ff140c681881a0a677015c0534579894e012407584c7082e15e487c879d1fd61e4c3dc84350b0613b22bcc4a7009203ac2bc857d086a463c276529180a601f2498c6cf0bae4a443744929926224ac2bd8928926316042bb8930a5eb4bd437452b78c364ada98fc1c7263d4ce60e680a8a66f141429553358e1a1bba87ac04521e94cce3b1826ea6631974350532f8b3a1702996c5ad03654cae0ee80f30f3d4ca625f84f68ee70afc3b99252a64f1d6c10153258dda141497f532380ca01a42b480d901aa46ec2e2532189623c948dd844ca63f0bbc049531d8a4a113298dc52502654c6638b877b06654c5e0e380e701294c5602281c102654c4e09987370e9d43d60e390f4a1cf011407390e6a6231b0c29d530f8b361664986c5110a754c2e1bc8820812f0bbc04b530986ee3f5a983c21d04dd1876342861ca60b01a403286c30d7a15c2981c6c70d8215c2980c6d10dd54bfe384852aa5fb485c80a52fb84423eba7f8c30f1fe114d63718534a5f320ec80a47778eba1dda97bd00304e14af60b681dd041108960d592bc844708941118700a5eb1c0441352f38f423fac7a68fef001a050a978c5e10c114bbe36186bd0ad94bb62d685c49fa7020c7e952eb8f521d8a324c31520b5191632486bd0c89439e0e390e6a5d31cf40a052e78a2246aa972c6cd0ddd4b8e24686749fb70de418a8fdaa5c3029426052df843a4b0296ec41b08f949260f09248a5b7412484d52d982ca173a873c09521ce04ca8aac017000e455296bc4370f261c42700c06500c6380296ac3d711c14b4e387879b08b545668ac8094a5a304b42985141882e450281fd03f0669))) (q (q (ReplayFast.packedGroup 6 0x364a0784fd0971537e2f382510c19537652080d705a653d2a65c6c30d8e148c30681a719e53c5e12b859104263c5c2f286070c1a0a8415181969e2f084c12b859128560224050809b2996126c78b84b909fa036406f80dd29ea53ac52080330bce0f340b086070c1a100c15181929e2f50aca6580a10112503ca7a85e72972181c32c86e489373c5c2914257a9be1124220844309360d541b8837304ae103ca76449ba9be126c2899377035616dc26d94dc8937126ca6f84432a05543e2c3898eaa1b13ac5ab421184223c540ea550b96d254262bd8b5a971f2e9c2bd8b8ea32b46548104b99972a267c59c85071ed926664cc8bb3173215f44d155078bb61a043334b338da61b4459955058ca62d8aa6fd30d29bd540e5b28b6716d62d5ca408b5caa030f8c20954ff890613f2982c5c52609539e06b82da9333539c4cc857f1721539e2c3857b1329537e29e85990a761b1c36194df29ce183410981d700aa532c05591ed019603e40c68a4129fd537ea6f82130a76075c0e886c3233a181c15194cb23da0a840c654ff88060f32a65c3af299553f63418f10a83749fca0d54fb879e0f4404694eaa9f3022c04683d0a9ef161c2bd89b6a9eb53ac01c94f3834e52a2a78c9bb0afe325aa77c0cd0b8153b647981d703a23c540d380c7007153ae1b08363007153a62f38238a6df363c9b78e44a9cf0754a548211004202aaa15d42b097d539618d82daa9c71b443698c06a9c304cc7de8204a9bf4c3c29e449b8936144c0d585b726ee136ca6e853aa0d31a0c2759068a9bb110ca6dc41f092d535e34192e4a9730d842f386c8a90311e4941449b893651e61ee8ad0a48313ac65651e789d6334224dc49b0886535a8e3c5db0d16479c92047e98b0e52e47c089c08937471ca3c91c70ee6126c1ee94810fd22b34941847915b51fa67b294db09ce1f943f487e3100a1c1c7878b270d061bbc37a86ab0d620f8c32686670c0e0ae4a5054718d660f8c33385a1057251c2a6dcf6509ce17342b9853ca9af535ca6cc3dd158541a683492e4a9af0f74a5d94d5250611e455e54d587ba2b32a69c6e10502178432c8642a9a319349888606a38f1b34a5d83dd238e209c78792e50d062b32a67c3ef06b60e9c9ba83af02b553361ee8b10a997514c8ee83ef039a290418d8412a993486480a54738d0a194c35551c78dd61ba42b9864d238d4e26323864326fb1384234449b811e126c26d92ed0b8a46ae06d81f91ee521eea5d847309364df41ee8aeb15c24a0c577449b87ba4ddc43d8b2b28e62aa4369849b161211cc22191ab0c0e193437488290fb23c0c9738afa90f70f749bb94bb15864ddc2399283164e21ec58e85e12992126e24d842b2711532622186070c9a4054415948f29571b1c29d54a38572528a3b9c3dd15890fae34186d9202a1e14414882f104e0fa41f588050e0e3c3c33486650d5a1aac34685df01ee1dcaa39d1dd29561264a39849aa3571b0c8d554ab8886503ca2991dd034e290406f82d3093a10aca5545a583321692a2ec3ef23ba1b8ca2e54c783f607429bed38128c24df29a6c03906c24d32a2fd1dd07de517aa62c41f0935530e2a394c18f9a1f6aa5fccd10caa3302a5ec19928a5309636686d3184952ee1ee8acaa97315ec64e54b787ba2bc2a5ac28f0c8952ce37085ed0d9152c636f8598a95f3d9c1e654ad8142111426054ab811e50949c48038a9530f4c1e7832505b5529e7c08c98a94b0d6c94654a387c60f42a50c6c50799527e80b86eaa93b4d94518549b9e361b9aa4cc5e704a21822a4bc6df0d915256218853aa927144ca48c0590a75523e3ed88410b464fde9fb8f8ca91b0f745774a4194820b6aa45c3dd15d951661ad83d4a44b489494453b7a8b219449db487ba8b23ec4a3d47f790f61fda50ac3df142952263f087a2a90f084c0eb5485886631fa520c5e714812c361ee8b0c96072c0c1ee8ba2a9072f2c592c3dd164952061ee8b22a8ff0f74519547d908a51ee34586d50ddd51e61ee8b06a31b0d2440f918ca8a310cc8da4aff87ba2bfa9f3c28128a1479628285d90d9a4f9c3ed87dd0fbe20344048845068e459c8f28f8ca8ef0f74584547585720c02a39c0df006e0b6aa38c19907a151be07d80a6a8db04ac4d2546b95160f8451154698572459aa33c7ff0f451f1e3e387f6a8cb0f84514500f8bae1b3c80751918c1e18242239190a8c716045275461890a06ac9c085b30d861b1c67983cf0c1a0c9425a82db03a63dbc0149284a8bf3d9c9ba545d9ece0eb49ba544b8d9e512aa2dc3dd1435344e2bb85811a2551662ed868b0cc94df69be91aca8af0f745094a1587ba2852a2ac4dd01c1514e1ad83ef079d51463709374a89f0154054528f8ca24a3a3e3c7c70a61513615b913d0605512e32886e8a8931b7c3205447884a136424b54458d8e0f3aa21c25d05f9510620f93baa87f0f340f881b290e721cc45e543d89a213f2a05c0cb019a502aa1dc6df0c9550e61ef83d7146d50de1ed8a1ea86b3c1c29b5433a7d23e825e0cbc717922f2c9ff8bc0a86319545b3542f8caa295aa16c9a51e422cfaa15c49d09a21302a14c587137913fe2e784ff0dcd509e32a8cd2a84b111429d54238d9a45a2a10c3ad0739507e019803505be037c24e51958fb24652a0ec3d718c9506e9478bc4a83300cc7ce5417825a) (ReplayFast.packedGroup 6 0x1dcc1ee8acf07ba2b0c1ee897d15a20f74a048479159525f6282858107ba2a7c56e8ad706921b4c4a2d40922d21bac42088290dde197c40f492b9ebe1baa300c257004a0eb430048d383a2075407d80aa8c0347747b39453034e068c1f79375073a1b8c0ad821308260c6c30046b789d61a0c355460194820b6c2b3c021006e1132242c5e123f1111e23c940887d725144e2409ba4361ba2012c4851ede0fac04d8519253216dc27e84890d6e009204dc48507d6111c04d843f004b0094241c40903a1026e24d84470c023dbc4f782570c1a24ac67982a1053a1b1c36094eb01363dcc20980db01be084c4be85c50b3633b42b3409b87e20fcc0708483013518064f786070c1210fc679802529d6100c20386008d6f02849df448587d6095c04581ab0346069c2238c0f0d6e1824303843f04a23d14a7a849d0b8a0194063921309fa166c25e83b90909111e01180a1088e50aa35bc64d03560fac12b8c0f0d6e234c218865928ba2f043178b4f16d24e5c41487c1266e2d725e0c42f14122f042c087729783282461086e710521f0499b94d8969f2e245c38b8b29fa2e324a2c5831975234e0d5808b0c1a0a8414e82511256104ca7a81cd128a234a35bc3eb181e1934045825707c60f241e383ef0806101c64b8431087e181432c91ab04d61adc3178bc116d23084a0d9433105e2f3c5e287fd0d02176c30f46b787de0f1c1e483e3035646545a78bf107c6335c6668cdb0db21ada5a7cb4f0b023e3c2828ca4969f308437388270f023e3c7ba8505169d46ae11c82ad00c653d28cad48b0116308448086e929ea209c11c8be10f0209ac7ba4f8fa32a50042c08f8f2809465697f86ec9f1f32f434187849eeb0d24369837a992f0fc41f58c0f034606ac045860d04a224aca7a851b192e026c259840903ad10be1ee8ace8137325c25f842f013641e264bcf8f0972120c0704c0f834e068c0d5808b0bce17947a2930529e92d3e6098c0f27fe30524f7c6c50bce52a2012c3cf07a200941b08f16928f1b3c5e2462f96be2d3c5ac460180c6019c15a4485811607340c68063128d0fae1f581ab04ae180443d85c701a6036406f84c309aa121426f84e30c5e3dcc2db843f088e1b1c29080390b22321c1e9821b1ece514c2018409080e05847188ed31dbe3a6c70a8ec11ce238fc04181e101ea262e30d92c090f7033c8d5462f89aa121425c4601a8c24e0a291c4db0b8d126e044808f018a034c93143eb8a46095c1f58c870b22111c21f88f30936262c49d840311524bd2291c257190e16442df81bb1bfa24ec20784031dce0aac9b7402581160094a7d449b992e0fac223843f11e618044c5849b081e10249b9852289370fac21f844711e618044c58c9704ae074424d81a70c5e100c1e686c10d8a53ac941890110f60ee448188cd1eea2142317c1d123da095c2c88447087e465429188490d7a18bc304498ba81a3c5a317c8f3088e10fc0eb8fa326c609444f7452384ae16448ca88f326be53d478b8027018e0364a0792cb0a4613f490f84bd1c02073420483d08c0323cc64b85bf07d6111c21f82570c021814317840f080607440eb934d0346026c8de84b713161b0437286270c5a0f3427282d31e2d262e2df82570b224d7ca7a8901190e0ee44c58dfc8c5f0fac30288f3192e095c2c88447087e46543178411042a102403e934d05594d7e019852329714d360338f6725eb53ac1e6462f84ae2124302860111e616fc2c88447087e074424d81d70346069c8f6809b237a12dc7d19363243e4a0c36086270c5a18bc27289ef05a700a411c82d301c14a0ea5c934d1e8a019c03480d70d3a192a90fc6e5297227be42894f4909321244f75195842607448f68190992f095c1f58591088e10fc1ad91dd12963d9c78b8c9728193c5ea7394f4992f514c0d383ef075a544c10984130552065a643c9ef2746321c64949ef93de3222504c3dd157d27be65d8577192d26662348644931704b4428494b811600bca54494784a253d24a2c1091f1d0fae12b859107d654442f286070c1a3c5c1508999127716fc76d492b818e53b2469c97d29fe130243dc94d129624ac49d894711a6251428283490ca64bd21f5c2571e2e545c1f58849a74653dc64943eb8b7e3c5c50480350bca183430382a10516544c151829d0cb2193412b80312a2e16448ca8215081225f4239887b29760fac66d884913864a0c4f7497d897e12e40e684fd01be3dca1f5c5e50c0e1834150864d0b7e0eec239887b29760fac424c12d1be10fae4e183dd131625f442483eaa32b00d4a89815d0d2e00ac0eb81d108264d8c04d8199034654541f8921f090612e42739195279e308636686d30d9e3082504d5171e2e095ca1580890142026c7d194dd29da4774a7a94eb00660f340ae8403081228249d1935e941350ac04480a1013653b4a7a85e70c0e1934a6e94eb07a606641e6840908060f8c12b94cb29721b2c78b91dd006605747d195170b224d8c50484b909ce4f3c8cac9ef232a279a9e7cf5f0dcd28262df847310f652ec9e789ef141228148f19164a79f1b9c41487d922ca27c49e789ecaa2f16fc78b82570b2254442f286070c1a0a8465d94f11db55456015803103460f1c1e58413065e08540e680e1090612faa89d45307de068c0ad839caa2350ac04480a1013653b4a6f94f4a9db)) (q (ReplayFast.packedGroup 6 0x1b7c1e694250d9249642f58f16954f49b458f91dd1ece2a9a58fcb3b16072e5c4d0850726c51f16551889f277e1f14a2e945303322c063e18b9a8f8b11ec44f93bf0f8a2cfc3698bcf0a221954a4a92248f8b4efc59f93bf113e2a8c386cb9b134a50b4283935e88f72a8c44f93bf05a64f5c386945d16764f5c5c488c3117e47943e2847b160220a441388310fb23c3c3f592291f1a173c2e681db07d203d48264b01a8624e5a553c3ad2a251c3655182d3113e4efc9eb86cd0e1a2e5a546ca8d15163e044bd42e9960e0f8c1e7819905d11c36386901307c60f3c0cc87c295474efc5518aa7046e5362553c23716b92a8e44f93bf1546201c5ae8aa715be15eca5b4ae1875a517a56fcb0307ba4f5c5824aa7a77e2a8c403947716b92a8e44f93bf24da0b4c5538b1f15464774a298f670346533c3708b0315be0f745918b0095472c0c56f85d907ba2b845518af10a06463258fcadf24da2e8c58f91dd28a63d9c0d194cf0dc22e84591c68b0ca23c4258fcba315be1b3459a870d1eea2e92553c89f05a64efc0d583cf163e2c8c1ee8aa69647498c1f1850107ba2c8c57a8b2ba026508c4204b2387c606aca2985d91076463493f865515492c7e58f857b27322dfa58fc3e3160f1b349ec4adf8af6160467a4aa78af6160456f489fa77e226e2178b68846f252c0d58cf329520f4c7b38236900f144c93147c38af633a2127c24f04be00e2176c47f09d61284498869085a70b4c17693bf100e1f0ca2981a3033247747b383ef0b0249b444f8b090a0a5174a1094cf11362bea44fc7c328a6068c0cc91dd1ece0fbc2c0926d07ba2ea4282945d2842533c5cd889b826e1b2c8d547c3a90616042ec87c310f72c2428283f2900f4efc176894b03560f4c67994a91ece08dca4192630a0206aca2982d30b0217641f987c387ba2daa1f9ca99231a2aa2176c2d305da52345c642ed9a1e4724a0489e1180a161c36982ed08aa4db2176c6551a210b4e01282d316320bb41aa8bbc85db00941698d03163234f41768d23177a34e4a048c1d06e633cc0cc92290fbe21147ba8d3a85db0b4c0128b191ee62ef2169c2d316224f3c9b742d3a79e4dcca068b2b152e2c8c2ec82d30d8e0d6c55383f3160e141457c87db100e21041768b2687e72c8c2ec8b2b0356498c8c985b710f616ec23983f307a20ae47d88b2687e7227c44d83e307e23e0c070883f1ede08543d88adb03a610cc04884ac85a72c8c59582d3160e14141f9819924521f6c3ee87df0f8620244228bc1238e262458f8af9154e0fbc1d786e125292be61a486d910190fcea2983cf154e0f8c1a486d924c23e0a169c89f03560f3c1e98cf329520f8c7b38af9046f06ac1e98237006e0f3c1f992230a3216ec2db82d31ede125a57ccb2b239a2be2a06d3cf07ba2da2a04c355239249b4a04537395da4f3c9b95409a3ba0fbc1d48f67252a1b8ca894fb18d063dd47d88666a79f0d549dfc3b306e14e8e1ee8b92a2d70f745c14bbd87ba2ef240ac0f70edd0b9632a82e485d345ac91442e585ca20543f8880524e20ba49334f1b9e361bb29b9c3dd17154dbe1ee8bb2a31b1b4c8c6536d8dce3c6e78d927093c716142bb89e2a6c73c849afcf6d269b1f2441353058866320297fc50723554b661ee8baaa5330f745d8529586b652bc9ba52838dae141c7aa86f2a4db00cca7952698142075a5cfc19903a12bfe57f8b9e96372c6c1ee8bbea4ab11e48b3415da3da0574019836329514736a6391cca3c3478433346f58afa4954781445584760dca176c5d90d061bd4a3886ee85cb176435682e505da115493345fd886217f28ebd1d70b9d34b669690211a39499e2ec86668e0b1a2c38252638356464c2db887b0a45487e24494eaa4370f7458b51f98bd653d28d5d021298215228cac4db0b8145b694a8664a16f01a485b51698356499a3e2c47908664cdc9f087c503322024a3483d2a0d3449c2384f9f8ad615b47c7c4df0b893d7e0d58f5f26d9180606685c6804b00943008f7383564db41aa8f5f99e6100c7a34f139e261baa674c6d122d9309627185c097a311cc7cf4bcda4d24b642a446018c020d546744bc98a361b225bdc68329912dde366858122d21f6c42092291f1a06641f1936c967b20a441388051e1e471a12bc25724512a7e2758acc93df234c2e8c05703a912ae36a8c9a84af1f7ca3e40258c0206ac12b8025095617445e68bb316f613ac5e48bd128a62cf47ba88450fd618bc2e645d18ba2095c30081ab004a12aca298b590b0227bc54f8b7716fa2cfc27586d312552dde366870d29ad2a7ea298b77184a3d7a4f7c1ab13de2f3c366870d178e3e34a3d92e507c63dcc5e145d184ae12ac317860103561744420882b0956514c7848b368ba312ac5d88baf29ae2ed2255c02504ae18040d59453153e53341ee8aed16462b6c5958b27154e13ac7ba883f108a1ec43f585cd0ba215d40fd8af903a6146404885b708e612aa7bac6830db21bba7b9c3d1079e19fc7b386c70d82192ca2385b6953f095c30081ab28a600943b983dd157e160456b8acd153e1b4c375882710623c3c3f594d70b9a13ac56e4a9f953e41a45544ad7984a2c8456b8f5f89d624aa64bc4db092d303e27385cc978304b49364b4f84525392520c3af233525f61dc81968c03180401295028c03180401282571412) (q (ReplayFast.packedGroup 6 0x8f62b98536846f2bfc58d82370d9a1bac2838829104e1f64402881f1e1e08f4781425783fa00940ae86c724c608041aa8b1b05a62bfc1a383e9046e140c121c6cd128908f6331865f23c105769df802502ba08040fe823d1f0211ec01281fd0402057440393bf15fe08f458d86cd0dd6209c78794d7117a2eea11ed3bf004a0574403820103fa08f42bd8236847b2bfc11b86d10a0e22ec58d4237a7462bca0aec15d046e08040fe8025277e2c6c1f98aff0d9a0ba41f4415da4da08040fe80250a1e0574a0491dd1ece2c6ca2981a3299e1b840cc8aff047a1f0c1ee8af2847b2e0c12b8bb682bb07f4012850f04020b4c0ae8b1b15fe08f43668b831726140c45d423d8d9a0f743758ae515e6140c5cc415d8a1e16fc01281fd04020b4c8e482430b2a05743468e210d1e3e0c420882b047a3c845bb89d68d1f0f8c1bc917b1ece3a02346c6d31a32341469289ff0a0e2a9c786450f804a07f410082d303560f3c1f18f5f16361b3428783dd279a2bca287cb83239a2e4a23dc587130a0f744cd43f38b020fa68b58ae486c71b8c92c42d39a2615ec67b4243980230345bb8c1e847b303479089e8840300940fe8b19279e2ef20fec1fd06aa080411e8b0d175d08f61008773113608040fe8355151e2ed4172929884030804a5d81fd06aa2d94100c1fd06b60d8c1b086c50d8e226c1f982d3040208f47c082430b0e0f744bf424387ba2b4445085d90d9a06ec1dd918d0dd64f5c414882710621f644028f0f0fd645d4582850f0d1a4b947c685cf0b9a1a3c38281df01ea226444a88930e521d340ce85a308e611e43e28ad8847b080444d81fd06b608f42c083dd15de2a845758655278a3dd211ec20105a6226c2ec81fd06b60d541ee880d114217648c693d7160a1414575420187e6226c0fe835508f61c340fe835506b6226c1f982d308f60d8c1b086c5068e1b1c11e8a9915064f5c100423d87e611ec169889b03fa0d6c1aa836306c21b141a386c7047a2f3c59d82018d9a3e042ec81bb07762e941218829104e20c43ec881f1e1e1fac46088c51342230c45f850f1f1a51ec34685cf07d2077c5e182010e5a1d440ce85a308e611e45bc87c5a84a00e421e8f7e84873e0443d423d8bb21954172939711962ea44648b3f105220c4369881f0fd64db491285cd047a090c2758f6288f7226c0fe83550f8a1604545847b17191f16169889b03fa0d6c1aa83470fc61f1454c47e38bb21f8c36682e5174a2e24282881f23712826089902a8fc717645d48b3f171a1414369881f10522ba49cb42d387e607f436381ab244616dc2dd82d30fc521ee790898e8fc707f41f992230b7616f43c6889b10f61f8c2c08a088fc706ac36385b708e61f8a450caa927ae2a923f1c1d103f608541ee85cf0fca1f8c4028f0f22ce0ae41e883e307e23e3445080e090f707f444d835510f616045ac487b83fa0d541ad889b03561b1c2db847310f6267e0d58a6e90f707448e987e50fce1f8c402882b1e1e459ca1694a31f191c367c0950e87e7226c0fe835b06aa1b1c931870d07ba21ec28685d907e64f5c552899f23190fce57d850707e521ee5788b090af62b7a406c87b15dd1c360fe83550d8e498c1ad889b0bb20d1c57a950b0e1a4f5c56b470d96662e6c59f85070e1a203410987db16692bd65c78ba927ae2e9256bcb0116762b5c5814ae98caa2f3a44dc1fd06aa226a56bc19914dd0b4e29d81d5096a4e2a0fec1fd0ee60b4a551c6df0d92227e2f5934a900f08dc40342d383fa0b4c9df8bae85a70b4c44f81fd277e2a3c1728bb0930f06ac1e7489f83fa32f2447cf0705db10f429d42d383fa4efc5d941fd913e0b4c0fe857b0b0e160417683dd15ea261c7c08ae885db227c0fe85810b0e15cc16982ed07ba14344478f8115d62a3632a894ba78a535a447d19f130114362bd8ac083fb0b4c551889f12962a3457b83dd03fa3e045748505173249fc32a8b2083fb0f7444788910d9a261c3758827106220ac5cc8f0f0fd6523c2868f8d0dde17342e784c9063203d40fe873128ba1eb423f849f15ad2bde36683dd15ea141c45d4a8d92962c94169494b85a62a8c44f82ed27ae2a3445ec3dd0d9a22f4280850515d61bac4a58829104e20ac4028f0f291e22548e38f8d08f22c741f18ad90dbe0f34a12925923f21b22546d3d707ba22f44cfc50715ed22f636688bb97321baa176d47905a7227c9df82ed0af6161c2c082d3172a267c7c08b8685a70b4c44f93bf05da15ec2c38581151a542c4c78f8108f72e24172c68305c90b4e44f82ed0b0e4efc169950b1f022692176caa3113e4efc23d8b1f172e0bb44cf8f8116462e1c93f850517310bb636688bb117a2e84413883110562e6478787eb291e14347c686ef0b9e17342628319040207f439887ad0f1e0bb25d0cf2128ba2ce25ccc829104e1f6478793f70b412e5e9df847b17952c7e5ca8bcb163e084c591927f10521f6459acb9f20412c8e32a8bc6963f2e5436886eb172a20a441387d90f924084a5e8b98954f20a441388310f821f243f58bcc8f8b4f5c54a447b9546227c9df847b0f8a3e0410981d103322a9c9eb8b018f862e5a553c21303a206647c08b008f8b11ec551889f277e1f149eb8aa728ba4f5c59d93d7154e14444a589a11e4220a4413882b100a3c3ca4791c71f1a11e45e183e316f2) (ReplayFast.packedGroup 6 0x209c18c87c9120a090c78688310fd63e4c41387c90a0e1f0c2a4813907ae40aa425c6c110ae212c37088590d961af437589d7105219fc34587d910b63c0c426c4730ce9212e4258b070f860f8c1f38199079e2132381c929243e243448c890301b203542e389070d96019c0328063123a1bac4eb8b07120a20a4413883106320f8c28387c30fb21f243f591ef1c3a3c0c2a485470b9a1b94466861106f21c0c6b7493380d2019c7408ef323ca24cc37088d124362c1a494c90d12321afc2b985371251487e06c890d01aa171c45492d50d7e464c9ce521b80ce019474083791c41484e3388496a3f3084c0c651ef80ce01949dc48f787ae23da8f2c61b2779385e03283791c2d243648c86df121a2474a038912a3c31604a4f51d5904e474e78793eea39b485c37451b9a4ce08ec15c82fca36746cc41451ab80d2019c03286e11a4a1b141d351a9a62218328bdd18105a252823fcc6d50ff145ae022931ea29f131c9625145861a47ba854c165215144fe05284be9e7b07e479e409781d2025a883c0e7229d42be0b490ae9fb7017c7ed4fd580ba3f52823c1df22890af615e9046a1b701749794fe98c363fa495b50a983ba2e3a82cc7670e2a01bc00382709f2305ac9628f4d10460054002913e9f0f020c9244bd980a23e1a19dc3430676038259ccbd907ae2ce27bfc67f0d553dce084900c9edf0c8491d4f6ba80a323a7b1cdf11afe059c70a483b907649fa7afc30306020cec16f4a3b813228ea7aac0db01ba1a727a2ce9b1ca6372c82c8e709e63022c04785b69e2f05542b68b150ad53c4e0aa83a2819f022c04780cf1f56229a753c14b0745397635f86c1024939365538aea9c0b17846f1c6e105024e226efc0f90155376e2f284410c0d370630786090bca11326abc17102ca355a6c4c28d074d35a636286bd0741359613d82389abb1d343884d558c761b2269ec5b10b6e44ec0f980e09a77134427b4d258dc2191a691c5130a2e3e7268ec5e704aa182268dc1e71f3934661af8f9c8f1b1e3458280389a2700e40d394fa97931b8c5e448c1a6c223025c0cb81266e2e7266ec58719b9343e6ef8d65259e354267bc4410a2a14ea67ac6df27c533a6045808d07a531de7428dc11c99307ea0c82d8983b3a3474d82e71b952e860478ba0980307e41e74be79cba374c1778ea6979b13542e348c5835223124ccc51925151f8e3f189989797251c93d4bc786360c8433b4bc186360b625dece531b960bbc74d4bb983de056a5d9c04921b52ebe0f7811b02b12e8e1aa91c89743107c01c4b97986216046154ab187ba0f5c5584a9987b20f5c54c4b87970e378c6aa816b1bb52e560a1800d10152e3e0888142970f2e1c6ae81711c092e1e0b281671ad12dde1fb8f9e966b0c9416f4b338cc20b02592c42b09292c8e1d1839f03ea056a590c0c929dd28261888a08963f36249094b1b8a4616da58cc1cd032d28261e08a088d430cb43504b1589be11aa586c5730ad2321a585c48909710e961d2839c960b14840d48b051613325c2db4b058b6216cc24b81a91e8906960d285b2960738546bf8e9b1ce2208471f4b0197c22f9c2c08bf08e171b343858f8895ff1b8455386c895fb00fc0374afb82263f1a57bd4f729e12bd61d18af3823e1b22578ce9b1ca60b8c7464aef8a9a154c7a14aeb8dc64f8a1b7c6090d8a0dba574cac50b022afa572d33715f92a9e1ae8aa695bf015c8544ad787061b22554c5590a9e1b22553c35f00712a8626a84f694df29bc4da8587191129be2c28581137527fe3668f1293af1b3499a43eb87d6324a4c2c6e30a3a0d7c364494599b6251464a49618dc63e424adc0a5097925360a8839c928f166c8d48590928b160465e472b80c21caa491c157234d23661af839e919302640e948c58a4216ca460c6cf1a3522fe3749015128d22f69208c7691770974180489ba78a4b9244ac5e305a219dc33d84dd011e19fc8ee8893112a1b0445f88bb03564dfc44d83d1220643bc965864d118215cc45e48c192c2248c4ad88d9129a1b648ea48bb917622fe16885e30cf619dc26e8893112a1b0404780a5279249e4245830129d63cc4965860509fa130245ec8930cfe06ac9bf83d1220643bc965864d1e22247245dc2d10bc619ec33b84dd28821252450c3f1220d226e44981ab26fe0f446c491029133068c1e84895811e0f4c1e681a303560fc4070802b092a101c93c489381320d0c17f487b87ba2d9a406cabf0b0a25fa403c3dd11511f8e36f86428b2b1b1ca1281ab0b291f1636686d11a391dce32a8acc8e1b0f7443f468d85721a32382c1ab0b6d1a3e17788348d1b11cc33545958d8e49ac90f85b68a1f1074236447b8bb219921f9c2b521820aba1f4c3dd16750ba6127836e85a703b403842578d06486493f42438a0e3daa11bc433190508063f893f283fb0f745ad415d8dae141c7aa86ee804b07f4012815d161608041aa92d8840307f40ae802516164efc96c415d804a07f40ae8b15279e0f745dc415d840207f4012823704863e04a14802502ba0d5410081fd16361b3437588271e1e535c90d8bba848700940ae8355068e08040fe8b1b04ae0fcc57f83e90a0a090a12bc02502ba0d5410081fd07e600940fe820102ba0d5458d86cd0dd606ac41887eb298e173a11bc02502ba0d541a386c7040207f49318257046e))))) (q (q (q (ReplayFast.packedGroup 6 0xfaa7fec55b0ac23e6a576c699056d284e0768ffc901b203457649e192f227824c0c9812a2a284c0968a0aaa2b04a40958a8a930326044b2812f12f5544e31e9236a2db141c8b64df9aa2637e42528daaaa27129c2508da8a18b03c4862921aaa2305ac0a3550f83d2056aa85c4c70b9613c2a81c1111fa9114e02c845291f7039447d54ff8942486c33087b70f5211fa90dc4a1243553f607884f1208a01baa7dd01b09dd53de3cf90db002a116aa36c3d303e20f32536c97114da04b4515497992f251b451954978d8a19bc9a2532784764cf2067c5c5019e03828dbc121036144be29489b4991717dc64544ab8dae12aa471d3270e4122ee28894969107220ca7b418f832e44bc0c748839176220c1ec88e3236e0f7445654f79236245432a890aa9eb13ac2e9452d8a0615dc29654f38a0a04ac29654f181ee1dba8b6c47922da167a067c0d3019d20ce8db8832a9df1b0436286409bd7059c6f548bb8112023445d54ed85c6367aa73cd990bee3692a72c08f011a19eaa70c1bf040946de046808b236d17f628086b50bfa14ea988c443262246726abc5b71aae16c2a4dd49b2511470626084bd086211cc8e054dd8426476aa6dd4d9059a4bd2a6cc039035e53ea2cac1ab0b2a074c20483cea99b023404790e8a78f11249e354cb85a24cf418080fd0151532617a8760a98f137486554c182024302a5ec4870ce952ee325865aa97316b479c4273843a09caa5bc4b522b552be0d59452a94701cc836d06d1209527e2c2898ea91b0b448ee548b896e456a8acc0eb120a128c8ac548983ca2e3a819c0f1206550661d89418a76732cc9d98c8aa9070f5c5cb49fd934609044fe4a7394e604b451849f58b0216144fa497d842625f2459c04b1165030e07b80c2a8fb1b841d3547b8bd219da04dc5db0d02194c04d45fb866217eaa3cc5511e8110ae21585a9093951de8da93aca19f0084867547182020862726ce4d00713dbe2718f6ea8d312349c1546189c6136c8a34c0183e63002732c313061e0c1c732544581de0c1c10f804105c60ccc3bb8246a8830c2c82a542d806e00bc014802125e950ae98c9038a8531444a11c6e302a215b2a0dc11103ba53826efc04f1bbd49be283926ea83305440c9540f8d06199aa06c4e327991b5632786850daa204aa04c31504e9501630b92c4a70b133c9c253f78a8242a29fac0e500e14fce0ef80f50e614f8e19382dea7b3134c23753d185020aba872c69d21ca1a7a8e6c28f26bd43ce8e686ae8417039c0e3931721e6082a9e6c32d0d394f1601e8092a77f04640a153bda4b20b629dcc4db0b5a4aa29d1c4db25514e662ce81b2a72f0b9c1838332a6ff18148fc53738eb608229b8c6170df14dbe20d84cb08b94db636986d117c54d8e26894daa66b007c99a5361952a0f5c55b4d5783e606c26a7c1f702bd216e42d8d571a9d4d7e1ca8389082536de04280831b6d4d2e30191f881870c34061476f843e0b8c3b7476d9b3e36643b68d9ca66b00d4227531f806e00d41b2908aa03b077480e8140a5e705946d052d9843a09c296ac7990e49435e07a90d69773046c5dc52cf803e01f2965c4d9084a11c2400c61525721dac4008656a58b458c22e929980224a2e00b8faea4db107c64b526ba9121a42931c5e127a1498619f82fca4933e8c1565241891a16da344c6890ddd48a62d985b709b6107c45094fa832b05440ca50bb8d9e42ea90fc3df151140fe077903f00e1420e02c908304d1486e26284eea3f3016413451ef84fe0382595c57b165547962f584650c8d10b636185b30b6e10b464b51b989b612528d9c6c70d8215aa576caed1622160c4c447f38d561fcc2fc51198d06489423d84a10d55435619882b4841f083c83ac3f708251ff63fe8842a0970cfc99e502b8bc64f427f4c2610fe93f7624985b09edb0ebc109841287530ea47c547f5875244622fdc5d90fea20248dc85fa9e1b4fd43324ef380b22e82740c57723663e2270ec06529f6046c01c4e1786124dc21b5c7f10f8217fc1b5852e9bab079c04581091fb935be0f381b09abf016c8254d5d81ee0cd427787bd0ef9250601f8113037a03b40cf8d5d00dd24e625093409267131c2a090f89253041403181f920e92436046832301c12416265841b08b523de08981db033d237608d932c8e6b00fc39a48b3882e14a421a486d820a2a8242fc671273d216e0b8816b1ba921662f186769097019403191f8844722a409c82231232240c42583b90b32088a425c5732602209c78780d901aa171c42c884b123921662b980d500ce009c42c88dd299e23da42cd301104e3c3c033806520260f8c1ce88cc9097019c425901290ab17a48c0422381b203542e3806900ce019448e89190d9a21547c488271e1e21648098d5f1de63a047108ddd24360c542a191e5022207940b381410446435242cc919123a215406c80d50b8e01a4033806500c63bcc7408e211b1e37f44eb8b0723ca133c230811103ca059c3d08f4d0285215648c890700ca018c2bd8587116621540c783df042621b242bc1ab2889212e70b8e728a17044428585488e07133c10e8fe88273241c48689191152487c38181391272250442f85071e1a1f0c41381990f923db446e945311ed04e63818929243e036448680d50b8e22a448389190272166449941398d96212c7868b0713ae) (ReplayFast.packedGroup 6 0x5ac0ee958f8c9256366d0958b87fe368aac4c16302d605646c95587860e0b8ca155583865200cc09095830d922bac36f8282ab0700cc19486352a9a0a0aab5c79b2a9a3c647828da70c221182868c1f90ce243422d5c3c90b5607e419283fd071e0e5c89386c90c6e2c5201bc069006d502e1ff8da08faf36841438d98806f0f242d584df03f2480c01b8da91e8216b4a0585611f3a19cc3eb40378792137c0fc920301c60c9402e8087098a1cc43d6956b1b5a43842a88da5243a11a420c847f006e197416f556b81c6017426280870e5a1d6c0b685cb04110afe29f8317020a560c6d384d3057e561c30a956a857f018c3b187671fe61d747a6814702860de400291ff1b42368c045829f03e2480c6cc80e11b3a0c7c15f8d9eab0f4ae4ac2d5391b31560e29f8105062e186cac1924b0c4e36a46d284d1096213daac1c7a10f463d347d98143172b004c13847b58f721ed43a08b94ab03184434f557f80c6040c070557d877655ee0dd81b0a0d3077c185880a871b02141888fee82fb063c834838d02fa3682a8bc0b5017e131c26284c91b4e36a46d78db3011e4b2c7b7952d1b3d41a60c28da0831f060c0bd9069031e36aa834c151098e13146d38f411b510e360cb83891b36352c0a8816306ee02d42618197071a0e0c1c38da3031e36ac2638da7207641a438786112af9063e0a8814b029a545c082818eaa2f05440a6806502c60ddca8b8d4b032e0e241c683831b3655ec6d391271e4555f67e49408aaf702d406084c30996133c6d48db3011e03841938d9d044209bc7df903aaaf31094791557782fe40ba8fed08b23f955d6033903900de366401d8227008600e48458da4aae736841c48d92a31f42846d281892ae6369c0808f331b5643046cc918f2ad555ce2a88598aae307640ee81db1b2636540c185550236056aab7cdad030640baab6c1f702b555aea8e8db0aacb04049088d4b2ac30104ab1555b8082455a494c9291b5d102e2058da0a8cf0aa46cf518f882e131c44195612ab617dc6cf80f70d52519c30b8d9b0656559426e8da92436463c49c55658202018cab4556381e201c2a33d46708b95586aab8dad2142369420b8db30fda1a8c6cf829b2aa1061e0c38da0aaaf220c08080632ac2004400b841b1b52558caab84dd2aca185c6cd832b2ad30384ab3c1ed1b5d55960808063098e118429f85411b2636bc0f4817b17724a4c7b791031b2a0cac6cf8da303c6366c07b92c0aac35584ab1cdb30fda5572ab0c101098e555c22e845b0c2e14fc2a08d9b1b2636bc19581e902f6138c94955579106040403187a31f66555caafc4e31b5d55766cf955b854a3682aacc0f70d5213c2aabcdaf03da03841828327065636746cd82210c2e09c2aaac2e30669554e1c48da0aaa3184ca7391f128cf519c32b554fa0d2369a215c4db085555361c28da0a5f7021497d553daa8654f2aa5c61b099e3fac801845d2a93005c95b55479b5a062e0c58da0aa8b3d5c13a554381ee550618b9384aa7f36949b1c4b126c520461718810aa7707e426a8063020a480c1969103011e43fa494c4cb098e36a46d5808f1251511e2d68ceca1d702c430a8ff10ed61e3c875865d0cc236a4a238ceca1d71a94441830921d613246d58daf2a76001c1108d9d064a24a4a928d4aaa771a9430a830904e2400c3bc833885bb1a9430a83092a6e0214041800f1b3a36547ac827107920c94170876b05ba1e3c32e8690aa6f0c2402f8faf0e5e0cdc10d82210fc20b846ce869123d23da432e83c52951511e0ec80bf2a6e139ca2392111b2e076ca9d544789b201a435286150612480c6ce82211fe23d643b58fc905c61e3c3878d990d221974a2384b11b4a452ca9ecd4b2a730a7c6d055378d4a185405f81d9061236ac3f68da700d2136421295392a7a368ca9b92031b3a3fc43b587bd0f1e410c348849f0cba125aa9ec1e32a7736bc2d68d94aa73109426c86a50ade127424f865d09de43ac3f087baaa6f36ac3f68da7084a01a4198864d0c2a02fc0ec8883061209aca9b8d9503b607846cb8d931b5e158c2d492cb2a72056c0af801f06ee2bfc13a85e90ed610b43de849f208554e6080817d056954de2d68dae8e4f36ac308830910ce220c03583310e4e131c2648da71b6636bc034952d1b2e04348818da32616364ca99c5631e81219e001800f10cd54b630881ed09be01a431e86291b3636c418488832a5a45440708dab0202352ca9a95331b5154d604384c50e4d54ce26f81ed00d218a46d888832a5a03840808d4b0c7a366c18494791e82158c82d95319b4654be2008da0aa5b18a46d8863d1b360c24308832d064e368c6ce808504423fc47d790030ef2428c6d586a9098a0cd46d48da105c651e47a08d990ac60a7c6a5905b9b26485482d552ba1de368c0f192ed1b2944d6a908da08fdb451418684c70ef21dd43be8feb0fda1ef48f891352086105420d865d093e36a464b8daeaa4f367c18680f7270a366ca939529850e3682a93cd9f061a1a9c07b8d990082549603887170ef60ce2a4bc2951b411a8619694970d415486a908d97204e046c6ca81e32a4710046d1552183b636541dc8baeaa3f4adc6d3551d85563682a8dc4692a33158c6d7551783023682313c61b082e133c23142bf843e0b8c12383d7057d18863138620aa2b02640eb43eb94de)) (q (ReplayFast.packedGroup 6 0x18c0a78105057e36cc9a1953b1b62368c441837901c2051c19387451b3a11be7d9929c857f061c6cb8d9303ba0afa0a7d5bd1b56053c2628da91b5e43046d3846f28f236b2237d59f1b3656f46d58daf03f2368c0fb8d9306f207b46cb81f323fe07ac2e5816d2039053e96095bd1b5607ac0a795bb2b3e366cade8dab03d611bc0ec831520f911beade8dab03d643046d3959f1b3603740438083017236a46ca842503de07c46c98da32a7a09b629f846883d703c407a95b6829f18440f58d4b030e365c8608da72b3e366c06e80c908d611bc8e180230a7e36a403e808702c6053c6c98fdb258107ae30890c11b4e076406e81eb08d6470c20e8da91b4a021cae041ebab3e366c18a826d1b4607ac0fa95a2ab83010c6af556780de002422e50c1ab7656f46d584c72b3e366c02f81d92ace365c07a8daf03f207cc6d18d9523fe0c541bc80831fde3f54801816302d6352cacf8d9b01924304ae055c39b5218448e155c1a6a63662adfd51d1a9507d67e0903a83d707ac0fa8d9702d6364aadec0dd019213f2ad5d25905bd56a68e18da8ab3f56a4ad5959f02d656ee6c981f71b5d56e607980ef2b6f365c0c38d4aab3f368414982951b62567c6d75569861a55a2ad1c1eb03ea07c46cb95a31b2556d6aa68da2a8cf519c6d855b38e8e1e94230559f83ee07e40f68d932b3e365aac8c4270a751dd64058da10eea5642ad8c4cf099a369cad7cdaf28f236a2ad6c4fd1b5556ae3ae8d4aab53559c6cb55a7851a367aad2d4971b61567e146959eab47413c6ca559fab3e36cc6a580ed1b46076406d8d9f2b420ddc7f387690ef645347f083bb05c23c7c6ce83c11b2a07cc6d755a19a96368c18580ed2a523664020942b05c20b8c6ce822f1e323c1416d8da70c2219c48ab8da8ab3f352c0768da3051a367c35290250ef254a438990391b310a361468da0ab230a346cf95698d4a0ce2960cda303f236ba875d15d1b4942e6034888301c2480c194831f1b3a366c6cf8085044242e407790eb2581555e0788d5eaaa3138423854ed862636cc1838d9f0cae5642929c0c101660c1403388830836494c3088f0505061a646ce80331b320c1c0208d9f00e21c3c3cd845b0a7e539c6c99591220636baa73c1f502c1494e059915700821f5a842c1072109463e262841908fd41fe6d284172aa1200614782971b3e1fb46d84777851e104a0c3c1870ebb0a4c6d04187830e36b48c78dae830f2004a8e8db11106018c3bb8dab030e36741939252830f366ca8e8db10eba369c30b88010eee36ac83f8da51106018c92980db065a368c0c394e71fe2364c3b587a526d614fc0af8bb906ee1d946ca54e786f2419c3b587a50a824daa929d1511b5d1dde83f88012a3a36c4441810100c6555c6d384e124a63674ab488011b3654746d883211b3e03dc354953904420c3c6d28d9929ce013417195550eee09223aecd9b1002494c6ce82212a3a36c483f8101030e430403e8d9929ce008c01d92af0c223fc43b1875d1b42092415294ec9003200483fc18700a641fa400d51d1b62366c6d9959f2a722002acfd51d1b621a94aae48019b32539c400559d854e3682871d0e3028d49d6235841d1b49494e270810100c602341939568a173220c30b86151b4e42e46d952019b661a9c26480f70c220c1406f853f2b3a364c02e81e52a7a366c19186371b3a494c3f086910cc236a46d79275240154f60f2805d06f2356c7f78ffb2006004c13b4d5b801a003c6ad4f578d4e03dc1828329064a366c6ce953d1b323fc47ab9554ab3b1194a8d559b810a0884960527588ca55c46d9853f0c22021418280cb0ac616b46c98d9500ba0784acb8d9f2b362a8464b8dab0cba1a9c07b9274ab3718442d68d952b2e367c04283050196127cacd8f331b55565e182831d063e366c6d1822106f2565aacdc1e100ba4f72acbc2770e864a8a9eec6a727b955c66d980cb0992491e6d588119e6636ba06bcd931b5e07846ca86110a7e08846d692471b460c7c6cf832d1b661b7c06f80d701a215b42329571288e36a433088111b323d0c01c81211e9643ac6d85247860a032c0f2837904ee1d9c7a68147248e058c03e8d4aaae30ae434a947aa5b31844182805300b2352c6cc921501e240e43878fc92ae2367419192d91b3555c66cc86112b2e09fc6cd439583ba077c6c983951b45195e042863d1b4e01843158db101c6033406480cb018a195c6a58105020255fc6d58d971b3e131c354830705c60cdc19a877d1b5e1ef4ab8950b1b59195e10f823b0c7a369c3158db10c22038c066804100e2455c38787110e2e36a480386570eba1dec6cf830705c647cc12483350cba539c354841f1b5612c424b4657821636ac32b84c70992369c31e8db28caf042c6d580cd0192010430886571b4e483caccc53f15e7171c6d747ff823a2bca32bc1071b2e042c6d580cd0082021431e8db306263f44ab18d932a32184411d870f0e2e3f243ff95971b3618f43188db31b621a8c32b915d29cd565e10f830f04e13efe7df8070ab23040c6a58041020e365c0858dab01c6032c0ee816b2b22366cacb84c5098e564c6d48da705064b2c1bb853f00de3f04a885597820e365c0818d4b02d60774042805b01c640e46d7870f0e26202c1c683131b4656568778db2ab2713142638da91b4e36bc7fe92caab23) (q (ReplayFast.packedGroup 6 0x368c8818187247e0ca46d98d4b1b3e366c6778da72a8656b2677c14f2172158c6d88f4908e10d0e01a8cef0686546c6d352c58ac611a22e4c5631e450d0e2e48db3005a009c0a78cef01c2038c1a18d9b02363654059861b099e51846cb81db258951860719355830e4e146a545c999de1a7c0a7811b023a047c2e48da328ce4d546d48611225251846d353558cda19c49aa86c8a8cf33bc34e5461805a009c0a78cef01c2038c1a18d9b0236365405984cb258a076c6cb81870df2352a9aac39926894c266d3928b89be36ba677d3550b92368c6778da1070e5482677c4c30686366c02f811b1b2a020c059872f1fde3ecc7f5955f1b6633bc26c8da70c365524261845c99df046c6ca80830166130c1a18d9b00be557c6d98fef1fd636a46d784df1b4e186c20d845c8b9333bcaaf928b0ea233bc88b811b1b2a0f8c1a18d9b023e0474019814f261218448948da70f6a36742e48dae8f6b078c059810f006a08841e092fb1fe2068426587630b3a36a47f9849d0cba0b122e4c7b50cde19c436485b70aca1722984c69f19dd4bc62b19550a51700d408e811f19de046c6ca81e3010602cc1a18d9b00be445c39684c30ece0f8c019928b1b4e132c6d4869f0c223fc46ce86710f694a2e89492aea22f009c016814f01c607ac07084d71b5533be013802d029e33bc6a7c0e303d64bc40704cef9b66046c6ca81e30686366c02f8083016651846778fef1fd6353c29f95191b4e186c94584629a9f36bc6778035222e369c6d083431b36186c02f811b1b2a020c05981e31fde1c4c7f593091a9e058c0c095671a954c261a18d9b0c36046c6ca80830166078c9844cef823a046c26784cd1b5e369c6d48cef259551866d986112a761b7ca338daf28c2053c2e35467823636540f183e30686366c08e80b30066519aa9dc6111b66046c6ca81e307c60d0c6cd811f023a02cc01986c90bd2519e3da8d9d25f6047408d80350992133c6d78dab1b4e33bc79147b5879e0b7a1a1d553068518fe26788011a96549c14886ff0c2636c21a1c11f023a00cc14183431b4e18de31b863f0d910d0e08f811d00660a0c31a8db308ae0d0c3ae8d4b26aa36bc26d84d51b5236ac3da9526a6ab07ac978cdab09aa36ba1a1c11f023a00cc14186351b66009c016814f01c20d0c6a58801020a36aa1a1c02d004e053c07080e3023e047401982830c6a36cc26786110236365404180b306861bfa6aacdb1051636621a1c02d004e053c07081db1b5e365c908923b2a4d02ce019830506864d546d9953b050602cc6c9811d023e18d2059c02d060a009c0a78d5526aa36cc01983432a760a0c34980e10c5636c430894671b4e030405e810f01661d1c9788d4b2ab604fc0b584611b42365c3d282870e3255946cc555b829e56640a152f1830e0a4c147810500f6365c6cf8dab25e61aa44e14747829e56640a440b3860a053c6aa93551b6600cc1a1953b05061a4c315861128ce369c06080b3006a007c3a38f4d0f4a1c5422e84610012106c20b8daf0a7e01c46d48da50b92352c2d485ad2482113c14492f0aa8f36ac90881051b2e352c0b5903aaa770d0c1468d9f061656d23dacda705060a1430887b51b32556c6a554679aaa0d0ca338da9296a4d546d954b5806a00cc904863d0cda0d7ca5a5355a6aa0d0aa33c34328ce56d41af8d55068600d418c83111b66367431e866f296b2bacaa85079804e00b40829078a8cf11cc6aa8343060a00cc1419209228d35561a18d551b664d5618695a69aab557c1a18305004e00b4019814f01c2355416f8d9d0d36195c3eb4d55805a0c140138343006a007ca7593550d3618d631a8d54a6ab053c290851d0b9236ba1a1c3051b360c5c6d993550d3a366c1878d9d062a368c1a183c9006a00b4013801f29d64d5418b8db30066053c3378daf1ed214749f2856502493da686885210b910d0e6cd83091b3e053c016830526aa0c546d1802701c20c3c6ce803306863da29aacd9b062e4b06aaf8db2a3df132426784cd1b56369c6d4808f1049436e0b581dd021e00148ff957b00d943060f2805d03d61c3c006880b062a0c2cad38d9aa0fb010480ec2851b313f6e26483191fdd3cce49c861123d636ba49cc309043a09c43b187931b5e13842a891eb28f2438423486291b52369420a89391b6131e630b82ab1b61062e6d7818b1b56551c0f58d9b1b4e087495b876b0f7a061c6cb950b0d4e1a8ca334b3386424032436c0ed02ee01ba3dac2a929690afe1898b32831704147994077a1b6116a01bc037084a10746d28077097637e44d9818b1b56061c6cb8dad0b9631e203bc037083a109425f886c806f137c0c38d9700c6053c58a84690a7e15442b18dad1b2600dc6cd863d0c6236cc6d88883057e01dc6d5810523dd01de2648076857f053c182830d1fb501de0ee805d03d6172c35187b509e100de58a81871b2e0afc6d58077203a36c43148db3062e00da80ec077057e36ac26f81871b2e053c4418037060a0c247edd57f1b3d00de58a861109be11a429f85631b2607747ed8da303d64bec7c38d9d006e365203bc2bf1b56061c6cb84df08d2158c6c981dd0ab614fc58a861100c6053c06084c9098a36cc6d49129011e3f6c6d19103065a438c1bb83fd00ee53aa7edc37926aa502215fc1871b2e137c23485631b26077429f8b150c22) (ReplayFast.packedGroup 6 0xd0c6c981e1021e053c18d831f1b3a368cacb83c106f214fc41c8daf0ec61d3499781a08c5718ac31c46ff86f2563231cc0371b4e133c0a28d9b0c360d0c6c981e101060174059872f0e623ecc3d286370c72367c93a92b71a96005c0038463027e3f3a31cc3431b2605146cd8da1006e369c26781e10166020c02e872f1f66186c14c92b91b3118de01b8da7099e0d0c6c981e10166020c0a28d9b0c363f5a315c027005a053c6a74145804e00b40a7814503d656e46d58d9f063a41dc6d741458332051431583431b26078404180371b4e02cc31b8db31b420a541498db11a96184c37f463781060d0c6c981e1016601740cc81450c561cb47a6810f00660cac14183771b5e138c3a3462b806e369c1a18027005a00cc0a784c3099e36cc6d7832b050603841af81250a4209b628e8b20828b06641a1803704da525c0a2426d8c5636ac0cc826d065218dc1a18d9303c2043c013802d029e135c7b980e11b2e551c082870f1a961cf40b5955a8c570a346cf819904da0ca431b83431b26078404180371b4e017405984c70c7e1cbc6d9877b0c560ce66d886a9067118de01b83432b72445c6cf8291028909b613695a48c5b0d0c6c9808303c202cc02e91428c470d0c6c9808303c202cc02e872f0ed2429a136c199006e369c1a18d93004e00b40a7864d028a0cac88b826d0986131c0708dab2422551c08581051b2e1c3c6cf8d4b0e7a413c0b583772b4109b61a18037033219340a2832b222e18441a18d9303c2020c01b8da70166368414986ff1a95051672e94ef0c821b0c09240378686364c02e80b3104a00dc0a28d9b0c7a18c46d98db104da365404181e10eea20940a28d9b04fe009c016814f01c607ac07084d31b5509b609081230c6d05160a283431b260de41368da31b420774200c4011b2d09b61a18d93028a0de46d18da104da0a961ff8d9e84db0d0c6c981451b420de46d182a51a96209430880b3021e00d4adc862309c210046cb816b20b23d341364623816656e401b88250c220d0c6c9814506f2368c3198db305ba36c431c88250c5a188c6d9814506ee00d400f8027005a00cc0a786a71b563c8c9f283fc8c7356e4a9b8339001e4bdc3bc4633863e0c946cf8d9d2b724bea152c1450686364c7a88d55029e209401b83431b26061c6cb81dd127241e46d581eb0c223684152829f0556367c6cc8db125be0b740418db31b2a18e43198f7a9273184418f827f064a367c6cd8d9d2b72566a01bc939006d3d466d183791aab1d746cd40379aaa352c01b8dae927335546a581871b2e209430883431b26007c0b1816d25e601f46d682a505260a7c08295b11b3e366c6cc8dab127236ca6aac14506ee0d0c6c980331aaa48540b595b11b42365c6d992091b360de4a914d559aaa02d481d4d55806a130c08780bf0686364c387873d04db09b40a147438686364c013802d029e1d0a412c035251611aa3a1d1050216368c82f83791b3509de353959483eb07d40a14145a5160d0c6c980b3006a007c0a7846908d614fc30882771b5605146a5818720f204146cb807d03ba09fc0b190e31b35051601a8469028a15446d741458e86367cadc803508d214747a883430ad648540fa81448e8709dc6d58027005a053c3a1810b104a2cccab84277806a11ac30884690686364c05981eb1b5e15446d694611a964bc40a292151b3e1d147a68d551f661c546cd806f000e09daa30c187006e05b46cb52f1806a11a46d78551068605147a692150e2a47beadc903a9aab00b40a78743063a20948f78d551b554a8e9518070a58b4524951c00704dd05161a18d93021e14fc2a89215028944a64338fd68e870d0c6c9810f006a44a418e831f0636366c6d18d9d08d211ac29f861125361d0c94e51298686364c059810f004e00b40a780e12afe038c0838d4b1b2e05ac0ee81411faa3d34001871500dd424e1468d9a9aab13146d98da90c7a52d434d4cef820e365c0b58fc28f6b0a0c23883770a7e4a8a3a9c74f200608842e4c37904dd0d0e01a85c91b661d4c1a18da725e236ba1a1c3430b9236cc1958d9b0f6a0c9c6ce822101660c846cf82710c2e36c41968da31b42046c6ca83c12b720a843b78d988f6b0d0c2e48db30656366c02f811b1b2a0cb46d183271b3a0f0411083211b3e56e467780df010602cc08780350ec6400c7f9874d1fde0b140d084cb0cba35523a9c3430b9236cc1958d9b064e367411083211b3e56e41968da301be046c6ca811f023a02cc30891291b4e1ed43a982708b930d0c2e48d9f06360c746ce8d9b258a1d8c84986111fe1424e9628763068617246cf831d1b360c6c6ce82212a3e0d0c06f9092a58b046c6ca83430b92367c18f8da3063636741e0831d1b36088467780df0166043c01a8ff30e9a0b140d0865d0cc235562ce849d1b5117266aa8da70b92366c1a180df006a09fc2354d558b92366c9628d4b00b6046c6ca83430652368c1918d9d078256e467780830166133c397877b2b721dbcab48d54a58b046c6ca83430b92366c1948da3064636741e095b90ede0a246cc45c98b9236ba93ad5b90c364b7cac24f49808649d22e4c0351e9213242678dab0b92369a7a4d5b919de017c08d8d95010602cc7f7834301be00d4962954b1b4d33be1a180df0196046c6ca811f023a00d4013802d017e076c0f18daf1b2e)))) (q (q (ReplayFast.packedGroup 6 0x4b1409d903a88df00dc6d381231b3600b401382931b6636bc7b78d9f030e352c70b86110686364c059805d027a0524240846320ba2414a958da8852705246d780371b4e048c6cd861b090204f41a18d93016609b40ee93551b2d052609e81231b3600dc6d383431b2602cc14981490c4636cc30d953d1b460c7c1928d9f1b3a3d5c7f88dab0ed61e9492586271b523c946d2414981be04f40918d9b1b5e00dc6d383431b26043c05881eb2b7236ac6cf874306420c6c0a48db31b3a1d1430d846e8c4704f40918d9b0686364c059810f065a0c9c6d18d9d03ca0de48374293827a048c6cd8daf028a36541a18d930166043c2d68da9010e0a4c3118db3065a368c0f290568c470a4c0a28d951b5e16b46d4859d027a048c6cd80371b4e0d0c6c980b30c3654f49288da30cc20c946ce429381be04f46d783431b26043c05881eb2b7236ac6cf874306420c6c0a48db31b3a1cfc3d48622827b048c6cd8daf006e369c0a7853f027a07acadc84811b56367c06f874306420c6c2e08db31b3a186c94e92eb0c4504f601b8da70686364c29f81231b3636bc013802d027a07740f28d971b46061c31c8d4b1b660a4c8a88dab2a8610146cf429381be4e4209ec1231b3600dc6d3862b1b4604f418f8325065a367c6ce8db3010a08844c5413d8a7e0a4c1a18d930246366c09e813f0c56368c01b8da700ba02cc7f787130c5a048c6cd81451b2a0d0c6c9805d016600cc97d8faf1b3a08741e491e91b3248d41708fa91b3d18b630b903b063b56fc6d8413d8a7e36bc09e831d1b66118c27195810c5918ae01b8da70686364c29f81231b3601740598379027a0c746d984631fde1c4c801862d0c2e36c49a992a30c563662316c0b302463f5c6cd462b8546352a18ec13d0246366c01b8da70166186c7eb82939b5e05146ca8027005a053c0438da909b616b459080e0827b36bc0a28d95029e037c09e80870c5a36a209ec1231b360d0c6c9805d01663fbc801813d1b660c9c8338d9c827b00dc6d380b30c3609d2091cdaf02460c8c6ce832b1b660214059831d1b3e56e41a18d9300ba0ca46d181e50e621eb43118fef0e82037c087814f027a365c315879f10464bcc1498d4a8c5714fc2e04623828a365401b8da70b3a16b45038da8827b048c1918d9d010a02cc18e8d9f2b720d0c6c9805d0652368c0f287310f5a0cac6d980df1b5e05146ca80371b4e04f429f86371e7236a42ce8a06827b061c6a58123063a367cadc83431b260ca46d181e506463674042832b1b66032c6d781451b2a00dc6d380b3021e1e7c0b190912a4e06a47948daa824736bc0a28d95024604841a18d930166043c019814f090204f43118db30c6a118c271828306ee3fec0f28da32b06171a311c6230c66352c01b8da7051a549a09ec6231b5e12040a28d95006e369c1a18d93016614fc315813d0d4236cc3198d4b02d6365c31b8da9010e18fa350c3431b2618ac09e813f1b5e120402e80b3021e118c271872d1e9a1d1a315c6231b5e12040a28d95024604841a18d930166043c019862b1a96061c6cb81dd0c6636cc31a846305060ddc7ea4633806e20046d3462b806e369c1a18d930a7e188c6d784810166043c01986330c5607740f28d971b4618e46d984052a4d18e627193908c6f136ca5c46339b5e05146ca814f010e36a426d862d8b5a1702315c05d1faa1cc481a83770f4a002414186111039188e6d78481028a36541a18d9300ba02cc013802d029e36ac8a884d51b2e03840ee81051a9605ac311853f0b8216b46d4808710161c3caa34623806e369c059872a8903009c016814f01c607ac07084d51b55118e0a28d95006a00cc04280871b3a36a426e867105be06bc24e426da2c64a6423141459b5e12046d1802d0c72367c3198027029e18dc070862b1b6605146cd8343033200dc6d38d93006a007c13684cb098e24a46d492111a96365c410837710be18b2136c4811b4600b431c8d9f0c66009c0a795b90c6e03841a18d9303c2020c0cc805d0166043c01a801f0e521d34311837707fa0eeca7581a1024a16741364623810605146cd83431b26078431c8d9f2b72188c30880b31fad120631c8d9f028a366c1a18d9306f2120231cc62b1b6605146cd83431b26078404180371b4e02cc0878027005a053c19091170c6e0384abf81070216352c6cb8dab02d6131c6d08fd506f2562a31bc62b2581188e3158db32abe0d0c6c9814f033239743158db30c66188c1bb81451b360de46d18daf005a009c0708035003e00cc95686a107fa53ac9f28f6907a518b61fe94eb2689188e6cf8633028a366c01b8da70686364c013802d029e12046d186230986131c49480e12422352c4108d968c47367cadc862b1b660d0c6c981e1010602cc087814f1ff614fc6d784e30b8d120631995b90c5636cc0a28d9b0686364c0f08083006e369c02e80b3004e00b4019814f0c6e1ca441e86230c5a1ea429f8d9d077636bcaaf82df01c219743388da9083612042ce8b208c6f00dc6d383431b26009c016814f0986131c0708dab020a48446a5930b1b2d18ce3158db3028a366c1a18d9303c202cc087814f065a0c9c6d18d9d07821d4c0d0859d201636ba315c1451b360d0c6c981e1006e369c059861b099e18ac31c8d9f2b7218dc1bc86331b4518e631580df006e369c0a28d9b0c36) (ReplayFast.packedGroup 6 0x17c6a580671b3601940a28d930c9a009c0a78da323560794324958907f9062e0c58db31106193402f8d4b029e0af416e8d9b0c8a0c5c10e906301c236741a1831f1fe2368c7e4870f2076058c1498d93242a07941bc95b122510b76441805f1a96053c82f928b1b4e0a146cc814505b90af615e909285bb017c6a5804122ae36a426d8dae857b062c6d9805f1a96053c18b821d20c636741a18ff11f921c3c15e8da7099e1be215ec05f1a963d24038421d862e017c6a584c3043a1be4984421d80be0d0a0c5c883029e0c84aaf80e0830f54646c94181861a3fba02fd55d2a7254746d881811b66220c031805f1b5604140a7818b09a603846cc8d552a3a36c435283052b72061c6cb8615043a09c47ac900305c61de46ce9025064a368a0c0d51d1b62220c031805f1b5604140a7818b09a60384adc8331004e0cac193832d1b3636746d195391b320abc3b6876f057a0ddc1bc8d93030205620c7c3950361062e02f8dab020a54746d88883030e365c031814f1b4e063c0c58db309ae03841958327065a366c6ce8da31fe2400c3bc93692b09062e6d3805f1b5654746d886a52a72366483f8f270eba062a0c7c1052a3a36c44418063029e185c3098d9b1b660cac806405f9aaa54746d886a9004e053c02f8d9308e20b746d3863f0efa1ef4aac8daf0ac605840c7815a8c7f061c6cb8027204a368c6d0818120110b7618484c70c2e55643dc8feb200643c202fc3092b7254746d881871b2e077402f8da7098e501202fc1871b2e0774184805f2a3a36c435495b90c7e1a646d686a10e5e1dec8128da31b420b7414f8db31e663662350c4c52b5d1a66a308dae8c7f021c6d480831b2a02146ce80bb030e365c0ee83092b723d048e1853f0c22356ca9e83772022368a319c4dd064255fa240d011082511c60c38d97004e172cab78dae8653131c85e431d9b4e366caaf8db32a861fb418e41eb851a47ac6d684df00ce016c0a78d9f090211c42b18ffd1b2648548f7870f0e261cf40f587b51b2a022c31980e083d707ac19483230656368c6ce8db303ca02147ed4481883a369402184251b52137c0f58071218a1a9c6d9832b09010e561dd914c871318fc1ca81fb06ee367cadc8027029e55346d186a10d3236841c4838b0702364caba90db24b51a866d18d9d01163654a2c83c1109e0ec420946998c7e0e541bb95b9004e0eec1ad914d0f121da43898fe72aea0e6c6c9463f82d655ca319c6330ae6009c0a78d9f1b4204f40b192150712056209ec2871b321c5c3bd80270c7e368c34c8d930712203c09e81df1b2d1a66387863f1b460a1c6cc87170ef61cf406681e5027a0ddc1c58381028e14fc2a0954e827b038c065813d05063c14ac98d9d24224da46cb463f850e366407183851e0a18d6ac38d9c8c671f5c316c0410c57038c03846278ae6009c0b1921520123682311c4e7061256e402d86112a6a219c6d4880b0e4e13246d886291b6509de6d2804304ee4314ad445599b26079482d44818e321ef438787a7098a170c6d2921d0832410c23f93311b6510a62f1860c84db36c42058d9f2b7236842408d9708de04146a582951b360a846cc804104da36b40bb862720761c5c3bd8623070f368c8778dae84db04146a58d9900820c2406584811b2e56e426b8027029e18ac2148da704da1844038869b0cb61c3c32e85e3200e0e1c8f98d931b3a3f448aa854f810e36a2214c6290b864d0c32d84290c190e1e0c2815b02b2153c2ac8ad684db087418495b9004e053c1388fc90e1e40e40b1816b2b12364c1c3815b1b4614fc0ef826c8c57009c6d78037223a364a313cdb10c52369c308846f020a352c2058d9f1b42120414a8d9b0612365cadc81772076416470b87170eb602fc3bd833307c2080a311c1771fc20f848984481821211be26b84fc88c710749a1440bab3a36c21fec40b1b2d0d0e0a28d4a8527009c0a78149aa32056a0a2c0ed1b2e56e42058d9e827b016c78286991b3a3664042831100823f3a09dc14f00ce1c5c3bd888301c2417c1958d9f1b6656e4ab440b382162cca01bcd971a9605ac05980371b3e3684ac580b5017e019c091c6491b3502ce017814f02460c8483b402f804e00bc00e8031011e220c6d48db10996369c31492b0806f00dc0a7806700d2366c6d388212616132c1bb8da31b524bb41fe91ff1b2a0eec05941239b2e352c6cf81231b3604ec6d1814506ee365c6a58037017e130c0a785c70b8a04f429f86e30b3a14648ff8d952a223e6c39f87450e9a1da40d090a70776367416f866f13320e046d041459a9600dc0b595a0827b130c9768da90996369c31e869e8277365c6a581231b36130c09d92ed1b52132c6d3863d219504ee0a7803723fe365405983bb2a9a0ff2091d30b1b42100c6d140b3817e130c2e393670a7e16748188822806f0cac1968d9b2616368a013c0371b4e05146ca8027099636bc9768da8804f05146ca83431b2602cc0878027005a053c6d7813d02920a4c6d9846309c603840918dab242242240828d971b3e352c0b5932a824705246d782931b66118c240813d0246366c01b8da70686364c059810f0276365c0ee8f9104da1e7c6a58c7925e504ee0a482931b66118c6d78481027a048c6cd80371b4e0d0c6c9805d0166009c01681871ede352c6cf905d08de1e8c3d28fb30e32)) (q (ReplayFast.packedGroup 6 0x6ec9968dae805f00246c98da303ca001c07180c700be352c0138377005e366c0688085010e00346ce8da9045e035c6d28ef31b3205149088d9702d604ea0a2c0871b52001c0418d95001a000c1bb80091b26017c273828d021a04f4387873d253614fc31b8dae827b017c6a5862b000d04ee0a08fc12071035e068800d00060ddc0048d9303ca001c071805f1a96035c6cf81071b2e05ac92d806e81af03440418d95001a0ddc0048d9303ca001c02f8d4b004e053c06b92111b2e05ac0a0901f0e8a06ec3b4818e81af001c0718da101ae1c5c3bd82950671035e02f817d1a9503461bb80091b26079400380e300be352c02d880b1fde1c3c3aa874101ae03440be8da481af00246c981e5000e038c02f8d4b00b6009c0a78dab2422042c6cb8d9f209e411c6ca957d142503460048d9303ca017c6a5800701c6031c06280271b420e041c580c31b3201046af40c3844e47f2017c0091b26368c0f2800701c6017c6a5864906ee00246c98da303ca001c07180cd00be352c0b58d972422041c6cf802f018636948ae8da70442000c007911b2291030e021817d1abe1c3c0078fc904dd00be02f8d4b000e00246c9921504d6368c0f280e3004e053c29f86e3107a54f41d38d950c221b1c1ad8f9d005e1544943402f80be352c00380091b26038c6d391a7044216b42a74009800e0d1400482931b3e00bc6cd8309001214fc061870f0f363f24068813b04e2005c22f40d1801214fc061870f0f36367c0178d9b0612017c0038fc9004e36ac08684c708b6005c1378377204e3682061c05f1a96001c0718027029e030c14c81588187017c6a58009000e038c06380c5004e1b8c6d7855d0c5a01c481d8d99008605247a191fd1b4900be013814f005e554c0ac402f80120a4c0b1800701c6017c6a5802f0e1e40ea017c00902c6367c29f800701c6017c6a580270f3636844078185050e04344828dad1b3236a481c813d0c2211849b584cf1b4a36cc9b186570ce23672004c14f000e033457940078012369c94580091b4e017c6a5814501a2366c06180071b2607946d1802f029e07846ca808b00d236bc8818db3217236c44088dab0d4e480c6ce83092b72061c38b877b2aaa36841508d98800f035c4088dab005e00246d38069028a03446cd830900be352c013814f02c20ddc0c3870f1f92419c13782751b3a001c308808d2596431c0708da91b4a0c9c10e8db2830f035c4088dab0012369c02f8d4b02fa43aa06bc0091b4e01a402f8d4b028a03446cd95b9029e061c6d192031b3a09dc3088ff11f921c3c06b85571b5a189c81d40d780be352c0688d9b102236ac0a780091b4e01a40c38da32406367413b86111fe23f24387817d1b4a030c6c981e11b2a36bc045855b0aa2038496c80d684ef061c6d188111b5600246d3805f1a9605146d785c304ed0a4ea8c8da6830f030c0048da703ca061a061c02f0012369c0a280d11b360c2402f8d4b2b72030c6d280431abe219c04395c2818700246d3841d0186367404688111b5600246d38069028a053c149846b240603842348da3064e4802149c0092611030e4088dab005e00246d3814501a2366c184805f1a9656e402d808525f63fbc308871302fa369420e92af018636ca0bec0432ac50526013814f02c605641c18da0805f05240178daa829336bc0a280d11b360c24adc805f1a9605240be85591b4600246d38069099213146d98da9011e440a017c14f0012369c034802f1b6613346d495711fbd00be6d7814501a2366c18495b900be352c0a4817d0ab2368c0048da700d200bc881417d9b5e56c46d981491b2602fc0048da7028a56e402f90e10aa236940be8dab006e54b491b417d80be352c02180bf0012369c0a280d11b361314ab18da90e1e188c96541498012369c013814f029200246d38027029e05f4a8c816084e705fc0ad413b8c36185c1368db28013491c22b814501a2366c184805f1a9656e40a79543063a131c6d986f90c2200246ce808d064e03840328d930276211c110c05b10163fbc6af905d0e1e400c003903b027e09ba09dc1e5070d00260688d9b00be352c0a28309098e56e437c86112a8636cc1c380d11b36088404284c700be352c0a283092b72016c013814f0012202c7f7905d0e1e400c29f903b04de058c1bc815b1b250026263805f1a9605140688d9b061256e4013814f03ca364c09d826f0ed63f243879149207600240b1815b0a7e449209dc1e51b260ddc89a40d1828a0cc402f8d4b05260cac6d9813b1b560344a938da681a3525c14981450646367418295b900be352c6d8827304fe36648e180d084e70104171931900e104ee14983231b3a0cac6d981452b72017c6a594971b621a94a948d991ff209cc32e86610ef236a4389936322963692068c227028a017c6a58293064636741958db301be034403380271b52198409d914b1b4a016401c841d0846369c33e861304fe3322149c293248d0a660b1903a8527019c0a2814f292e36c444180e12516369c3f692c084e70c1caaa41459b3e0514205421d89ce37e486284192ac61a0438787a708fd062eac48d96828b424c0a28883029e185430b8db31b4e0c8485b4145831601940338d931b3608740a286ff11ad05160c5805f1a96019c6cd814506ee09cc6cc82991b4109ce13980411f7d08766d0818b07fe) (q (ReplayFast.packedGroup 6 0x4aac29d859a854b0d7c5758598850f09dc152853905ba09b41bb830f06460c740ec81e706720a1c4fb89df0aea279a19ccd8f1c423bc46fe8e45022203b492e43238986137426884d9161a214c6c78e211dce3bfc6fe8ef50222079418c80f11fa90c761ce8067063a4774191890d068a104c8af82151baa06cc260803509290c7616e830f1ad23e741af83a10c0e1b849658b0d006e3bf2187c1f323290a9615282dd84ee1b8c8d2856b06b60d7c15ec1f31f390a96792819908e60ddc152856f25524e8c26189c7137227144dd8853136e2bdc9418ddd24ae057477a8d8f1c42077c18c80f12a050a9620f84310332023c239839d00ce09dc25a8537054a016455383a10dc24b2c97689b9136a2c349f042a584ee14dc13684731ad2182415b82a507421b844df89c7137a26e44e289b50ca23de2152c35b06be10440eb81b685330d6c68c42939ec60a4c6eb81751ab10a4e0b781691aa10a36406828d050f0a1c4f189d4851b0f744d142878b02274a138c9c9139616044e7426d873a09b41ad835f04e23e7213bc6bf0d8e0e82138c1e70522104a136c271239e46941d086bf0b3214dc13891cf07d646942df8597073a019c1368291051609f420987f503ce3d4c8af865b1bfa2f9c9d5898084e306ec13891a507420e7435f829105160a5c20981cd0b3216fc29b83eb1ec6363c6e98be7106909c6136865b03de2ee408d81b90dc60e941458291082607349ea92950bc64a3436483eb0b36157476d426d8dc25042117c1e70431089e32785d70fe5030e03380c284430c3c97d421d8a0e2e620f5c4930ce9063e1eb8b90831710c4239913e830f0f9c1a8813f0afe1c2a0c2d47b05fa19fc891418187b22d220a7d1930e0a3004291414987ae31a20a3c1f90b8d0516168867a827b123433d413b911e00e2091c6c50d7a0e7a086c25d24c5041e09c8b1e81af0cb491e40a181e6060202fc1c7288100de916922f26ae335a017c0571741009e5008a05251e27ea007c6970d3e137433d4009811202846894007896a3c52001c003006e366c0038da30616569a003c0371b360a340138377006e366c0048d9300be352c0178d9702d6000c060800701c6367c086830d060e003c6d98d9d1b4e09b478292530c9a184431d8da922824b0ca9f4027806e366c0048d9300be352c0178d9702d6000c00380e3004e035c6cf8307061636746d1822f207603443878fcb1b29035e01b8d9b000600246c9800701ae3674a76901c81af035c6d180371b3600246c9805f1a9600bc6cb816b000e038c013822f01a2365483e908681af001c0858dab006e366c0048d9300be352c0178d9702d6000c06080bd01c641f4037870f21824ba2068d2432a2a47a201bcda100060c546d18309054900be0018007020e367c1858da3060e36741868db30612366c060802f0e1e55ac29f86391b5d00be00381071b3e000c1848d9b2aca1f5a007c0030616368c1838d9d061a36cc1848d9b2a9a3c62001c009000e038c063805f1a96000c01b8da7001e4844a8b80d11b5e366c2a885592a61003e001805f0246001c086802f1b52365c01b8da70012364c6a5813b1b36003c387873d1f923d048e1853f0c222e54411402f8012364c02f84cd005d003e6cb813b1b3600246c9805f1a9605ac0918007021a035c00180371b4e038c037800f000a369479693490c2214fc82c8f4d104504ee3eb80091b26017c6a5816b0246367c00380e3207218d438b877b0246367c06b8003006e369c00380e31e0a3c643188db32ad236c2091c003017e00246c9800701c6017c6a5810b020e36ac6cb80d102d6563c6cd40d7800602fc0048d93000e038c02f8d4b06ee035c6cd8cef00060ddc06b8d9b024636bc27380371b4e02fc0048d93000e038c063805f1a960434a8b8fc30aa24852091c0091b26001c02f8d4b1b5648440858d971042367a06bc377006e369c05f80091b26001c071805f1a9654a46cc80d11b5648440858d9702d640e409d8fe707121c3c8ff877b0e7a051c29f906b1b62035ca898db281af001c0688dab0216367c9088d97006e369c35290251b5e16ac6d140d1806e369c02f8d4b099236bc6d9863d03d500de0048d93000e017c26384cf1b564844017cdb3006e36ba001c00300be352c0048d93005e36840b58400805f000c0048d93000e038c02f8d4b005e367c06887150e2e54bc3ad877b1b2e0ccc0ee83e11425034600380e300be40ec6a5402fa816000e0048d93000e038c02f8d4b1b4607940018d9f020e365c0b581232b4e000e00380e300be352c02d80091b26368c0f280031fde400c405870f005e366c1bc92c4805f00bc0048d931b46079402f8d4b00b6001c071800310161c3c0078da501a200ec0208d99044e001c06580c7018a017c6a580270506184401c8ba1083a36a481b8da681a300246c98da303ca017c6a5805b000e038c001880b0e1e04f2007c05f1a96010c06b4003805e368c0048d93000e031c0138085010e000c0078d9d1b5203446cc82291de6369406b870f1f921724a948d9a81af001c071805f1a96009c0a7817d00de48440c540d18012364c6d1800701a2365c06b8d9b06f24d4c7e4870f2ac9035e0038da301a2365c908805f1a96000c0718da1052a36c4354952481a3017c6a580831b2a021c6d480030012364c013816b2262) (ReplayFast.packedGroup 6 0x4bba36ec695228d19f6126825b0071198e3318a73025604a45c5466393be25dc09789a28cbf0f5c61d446da8622da21b0c58519b90c4618a83111cc10a0e7828283065621621a3c6c10d8e56aa143d3a507ae0f7c52142318caa30cc1ed8a50831f0474a7341498b1e3d04331835706ba0d84362937d046a19f41188347050e05242b9858f1e8211a426f91850cc60d5c1ae83610d8a4df411a867d0d8211b411893890c9a0d1c143818f29c6115c93f88270f92151c5ce83d718b5151e2838546850f1b14360846d271219347a0846909be4614791857308ae1b747b282870f961b9c4138f0f17c6197c37983e71859197e5cd83d718b10a1e368865f0dce22f44138f0f0f922f9414390130a960de473f46dd8c9a3d0423484df230a115c36e86d10cbe1b9c4138f0f0fce24446068c1527ae304a488c91118ca31749eb8c6092233c3c48883d7175124461f390128fcf34ac6088c5f0f9f0f9c7c146dd8f961b7436387cf17260f5c62a47cfa92a526a36ecb6507ae315a32fc6d10a0e1b9c9a68546868f163c7a0846909be1b149be8663046a19f41b0835d06ae15cc1a384570f9e334c6508bf10dba197a3e7d18518c60f5c5d346638b1e3d049be86c50cea198a3e5c6d30d9a302a3c7cac507ba2d7a331c9410b1e11a406984df01be4df42b986630f1e1f3c36885070d8a0d1c363845700d2197c2a3898105be0b6c3e594eb103e50949e385d918f51f3e2b9878f1e463d042b98ca3193e52049eb8c751eca32623c7cc9d1e8211a426f918508da18442618457196e141c36885470f961f3c3e687d9106221143f39021126a1b9c2e785cd03b603d466a8f8d12520c6435186910f1e2444398466399a63d04791846901a6137c65080df26fa15cc22b89831302198c7b28c8293071b5c66d46638a0e0d1c363845700d2260432f854705be1f2ca75881f284a1764675465f8a0e151c3e587d9103e3c0c32f86631d25260628394c324dd25062c784691e82137c8c2937d1e4615cc6588ca5195e46144a08cad19561a0c9eb8efb194e3d9445e496180ae14ea4a0c6c50ce91f460ed87d08c3b193c30e438b86be0e2a2e1c1db0b8524e607a950a92531b5c377490d81d24e5a408c033102123de26592dc91af12848c7446f821611ba460c4c721f10e1e36f83868c67023c319427383d209ca1dbc3b711e108b6116934a911f00f49fa48678b1e50a242fc6df23c9214e26e885e909f06f447b420f875e083a423c0811b6d06e60f781b8907b03fca45483980c62f62412c5191a7920861af8af49023007c58242438dae090a03ac17700e9203e00f90b290031b3446047fd86ba52ca3fcc41d2b211fce57682b48fdb03ec8ad47d781f64ce2187c5ad061d1f4607394e08f6b07849df47ad85ce4f123d1c057083e12d4227479f8b5a3cfa3c2c0e91fc6024a22ac4550bfd1df6219858128ed1dde2e68bd10b3d1dd69ef86ec8edb19fca69476987ce4ffa3aed0172601152628186d10b021bac8f08829104e20c43e087c90fd614b47ae85490a16173402581dd02ca04c407a8737213d1d4e90c86e88e93138c34e47478a0a2e7c2d047438502508216ec2dd07391cae19f94428e4f1c9c6a0868b1a891c9e34186851a7d1c2e6a18d490d02351a37fc2ef01d23f3237cc1df10751b2e69e849101c206962de81a48bdb17a42f682de8c3b175c9f787fd0c390806341820125111a8633d8675064e1a7a34cc3d7150d08e616b82388caf06aca54416b9c72381c0b58d6c878339841e08e668c930f6c50746459bbe0632320c3ef06b6466a31fc3d7157118f61a8881e8c7713ac55e4639809210d496a80948c6b161c7c446318af64c02316c555177118ae32a8cda8c4f4c146484623898e3e42102c1dd040917ae0b990d68b9305cc86445c382e225022d5d12708d116265b08b5708662d622b5ca6d0ad604ac097899c8ad727640948b848ab303ec056454f8d06499a05ac5890fa21f4c3cd875908b602fc05a82048a471e74388845b016a01ba260c17321ae3ef4864447182261cd2235d563098e4b4a232c05503a911868a9890488bf09ec4b0440b876209f41fa894c880319ec18084dd25550ffe32a878487fb012407381bf240e067a1d0c2d106010e5627586aa87170fbca29811b075a0e821c4c4330bf105e637681790e9220c21c3c5eb08ca19021a1c2590fe90ce67b3947c86470c8c095812d145d0c8e538812917110c765938b1109d62b6a16ec08f00ce0caca2a429989a212cc24c41b7811e136c91c4027873a009c1918293051e0c8c0db8277082614dc0f3829907421b8418792cb161a3b6a152c31920a90a367098def02ce35f20a4c1491769063e0c78c52850f50745d441b7a34a0b740db8298804f0a1c1ce828d0eee009c0f3829923490a361ce877704db079ca384027861e09b41438199011e11cc1ce806704d609dc6b48f8b0eee079c10a81cd05320e8436586e1051e09f41448dd501c20c0c304831d0672069c01282a5090e14dc14685a31dfa374c77a8027094e339a19cd2cf1f390a1e1438323836e0a6419140278fba009c3d989f7140a12a44e7431d93d227b44f8899713d6260c12087f8804f1f6c3ee882b0f661b9c0138ce70ca612a44f942a586723e720dbcd6901ba079c152831d036e0ce61ad8323a34a166218ec27703ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c55c43c780360f1a576c01b15d929b600d8a6c9463006c5184a75803629d233ec01b0cf91b2e00d86ca836f006c0db489f8036227a551c01b1545002600d8008981f006c7ef402f803600ba606c01b23f9302e00d8ef28167006c05940d78036035a09dc01b02752f9e00d94da95ff006c57f4bd9803653622cac01b0b292f4600d9186819f006c0674ba9803641ca5d3c01b25e90cee00d833a9743006c9144b9d803637525cdc01b1edd1e3600d878c9733006c6894825803620925cac01b1741228600d88a09727006ca1a4aa780362a9a593c01b29d5285600d919093e7006c94249e98036418a4cbc01b2475247600d92029233006c91f49138036457a484c01b22a1241e00d91029207006c8824901803641da070c01b01c100e600d803891fb006c78348cd94b20f7c5b44379a51249c4218823b06f122a6083918090d313d42258cd71906093c4348cba90ff10cc52447f7a25616d23bec01b014a476c970913f1baa07521bac65506e91ace35a83888bf310cc3be86b10d661fdc2fc486989d63bba42dd4512759215e2c283748e1b1c3451b485187b62962425c3d716d11696052913f03aa11cc2d2480787b6295a34cc3d90d311ffe1ee8b408e4f0f5ca1b470d87be2d02384c3d716cd17ee19f8b328afb30cc32a8c3889ff029418044e98e0e17ec35643b597de19545f84379a5c244fc599810b28790dd6a2893f886e30f5c5b0431785a252840a2431590ae1c12174c4e31f55093e64982371989088e00d8a311fba00e209cc6c9020f006c84c40d987be293206ac58f237501a600d82e880cf02644f840658afa265a031cd1b03ad00a63ff815a8037006c19f80290766201c43f40298052214400d8063080a3802031c06500c6019c4f98e0c80cf24640328067073a2334369801b122603643938907066201a403180d51c1e381c6ac8e13062a03c4274938526e21d4a06ac06500ce0e74466801b00c60de4208816a818f0c5c4f4402b882e10d2014c029076a212c00d8869067e13fa014c01b11520cfc386401ba58e241c00d8919075a23341dc88510b0e0ecc45483df10d23c2441887eb005200ac599870c805723f49bc891280530ee44288587075a233478488310fd620a43bf83b311520194031823b054250542e785cd10b62e4c35489128037041c034806700ca018c48c8223172a144412781390ae20ad41568a1501aa031c015801b0052086429d937f0c0a113c052895b25da0752127c53b08620dd411d83a904c2233448486d3244e244a111c107049e16641118b2706e1093e11191af04c2093a27fc3e110fd041e48c84ff12020ee41d9885111521c24481859b020d13fe48c806700ca018c4838b99032606342b981fb056a193448e88cd0da613fa48ec06700ca50841f1883b12392e6603280630b360a4c4284b958b1e4c8a1b9d4ab06e52b5e59383728f8f046456b412b8b0a04ac3e34b9380ca018c0b281711ac12e467e4870f22912e2e08c8b48970b131c22d4b498b3a067a3aec57b0eb92cce0528302952302c40374a1580ca018c0c68d0f10a1273e97186c3100523462eb864f0bf123262bf8f889117085446448618d8e28c416b83d28b4302942ce859f0b4211cc0cc906112b520ce50a946515211b462898f0a8c8f28641ef8a948c8b1b241e593bc849f05241dc884b273a22a20a4c3b9239246bc4308b3310663e2c47886c70d821b141ac823b0ae6163c322824f0292212c4e780670c8e1b443738b4911151b4636886d311a12d2641487f1292a17fa445c3d91115191e3268647006d19168d7825f077223c48e486c705da1914324886096674724593c6c70a6d2c9614594ba8c930f643244b1f8cea19ec19393bc960b0c941a349cf87b6273a430d1c90d8e218429d48e1985213ac61c4861876a23c48d78059076a3df443091c906b22c1458f88e100712c7e1da8f7d235e4724363805905da2aac32283e1146d19161da8f8b1f02234c10981d723da1912582c3572391199633286aa8a5b04ac2964af5897244f2579d4bf1a72509c6a24aed81164f02074c0e91b9203dc6e140e981d203ac74c4aeb8b22321c76e4aaf87ae2aba03bd4f7002201da56dc5a909b62c9256bd5b302852ae6783853a94eb2f247264a7380c2133c7f644398a52012c21c4a7183764cb2536c6c91463148428f80388dbb01140e0920a89e3132435384f08ccf178c36e86a085c71ba441488050ea60b8c3334a138d9e1a04a25809b21761d4c417876f0e0e03dc355409b8d9e026a503c14509ba4602502c331264d28062f193ba93f70f6c1eb8a3093ef0f7c5dd41f582de07d24f9cdeb1af127c616882fe93db137490949eb8a4204921e3c08d26f507c60f883c7236d27a607293848ccb128433249e7981e3d824f1d40322e2541a3e5c7cb1e7527865748ace93bf00dc32d8edc93ab0f7c507464b9e82192a4e9c32312ea04bc4d049cf87b2286a4e5c4c927b926e601f80ed02e201ba4dbc085060e3fba393c10b09f915f629f8af7197615f44e2470b8e4e1c2a4d1c8f720ca24123e3c4330f8e0e224cbcaf71941190e36086c50c85262e25e933b0971260e16785f11ac9260624691468b5716ac325497983e606d2357c4eb0d5d25de2f0860c92831614525491181120bea094c97913c229d40948b8c8fcf055409247cb962a) (ReplayFast.packedGroup 6 0x84c22ac41307c64be21bcc77f0fe211541bc8b33191e2d944e0823b282d115622a8c8f19121adc6394455a36a2a34a42437ba4ee0dea1dbc65b067e0edc9ad86971e023b941dc859a876f0b4499e92790476403c646837518f90b965f782e5113509665f4835902d2096456383dd279e2d8212cc25914a20f7c5b0835586aa0ecc8e5425999860edc7c493b3196618d4318825886f70b4442a889306f50ede41383b71e1e3dd466043b792160b4444991d5197e0e2642a837b8d261a54450889901c10d660b48cc70c560d5c5b58cd917e6346441487f10712333c41387d907ba2b441a486d307be296c1bd8c9506b208ec19f933d19aa1764912870108620ed6280853a86b333641ee8ad1244e49c42188cd50a761b1c289835919610e261ee8ad107764e3c11d8a13067e4cf466a437b87ba2b441bd8ccf071208ec19f933d16663354642843324490e261ee8ad11e3a489c93885d5086210cc66a9181190a1a543be437b8bae4e3c1c4823b0bf632121acc85505a217a48cc86930d2a43fc45d819908e6169c6514357a79e05a21a8c16528350b9633f86850d062fac42a8bec84d7518c5254259a94e26f20b4c16904a730ec0c3c3d907ae2b3c1db8b6882d3061c0b482378e4e1c320b4c1870a5e0ed43698169029208dc32483db06a20f9c528942f202a209c3c0837b04d60ecc12c8243867e49249ea423782d205244d48253030e14bc2be8169029226a480a88310fd628dc7c98c30830f0ed40b481870d3208dc1eb8b6b16c211b41218642846f061c34c8169187a15f411b82438ae6090a129c5871861090e62a80a518d108de80a88310fd630c42e785cd03f6476c470418782d20ed43698237030e090c1ec82530ae62b5c29e8c5518d208ec21880a5244e2b32129c253076e2b32129c3e70caa20ea121c169076a08dc0c386d3187215f4129857324fe090c4148c2f0fe2144c29d843105c9094e56b853d0476329a121c8f324fe20a441388310fe21f243f581491352090c61685110a7630c421884550b9a0d641ab88e1088a04ea0c3cc33029226f40c38c99233e15cc7ca423782d223cc1da86d3187a331c66c83d915a2094c2188237244d0ed60b48bd307b20f5c54e8b2f0292269c1da8573233e2f8a1dac8cf04a610c45f98be9076a49fc41487f105cb17fc11bc23b22e505a60b4884b02d208dc1eb8b6b16c22cbc23683e70c5e20ea11bc1690d3230cc6158c3917a62d0461e857d0db20f7c80a8a37105208dc6178b97100a216c8da8c290862029489f927d08e630dc341847a846f1f64282836b086210cc2d28c2882d30b9442882e50f060b94297823702d216841ed8a4b28c6190a2d0c52f186630ac61c8a37172e0dd41f0927f18522aac414882f106246d43f584311862279c61b84e98d0613a2172c2e518760f641db8ace85cb0b942be83d9076e1dcc56343b7876623c2172c16905ca0f642d083eb076e27822d0c3d90b421ffc403864317c1201e93f88290fe20f648da84310c86344c54e80a524fa0de45f647ff8c862fa22d0ccc717e6336464a8ad106ea1b4c64286e7105220c43f891b50fd632f41bc843113ce3352172cc3318562e5c5e986d3187a30e493f885b105220c461487f1236a1fac2188c3113ce30dc1728379155505a60b4885102d216843c1c57d0462201a2d0c1690b422e5c1ed8a4b276a293a2d0c1690a5e08dc2d0864387ce20ea2d0c169046e1b4c37388290f8230ac51b8c2f07c253cc55583b7135114be61e83db14b508de3ff8bd282d305a401b857d0c5634ac1d982370a5e0f644788ace8a5f0f9c1a883d90db20ecc32686eb13fe209c33f8f0f0f0234e41bd865504d62b3432191ca846f15cc1f582131a3505a65f28cdb192633145f88c3b195e1b641f383d906a214145678f83107e21043f887c10fb234f43c1837d026e34fc2d082370bfe14bc11d8169235e271269ecc930a0a33143ec91b5086216941274be59a3220a441388311e1e1fac69c8d3d17ca2c044a283e7172d2f963ec8be51a820f9c1ec83bf192a32c45689165236a51442398431227e32126a0c7d9185630bc8da94510a0a10c46148777186134f669e92f9128934fe2b983eb190e46cc8e44d3d9a32209c7878d3910522f9469e83d9076623c47c18ad09a7b3e0c61e4be58fb22f845e98be51a2646d41ec85050862169454e4d39998e30cc3e78be89a570ed45f4462b998e18ac66c4d1b83a206e40c84d198dd240543698bf29a272f845f7837517bd33be349869501c1192e325914690a3214461d4a0f943e283a675cb6319cf0f7456447ff87b628d234cc6990ffd33761ee8ac097c72fc42bf8be2994f10c49134ca58a222a8a63dca5912d6161c5274c7989ce3dfa132c125284a00e2129c53b06e6145c28a826504a600e263ac1a3067531a68dd85370a2e018a632cc6518d2128c2508dc498d33adc2538dc698cb372476484a51d71318e1838e6080c7018c0ea4c55a37614dc29e85170a2a113c62a805700c53176246916898b34c7c2274c578caa270c2c38cb898ab174422747ff8ffe2aaa286cc5307ba14345624c53aa122d7a60ad29105590ace15982af00a644022bec57d187516ae36186c70b55212e4258c3a98230f7c5284ba9868a2ea250fc3df07c22a1a507ca1f07ba283a430c0fd0159006e00d88609573)) (q (ReplayFast.packedGroup 6 0x164466893eb07623b7a1bfca310b610abe1aa80691106193437085e10502534c96491f71eaa13840708321055e1a4c1ad837e855f193437082812592178444183b104b20abc31ac6350d691f2632980691fd22d8a3c7cfe916cd1e0e1ad91c68eff1b3c37588290f8204b4968836d086208ec307477d95260f641f08b4d004a28aa3bbc3dd07ae0f7c5598025142d1dce012874787b22d42393c3e1145d1c364fa8d010b0e2772300c3dd07ae191c0128ab686ab01a438086010d721a5c441864d0b360fac1aa86c30bca18ec35a8a1509ea1c9c3fa870c8e4f194c9ae8cb518fa13ac77b470d87d6166c34b89c319222d9c66c8cd1025a4fac6ff435580d21ae432693af0e1a09841aa470d80d219349d786b90fea0d52380c6e3110619342f1917f221e0fec9d794990d6a302c606842106b62c7a300c0690c02097413086b906ab0d543298cea8c030ec40a880690c9a18246b483e30d7218042b98701160e3362380c65326ba27fc66746b98c9a1784140885f130a1a5235ac26304a200e234ac8830c9a498ca4c826300710db637588290f821dfc35c836c8d271b847aa93cd005251f217dc43f05f519262f0864d0c110e061c083930325152e2f084490a950fee2f18984829b05341fd839c8c870ebc1fb814d073918ee3718f168c6b10743034631a89e0bfa315c8830c9a183c304844917a1189e21f86068c0317943e545ff8bfe33e42bf89d88bff16142bb89e48bfb0f7c51e45fb8a2215c20d2c519034917b606480cd0b890ce61ad83ef004a0ce22d0c0c90c010ce6a2991dd239e0ce20a9c153252515f628986c88a9723f457f4325864a17b2286c3f907f60382284c6c7072615c2222c53711fa111429e45038d9a24aa23dc47b132615fc5bf447b8aee16144ca446d83f20382034c03708f601a41d4846c88f708c41eb857c8757138c19080e0870f0d6c1f793fd28a50dfe1eb89b086e30eb41a2841286870f7c5df425f86fe28a41eb8a3c84b30d7c753406980d234c43298d2f07522eac11883d718cd01a61d4806884af06a44f54069806e01a45dd823104b101a61d4806906e215f2034c06907de194c1d682311a6e1b3412b89f90b0e275c351892a84af0d6c11283cf233634840cc87c31a2d08c61f783ad27cd01a60348a7b04620d0c1f08b168463095c034ca510462194c12f83ab068601a41f08b1284bf08c432983ef075a4f9c1ef8bb680d33d1c12f834306b6220c32686e105020e8c4078069113e449c692423194a208c41ed8c6a86ff0f6c1ef8b4a86f734948938de286b3208459142fb954e29d213fc57b13ad09661eb8c6a84af27dc53d413f84ae09640b493cf08da1954a6a82571a5609640b48359279e11b432a83570caa09fc648833f006e0dec09f83b904263e0420992cd03a2327c1f18cad03324a0a09fcaf30bb2195465c8349006e193436689c318ae3c848c68829104e1fc44028f0f0f021f2409f85010bfa14ec11d8b3319020dfc04f82fb235a0ae492a8cac86ff113c1c3867f25c904fe2808c9f0a7604fc49485090862152c1bf8703244109fe19f8655006e220ca0083df1f12295c414837b100a2bcc2ec918d0a02140c2828c9f195a06ac3829223111611cc2de85bb08f6459c06788a10cfe0ae413f832e86af0f7c52b42e58a362a8a12bc25702d20d5c1aa82e508ab0094507435590f62b32172c35706b2346441887eb104e3c3c417870710521ec4415825704b205a41aa8a0f05ca317424d845507ba2cbc5ae92e51f0619fc34283e3267e33ac2f491470cee11cc16b948f17321b1ca12445598ba2b0c97293ef0cfe33ac99f914708e6523c3639425164d0b9636682e507ba2d5c3c7839509d619fc34290f319d60bc48b78473228d0b963c782e50b9a161c2868f8112fd0d5650788310fd620a43ec878f06aa084c2ca84550b420f745ac91b50e8e10c44f38b5c8b4320c43f588290fb22afc8da87470862279c561459595d20f7431743558fb229bc22a835507ba2d648da843113ce2d74282877686ab29bc55f859506aa46d22cac6cd150e25fc55f8f991585115622a83dd16ae0dd45ac4455957e0dd455e43558862279a172c63b1589095e0b4825705ca295c1ef835516cd0b960b4835904b23464417825705ca13a452a83df06aa2d921dac1ff29e90b960b4835905ca21541bcc67f11350b960b4835904b2346412b82e506aa0dce52983df16c50b96417870710521fc4342938f140a4fea12bc3591a3220a43f8882704b21b340b482e506f2095c22a8cd10bb24894938843104760dcc5b38349076a1c0222ac37b1996403c11d904a84af0de412b857308aa5374109853703ae14f428a852f813e113a22ac573076f467c57b425786f205a41ac82591a320edc1bd88310fd620a43ec86cd07760cfc12b8455014a2ccc2ca823b1956489c78e84310d6a169212bc82f0e0e20a440287f10d0649c42a7825729e21aaa22accb726f231fa1dbc37902d20d6412c86cd076e4d6c44d43b7867e497c99e823b04b6093491388fd29290de61ac8d19105209640b483791922500464888050fe246d42188627227e029423983b719960dec668927122ce08eca3a43b7a01e4edc11d83a119a10de61ac837907d6084c1f5833f077211521bcc16906b2096468c82e5076e0dec414882f0e0e0cfc1aa83790772) (q (ReplayFast.packedGroup 6 0x7ac01c461f8bae187a54ac4e30d412a4e99b8ad4951b334c6418479195d29468e190c30ce921fe525887f14a12a2e4698063015603247ce4a878356147c24985b694a7032c066869e934f44f44d3448f85da294c6ab848f27151fce32d87f2950b040c1814a53806a294a541c70b1dc529fe16c800e94a7124c6ab4a4382ee390a51fd4e514e928f6245867a8b672c6c2d94a37892244ea4eec1a513ba2092515c41103a50b9693b82e494331a5c50c457f875215fa50eca0b1dad286630b8ee4942f393c7528ea300821182172c5e919ea0b9401c4a15a5521a82509c5e9117528360c88fa29417335c64184eb197526ee4e189b309d626ea502d45307de27965dc839c93bb123c070461793ca27720b7ce7102de381a30aca050c2a185c7634a059cd6184c73b49ff88522e54874400f801e19da33cc6770cf2023c08349f998ca320a4fbce491b7e0bac73049f58196036c10c49eb85e62d3a4f3c03f007a000a4f2d35d13c90826076820893cb4fac66c49af8e1626ba4eed3d319a9276670d8e130d4e382a4ebd401192127565e88aa7251926f628989bd083e16da4e9c5992375272e1eb8b648d671644738436b8d660daa2d2c5a5266d26562ec9225132a49c24dfc1c929e926f62898b09269d18f62ed863c9363043412e887a88d7105c235432393a60c8c4ee49af8d2e3b7a4d6c68107291dbe1eb876e934f3c141564995847610c427f499381ea0d4243dc2fd06063c14924462ba9f218aa284c6c10a1117e62c085f88dbb03ac36e44f181ee13c22a3c6d70a8d1eb607287ac902303d443d462381da188a313c035102114562f28626878b0f14582418f8722063a176c51505d91bfe18486fe8803100433b4987898a53fa4b2cf311741242e27190d091e70c344e548e383c6238a478c03f215d1b2e28c86ca88e305d423848cf81e641a2464cd230a6d227ea7c8bd8913303bca15487b898e43ea39ac1750e69217ea7c8e1c90a353e45f3468da9f22e9a27fc4ff0d1a44fa1d9c2ad227a4f520a4c3b3234605222bfd3cf270e05a22bbc57f0aee16144d7457f935a15fc62445ab8d7e16aa425cb2529dd20ae4158a8b07b22d12415c3dd155d169621885a4901f203c52183d91431203e1ed83e1156d201e17c91de8fff07fc8c594f48feb30642c08c028f9711cc33447c989ae1a723e2cbab0b022e0a2dac1ad0f8a16d43638c008f8b06b42db478f8f1e285c1ed8ab28f1f0f841ec8a3e8eff34142c08d328ee72a6455d46958d2a0f641eb8a828c930f745b2462b964e261a2ffcc1b0b0230121b9c3df28ad0dbe1ee896484c319241b980370c9a09841d9836e86e7192403488830c9a17fc09f837308aa347412e8ddb0c1e18ac224877f09060f5c3b94483834e120c5cc477f8c921dfc1ef83728bff1924034864d08aa04fc1b9825d07be1dfc19f85fe8c6318c417e45ff966617fc181477f94a6194c52b47739872194c61a474781f60bfa393c0250d311bae52d83e115a10fa61f48aa48d732cec1eb8bda8d271d1c54a46498d26043422a869304c2192222ac4550d31180630087731529191e99b8ba486db191c1b687268d6b1ad41ec83db07ae282a35ac6b5150a0f7c50646b587c20f7450e4695965a0f7454d469380d204fa31dc3dd13a90a7e144829f074517fe04f8dc08a9701540eb43858bc24b2420e938886ab00e45e88bc885630adc1c282b0855f147431d42258882152a034c355044a01a43268fe9055e0dcea828b6686ab0dcc34983550ca60894034864d0bfe11047028c9b199e23244138f0f0d2a178c9d78ce68d2b333c9ae92e486e71a4c1aa8653044a01a432685ff088238144df836707ba0f5c1b9469386aa194c112806911061ae43808cc9199e4c342248443088231f455386950d265204654469587be294a1aac0690c9a1f141aa436d86ce0f74323435586da0d5434b822500d2220c34a8cd119b21a2c35a8449088611046408aa707be295c3498cad298a11e41d68ed08d6b4c34112469586aa332a349c9990bce1e321b6c36d19b233443458c9f04fe32e21b6c355044a01a4441864d0bfe112422083dd07ae0f7c58e8c6d14fe34741b645ff844a5344034452d84c6094455c4355844a01a432682af8bc21ae46ed8de2844b089415787c900d214b40348fe9055e08943e4806906aa1f2a296c3ad0c9a443c2f186e105024b24410841d0d290db61f78b98855f01a43c7822586aa01a432682af0ca61ad411285e322fe4ebc11d852d10020db41ee8ae68a5b01a4326877f044b1ad4157865306aa1a4c1128d071a1633e4341827f19fd08960b185ff10021bac4138f0f10521f047cc83d710024d7464d8ccf195230d4378852d07c6089452946938d261ad6157865306aa01a432683dd0fea178c9d78ac90c9a178c35a910e8feb0f5c1ee865306ce01a43e5935906e70ec41b98ac9186a084c19f83ef08251f2e32686e10bc20a04a69810d27123d5434c8035299d0db6096858506d90abe034864d055e1f162f193af29a91dfe88785e306aa1ad63708281259210746f142af86aa1f14034864d055e1ad43e5858507ae0f7c7cc877f18da29fca578d268f971ad41aa8d111a1a342467d827f1a011ad6157869382c60d54034864d0dc2178414094d325923d542708029279a1d0a157c2af0d2e0d5468a8cd91386) (ReplayFast.packedGroup 6 0x2ffc7408c0686fb2fd47408bf68693300c6138e81181109e62ff8c1b17fa26fc376414f885222540d589ee803715fc53686d30036053c13c834906fa1ba441487b1021a1cac9ea82b9012246a421884790906026c2568b7507ae310a241cb6509060f5c62244798da61ba44138f0f08f212bc1eb8bcf27d249ca257cc6d18e21a2c972447996ca0f5c637437d869209e40a7801b0da615fc536810d0e564f5415c80910dd220a4402837d095e18342ea85650136503c335859508f234a22b2cb651ed60f5c8c68c4f0a0a317a257c10d086220a43e087b10c8e12ba1beca6d0da61ba4414810d0afe30e41eb863d16c90d9616f856729bd0d261ab801b06920b1e93291a90882112416382cd05fa101c346434986ca29b436983570036053c13c86e9104e1e042bf810d0e564f5415c808d059a027c2b2860d0d861b142f28bd11732069c1f18125026e0df41a48b650c5e50cc04d8bc48acb4f54048872b0572043453686d30dd220a43e087b108621594323c09b095a16564138f0f29ae33c2256c4ad08f232a22b2c43127aa0244257cf6b09062b5466f4483895e479c65b436594da1b4c1ab801b029e09e437488290f821ec439593d5011a0b34048809f06ca18342f2848317a10d9621889d7153612b4257836508f222f468f4365a3ce34d2163c483007109e600d8357029e28ec369857f14da189c93286e910521ec40e98a370c1a10c413c93c70882144c01c8365021a1cac9ea82b924b20b1c04886e5237620942b98473095a2c5c1eb8c4513c6310a1b2d2651476043439593d524b20b1c04886e5104a11cc2568b7907ae311a13cc01b029e29b436986e910521ec41ab862724ca074c51b860d086218242bf85671ebe00bc1b28091013e234c2268a31083a16dc2d881cd04f20434395833f0d2e1b949d38b35082614fc2a9856505560ee41f58aa3142e2a643b486a7095d09e64eb810d0e560cfc34b86e5274e2cd420985530aca0aac1dc8b8714062a620e9ca3b035610b430685d1137a11342108964829f006c536857f06ae225421484310da6053c374810d299a178c0e9840115ce15cc4138f0f10521ec49ea809104f216541eb89d1162d165661489bf186109e644a8c3907ae1f3a0e9c14f0a26006c1ab84290882178c9e394cd034a043439586e5059e15f401c8121257e08342d9414f885210c41ab801b112a1b4c2bf8a6d03a61ba441487c1029e0f5c5cb8ad31525074e1ab801b08522254a66857f034a4f5408685671eb62b920c0c18107ae0f745588777156a26b4556418196ca060453189ad0ef9006e2bf801b0e4e0d5a0a7c62f05c9006e1ab84290bc6006c2ca926304f2285457f8abb01be033406e94e9183e3c5410881d314564a440a74595803629b4369857f06ae1ba421484310bc653349318a1501be003c16b82830b2a18ae41487c105ca18ac1ee8a8f151118ae1ee8a9e85cb20a43e08b81135626fc32342838892110401c81a713dd006e536857f06ae10a400d926304f2001c141857323750a0e36986e908620a0c1ee83d715c62ac44df8aac85071b4c374882f0e0e1a4c58b89bf117e2eb4a398bb4800f498c2f184291eb6159c53f80cb01be0cf43338007172a014c0eb814f881e0ab200dc429299a06ac54385d1164e18ac00d814f15b20b942018409080e0a0c0e98ddf05592b9e9e38b9295cb027c372931f00712b8e1ee936095b3178c11c926304f12a7e5878ad9153e140c5944a9b95363392569c8290f822b4c4df8c41266e30fa569cc5b266e312a549cc61266e314251bc5e717a2027c7af41a5834a28ec51b86cb06760b2c17e4a8f937e2a4c5694a8995ca2b8a31ecb89174a2d445e185050c79191e3238b8894c72a241ec8b428f9f22545e787cf16a106060c08a8e937f20bc38388290f622b9a2e9d39b167e1b9c90b86b68a6320c43f588290f8216044df93da839320c43f588290f821ec429881c9039627445b8950d0ba5274645f84ae93572db499b8b6e917f54345af43578afe22fc1ab8b66917f25ec9ea913d067e04343958f05055a0ee415c857f14da22fc4d589d107be31ea4e8c2b913560f7c52789cd14ca026c53149cd8dda20c43f5937893572d9404d8b62917f25ec9ea810d0e5602442bf8a6d0bc610a4168843122b6033445f8c210d421ba423988290f620f7c1eb84ad14711da64e889cd0ed226aa45fc43116ae1a8445f847310521ec42564b1796fa2cc45a1876916e92c4e1b7858506e70dcca354a5f943e28824bdc57f141d0dbe4bd83df06dd25ee4bd83e112cd287e1f0921e895312a450f8a4e84f3178c782828304f2003a52eca5f1e0629723fbc48d25c6051435084e301ba1fda584c0570152294c0f54b05a996015c1d04aff942a2aec06f8235001d2bce24692e30d42294c26b898a95cf12a41ca84730cfe465a358ccd9190a4de465e412b82561614358885a94db19348bf826088030b3c20048d397a229b2325c5e90c95119623288d2900f01544034ad789ea3b4a4a0c94112d52b5699b8ce2958f015c7af40218042029a55dca7f01be285255bc27b04fa29fa559c6c30bde2abe227853a955737646a94aa5a19e422c2f94aa38b360fac5c34a9ba66e338250bce3d1aee03b450b4a999c8e3a0c6c88e231d524c2c77449e58baa46221e7c9e5079d07ae33c808d020e)))) (q (q (ReplayFast.packedGroup 6 0x15cc00d800704f20d2417e8303058e023404f8b9306ae2bdc288836286af083c10988c903a10d260c0857300360c9e1db83af0426521c6ef819684f309e40034277875e09da15dccbd0af6328a003c181000e006c15d82fd064e0fac1a48f6c864f0aec0c0801b060644f41be42bb8302001c00d897b1ed60fac4f08025172e06541d78f6d0576377c7d68c768423007c031418184220cfc1088007003606043708659050225dc1ab838483030c9c003818086af1b8432c828129a60cf496484670d390c9e11c8210845f0d6c1f791dd1ece0f3a108c01b042208bc141c65927a10846003801b0afe29b41088283064e0bf41638303274e0eb41568fa31eda0f8c41d81c8864f001c0c08283842209e6003801b05060c0c89e82fd064e4e9c13c432786060fbc1d684130fda46a2108c0070036084419382fd06060eb41a48f6d08263e8c0e682ad28a64e9a1a4c3f507de0d92193c007042206062bf8a6d004a1bb4417870703021802108c007003608442c8828305c20bf4181913d075a0ab434b93a707de514c20980fb03ce08640b186171d523ba46c88e5f06162262149c3ef16690a0e1088007003615fc117869906b60fbc8ee8f67079e09de13b82ac845f0eb400d4211800e006c108822f05fa0c0c9d3913d04f30eb4156422f8036001c2bf869904230d6c1f7945328ba0c0c1d6919b0826063607d822e81bb0eb4156935f0319001e8bf842904220aa4003801b0bc61104a668449154e4a3406e8af70ae625f410882398afe0cfc5074211a4c6006c2f180070852110422494cd154e03742b9928d15ee083c10882790a6e2e4c28b827b0472100454542798036178c003842908821124a668aa701ba15cc9468af7041e08442bf8a15019a456c9ea8a0e84ef0ebc209817b284108469468513069223242d940dda05609dc00d85e3000e10a4220844922fe29b450a821101be033406e833f0522003c78a82790506307c51542838dd6203c78886850f1d09e61f782d710be5082108c01b075a09dc2f1800708521104a668449154e4a342bf8a6d10021b9c4138f0f04f2084499e840115ce16647b683e30de60722108c5e30852285406f800f01ba03341418c1f156e084460a4283a99a0b5c14142798036178c0038429088253342248aa7251a29b413b8a15019a10c42bf915b27aa200437388310fd609e423991970cfe3c44358427990021b9c41487d90f620db42548a1f14b909de00d85e3000e10a422094cd08922a9c8bf85130692121413b829304f20d1420882e59e2a075a149c5130bc61104a668449154e4a3439582cf00722b9c0d48fa70b3109e600d917f299a10a42f180070892110455383490a26121413b81bb075a4a3455b82ad1bbe521c2cc8f4484ef0eb42be8513251a09e419f829104ee190c4e94279875a09e49ea913d0fda0ab41cb841284f30eb455b82ad04ee0324107929084ef16cc89b81b1073a00cc1fa8a7e83932dac1eb8c3c800f178c214801b24c60eb452880070ae60fac643815128462c3428c827715b64d9c8cb400788523d6c2b3801b075a498c2f1917f0392001c50a80cd01ba09e419f829115763c541ad83ef290e0e9213cc5e3003607249318429000e285406e80cd14a213d47ad83ad086215fc536832727aa4cf404f91bd089a465c210867f2016251c93d88010dce0b941ab83e31eda4a440ad829304f10d5e7d083d715a631c2193c4290036072400384310afe29b431586ec800f53342148f5b0ace498c2f1800727aa027c8de81eb152a088a003d4af24c6178c55b8006839310a49318567086245fc00d857f14da0d5c19382a905220cfc2f18bc7075a533453f835b07de26641e794210b2220040cb90850dce124441391971e1e19fc0e48a5b125229320e4c6e706da0dcc1ef81c886af498c2f1842906ae4f548ad80cd14290d5e2148f5b0ace178c50a8abb01ba0d5a193c4291eb6159c931832716124f52193c4291eb6159c00d83ad22fe0dbc14b805313fe07ac19382d907de508479b841286df006c21485e324c60fa42c8857f0ace0eb42188a6d055a09f41c08a7f28a62ee4149836e8703064c1c0839b0d92200428086e710521f04295837287d329447ad8567075a266428c835b179616ec3508b09172a4f540298ab7055906562b983eb190e084c0ca437d8ae60faca0c8c8686af06cca294195875e06521a4c3ef23ba0b5c44f427993763bd20e9c20d20e90696395833f1362084c24081d0829f314c7c0898e80370d5c2bf8a6d0036053c0e981a5058e2ce435c8b2f07ae2f545eb8bdd25fa1ada0d2c01b034a074e1ab814f14da15fc00d842903a610c45f7827907ae2f4a13cd39b0dd22cc44df8b3683a710a42248441299a22545938ad90505053e00d8b010afe006c0a78a6d03a62ce435c86ed10621fac13c83d717aa4de45eb42799662174c59b41d380362c0400d814f06ae09e40e9834914da1bb441388311e1e1fac1be94d718364de45fe437d97f24de460b43499806308c5fd8c19184e111c6094279829e006c0d2c3570afe009434a414f80360d5c2bf8a6d085210c40a781a5112a09e458086ed05ca0f5c569427998061fd49928c12834b15fc00d84290862053c1f48a6d04f24054580862a829f0d5c00d814f085210c4a66857f14da1a540d2936d0dd20d2413c837d137e) (ReplayFast.packedGroup 6 0x182402c8a748683147c5858bcd0b61080624983750445062e9b2945a82af08040c58f0c80cf0fdc0ab839c801f0d6c8be919907f2145c007834100cd145e2f781a7020e19f404f83a089bb193c8e891d30fdd08bea2f86e3045d12be1f5859b10d112b61af8f1289532c444c481ff143509361ae824c890b174429d44838b7e13d450580650b323bd223ccbb90b65119e36186c706b1117e4fd8b5307be2912223c447152e0f645a9444787ba18fa21ec21324d110a627a844b0b2210a2219cff711a110a61278c8714163bba200c4f5141600dc32d8ef8849b09344c143ff90064b8c09e92410b4207cc1e342578296095a0a7c14f0b0e2d7a1fed1cf03250f6e1ae845e877b4fa45b243b98a3a1f9a1dbc6e3055e3e7c28d8038876b0b34a1643b38d9610043c6439b8e922c921cbc2810dc2104c3a188d92a1d0e56aa2833287030ff421e848b05ee12fa1bfc3ef26e90236046891086fb00cc1ae827b16450de6a568363087a122c25c4375952a19d21b9d06526dd0dae245803885d30dac36182e884472314111436f890e135c25c436d89a2410218bc31713e100262f885ef0012075a1b5c48d0e090d9640683dd09050d862e2900b29790ba624692e328d206ac2da82e884e30d84138436397320b5c3464343876e28cc1ed8b5485c72d9451785d924e21a0c1714327a5ca0c9c2cf428785a245f450391f5114109ae1bc92e2830b17d409f41458502192a095c007025630442bf8b60825704ac0348007027d04ae09593ed025615fc5b5412b825625ec19f8007028a0ee409f8281076505160c283430b0e0a1c1ef896a825725ec09583b9000e196c1b1412b830a0d0c2c3828702560f7c4b6412b92f606141a18587050e04ac1ef839712ea25c40a2826b12e50d0e14383df149d0a1e2bf8007050e04fc1189394850f15fc5ab818502560a1c2c380070afe1b341a18c530a6a04fa1a1c9a1133a13ac3428812850f15fc5af426b8d06176480a8931105220bc40287070cc906161a1818504d60f7c5278a81139a29a2135c57f16d60616095927f104e3c3c0c283d707be0f74527826b050e299c51c94d7028a2992143c3df07ba09ac1eb828714ae49fc41887eb104e3c3c417870710521ec436686b722ee1a24a7a86af072a21c41b24287867e49fc41887eb104e3c3c417870710521ec43668287267a45dc34494f50d5e0e5443283658df20c347db426ba4fe20c43f5857f06da4de45084185a4fe209c787812b0afe061452f8b7906ca535c0a28b64830b49fc41887eb105e1c1c414857f12f60cfc1be8287267a4de4513412b8afe001c09583b9030a09ac326883306c70cfca26426b830a15fc003826b0f8a0e6c3bf426b830a15fc003826b07be20cc1bf8a6114fa0cfc99e927f242e0d8a135c1850afe001c5d58bbf17762dcc5148b8324fe16242984185868609ac0c2837504d709ac1a1c2610caa0a1a135c57f04d618bc366857f070249fc1ff882706e63c3c19f933d29ae2d92135cbb5171a17e45be418587be09aa095c343025601a4254412b86860eb42bf800706d6001c2bf834300d2111c23c812b0d9a40541b7882f030a13a45b2436b8f8a25bc2cd8df0868715fc003836b06860984143865508cd0d0e1b5857f000e0f7c2148941067e1bb44178707076a0dfc1a18a61267a0d8a1dac48506d715fc003939b06d60ed45d587c51776266c5b98a2912de1ffc5c143b58caa1c341918b8908662de21b5c57f2736001c22386e910621fac1b58bab0f8a266c5b983b514510dae003857f08520b84223812b077a0daa254c3df149e25042bf80070dda20a43e0848512de29ac43f93da890b0f7c4a08375800e0f7c525887f0ee90dae1b58b6486e70dd41b94483a93e2d62240c6a71ab911e623c837307be0f7458993510ee911e60958b13202a20a41b9945114bd04ae5c68b7d146604ac4d244679066412c1bf443388663e5a1b7c36f07ff4e8442d8364877b17642bf939b08ce1ba478e868316f620a441783ff100a1c1ca0786ab077a087c40a4467934a2e3442b8b7c850f15fc1b6833f267a0a1a223cbbb171228bc5bc812b13410dd61ba8a5e86df0dbc2c293a088532c4c1b6837310660dd43ba8a1f26a20f74510440180622772157c035055d0ff62f78a3c84cb0bb4132423d847a321a1f4c419130d088e4538222879f076c1fe438187022de21dbc3df07ae291a1d8d33d074228ec044809f062e228450386c5020e069c8cc414585a2532c582801f004646c40a286c5287e46620a2c145140e12521cdd01510621fac1ef8a7714c229ec535858126f10d5e3f88356872f0f7c4b4437f87ae17f218bc2d1062e0f448bd84dd18e9003e168918128da33bc007437d8fe22d9494485d9100a0df45b3436b86fe061680a882f0e0e1b3499e82d106620dac99e833105a2405441787070d9a0e043a981850d5e1a145d64381976217e45c4437f86ca4e842fc8a2686fb1a0c332436f92ce0f6c4c6436b96f206143a9868516e90d9651083db16850d8e53b8a7b0d6e29e21a1c34314f90d5e219836a84b31af412c8bd086932e541bf43278cfe213211cd4cd08520fec13c419587ae30e20c0c3b11db9006e37183ce800f001c19f81810ae6001c11c801b064e0fac6438195075e0a3c203894c847308e40034279889211044ea40078302)) (q (ReplayFast.packedGroup 6 0x3b84034818a83fb4774339835b05aa514c8e789990b5e1244110821715d905361d6835b19d2514c1f7828500360e740a691cf09222ea200dc3ef06b6006c1bf418b831652720d2c3dd0afe2cba0cac10d0e564fc419f825d034a269a0a7c14f0c5d003e0078cd700d204fc13084ab14ae15fc5b383dd159a07f4241400f99b212ac52b8cd70afe0654007813e832b15fc5b383d7187212ac52b84e90afe2d9c0ca83d7187212ac52b825d004913a644a94d4832b15fc5b3819519ae40544138f0f10521f0427485e10bc6185c97244e98956295c66b8007197215fc5b3919d0c1a32444eb843127b604b499b89c3133e32b2255c3df0afe2d9a241c895187107f62bf8708801f33645b386cd07ba01a43748acd1052209c4028f0f03fa332c0078cd107ae1e0c61c400f922a0f5c0078c3883fb2d9c1eb8231187105169158ccc81b307f406c8145193232841ee8ac104830cfc12e8482828b09042748c9d028a06146504145828a328c2558c9b06b632843288b3d0dd113a6650818507ba523456041fd8afe2d6a0a2c1fd1946327c64c81450cfe328432a889a84830f5c61642258dc208941ad912083fb0434560857f03f905162bf8b5b19ba04346508241027e1b840a242418afe2d6c650824109d232640868cdc89d332742ec8517194509066508261193a15fc5ad823b24c632641208ca31582405441784e9193d145e13093b084ab099c12a80388a1f279c03744e18d7a1b146c48d6889731b247a18121181512a6030808709963fba23dc309260d119e02c8ac6888f0bc43c244438ab63d2a219c2290afe09a2205c43327dd10163fb8af2827b04342f1813d25c612343fb82cb00ce256a193c829104e1f64787832687ff18a491b43fb898a1284814433781ee0cdc82682e1093e377a1fbc04300de40cc0768e3a86030b2c18043959bc2359c0b38e028647016c0308d7a851337d46f4422183d211e2100c1e51abd019e26b869e80cb019c03483ad02522814110859900ca3b741008fa305520a8c9f88f4503761ad2100c3ad044204a40338405140a0804003825d0d3108061d6820104ba090a100c49f00ca0eb42cc8d7f00d23b7432c85f504020ab474d86051d76010c25c8ec1082e4b5c8a44201940a101c1fb83fa80cf0eb41108129072a166403283ad00ce080213dc6590403080449d89af0bc60ffa094c22102520a5c144917f051e0eb47d193f1045e3d9c13d859710923b7457880690c7e2a5a13dc3ad22fe4fc4117827b088d09f65de8fe484f7001c221860e8403282c56b412984420eb42058597109235fc6f8820100d23b74148828b1d36001c72980ef02522ccc49d94af1e3e3a343b7944482530884140856b0d9e01a41d68edd0dce209c787828b000e0c8c094893b1dbe468434b42019092165c140827d04f60eb4331893b135e52bc2f18a7f28260802205c3ad080b166403291bb12750fee6f8857707ae11ea1fbce7106ee0e747578bb91c621d948568e8d1c7e2f040f490be87b736047208e731dc63b0c0769540872f27f44c443958d7e119a1c2c12b08bd0df634b85bf15050d661bb8eb31d1e37cc5048e32864b138c84042eb86ee35b46bc8d630eca35ca110c3ad0b32019417581bb064a0fdc1f789df0c221b84140837d06b208847d181d684430eb471f83951ce235fc1c280ed067e2f045d48e8d098608821cac1dd03b638545dc8e30870b0ddc1c28b0286b30eb473883ef07ea0ddc2028e9b061209d4801877906b23e8ca608f4486b339c474d83091afe0ab4077833305c248cc9c68c1c864b0eb41ac42eb80ca16641d68377064a3e8c6e5839707ea0fdc1f794711c7e039c1ed86110dc20a041be8e7105d60b8419f8e9b06120e52175c3ad06ee0b64746929d20061de44868e9b05360aa47298edd05d601a425443db8b3201944ef4397875a01942cc8359872e277a192c0650b320eb44ef83ad0dc20a04118837d072e0fd41ed8e8d064a0b7c1ac864b0d8e07c4338890b0b7224ea1edc39707ee0eb41408e711afe0ddc83390031f921de438783db1c7e26e46f843db9fb2086407d8e9b121a372a1cbc3ad050239c4370837d046218441bb8eaf0e860e5ca048bb9067e2f043b38e310f163a32191c32302521a142b543b787ae30ca1d9d2910a750e2e2ed916c870b2ee40e842fb8d864f1c47e42c78e8e18c2157c24d0bc628049e482fa84730434371872b27e20e1411c815107b6102c320853505be178c1fd8a0114a2015c2268b950a360dd42b84239870a0cfc12e872b27e2043427a8a0b048609ec13e838b03a628ec04f83b30472166c15783b717a20e4c53a423984720b1c16f438b84ba090c13e827b07160fac331859b1bf50e2e395825d0dc608e41c582df04f246c41c34385a7e21cac051838507b6102c32084e105bd0e169f880a304ba0cfc599810d048609ec97383eb0cc6166c1c284e18bc60bec50044ad8dc612b2241cb33000d0e2e395838b05bd080612e8007021a0cfc39593f10486120c0e9809f04f609f4a578a310b660b7c0d485e3040200e21dcc35f077112e696593d90a1e12e21c2c70b0d2e37fa1a0c05528dd0cf624483408507110c296931080cf1b8432c85e129a60a0469284e105060cf45d4869d00ce0e1488742838502178437086591042349431a82828927178c97143f98c0e) (q (ReplayFast.packedGroup 6 0x40471c80f91b7e0204084871b119e399c3d3900700a60b4c73980471cda23dc2ce9366808f040c73181011c7203e46df8081119e399c20f82d71cc2011c13d42d78ce20f1421586212559011e0239007019a0c1c8f98fd30cba389473985ad09390b4e0828e6f019a127c2518e6d083e27b424b844f1cc2197430291f31c910426029828f094639b420f81091bc90a3e04b827b85463922084c27b22d61814724410581fe04146df8d6d051e042488642af893e13d2085c62914a504260848e3901fe36fc0858e631bca1c4438e82f1220d0a969768e24851f04140848268850b05c488642839c4a06fc0ed820284fb1554703427b889e127c138d3171bc909a671c8d6d02e305c46f241578bb202948e084e702ad095e0d48521248109360d5835b112a0f4c313842d059a234c13385d10c1908e627e895a84430ae43e5421387be29620fec5ad2371068e0e080450226020c03084cf061a1cb439487510e3a067c04a859d093e12520c5c72107ba441a0a6c4d508d904f6042910a82533cf40eb412588ae0494154828f0536185472b8e750e063b92092cd850c26186c6c182911ad903a635184ee81bb16742df40c780120092061cc870b22277a033c57f299a019c061806480cf019c12e94cd075a15fc11c82af000d030e0338a010bc6043452893f100ae4ebc12e824d299a0eb4061802f00720dd4210843f0882251c0038c8704f5030e033833f041e178ca6683ad018604f41418361190e164476d40c382960d7c0338a0127e2015c19f825d049a53341d68f5b09ea0bec061812504ae1f5c89e80dc818716fc003818a80cf15fc0048698804f196c01b8df280130d6c67482310afe477416b83ef018e030c004864d0252019421e8b990a2a00da004c0c70186514c0d381bb004e0eb41ad8ce9046215fc8ee82d505ae0fbc0048f6d082601940e686e3097a12fc0338c0d232e196c0a64009818e030ca2981a306b633a48ee82d707de2ea40748411001249a451f40e98186031c01383ad06b633a4118857f23ba0b5416b83ef00ca084c21e8009173219d4033836f06f210fc32d8aea8187514c06394af004e0eb41188199291a0fbc061837108260cc4074822103fa20043748829105e1f6438382690522048c33a867f0d5a226c69642698b7e3b820fed48d06b608c41d680c707de030c1b8841301d206ec52091a50036473414882851b063acc7218e570082077c0368a431dba15540fe4221a3ba0b5411883ad004e08842f1919706ea019c0c5422187de523411880c7295e030c1b880e9044216fc200422187de0eb4209857f06b6523452091a50036473414882851b06390c72b839702e237ca074c64d05ca443c01b40c3a8a6031c0d381bb004e0eb41ad8ce9046215fc1f78213039a019400d86e301d2030c094c701006d030e27a82210252030c4fc412994163ab40948dc884430a4450e40e989ea03a20fec2911dc103a603483ad018e084c00d9453039a06ec1f780e91d5a372476b828b052204a672894411d3103a6034835b075a0fbc2bf8ce9018e084c03291a523ba0b54a29821515da006c0e681a7004e08c416b948d01d23dc4946859b0afe0d6c67480c704260194a4691dd07de0b5c11883ad004e514c0d381cd00360b5410a8aed234a01a40748f71251a06ec0948411147e00ec1b28eaf1b9609f474d40e9a32e03a4272855f0aae277c29b8a6e81d314fc0dd85630aaa157429b812901d20a447678dcf2462456476240e981d219d4083803b029a0a5c0fe82211d6a3964a208dd08443451435387790e1a3fac76589051d8107f66ba8e9508c23a5a0a6ceb31dca373c74f82a51cad04a62bf828b05a609c476e40c786b633a401383ad046215fc8ee82d505ae5234a2983ef018e104c0a681fd025601a411091970cea09a48fc86bd024635a4094801f00760e1c1459577121216747678ed71be63af476e85292565088603483ad082615640f3867f00ce294c1e382191482200437488271e1e0882169cc6523f2181476784a31b9d088676a8ecd1b9a1bbc2518add07c229a20c5ca0b1da9053601383ad06b633a411891dd05aa52340a686750252242425e80fb131505360338a531315031e2bf948d03160d1401383ad06b633a411891dd05aa5234034814d180247644808ba909be262c430812b050a0a6c14e8e751b063b9476280c71b9d053603483ad28a60fbc770829d052204ac1ce91cf004e0eb4118814c83fb15fca46818a829b1014094c6c30d7a16c41c34027875a4774a2983ef0776214c976814d004e10441bb8eb11dc6395472081df06320fb43c4871320064c1c739828f1b0201041694027804e0534a29835b19d24bb41d6857f23ba0b54a4683ef08262e740fe9421234a04a410b8aed090e02b40958e551daa3a746e682ef0639009e0a6945306b633a497691dd0ce60eb42bf948d07de52bc1108f6d0826019401381cd251a2aa476d880d1caa3a741778dcc8443514c0d1835b19d24bb48ee8853075a10445d484d904420a4415483da8443514c0a6823122fe4bb41d680371dc105368ee82d7291a514c0a681a718160884208829d0a96443c2194221a3ba0b5ca29814d295e19cc1d6835b19d208c42bf83ef1eda0194013928d147e2aa413183eb13bd0536a2992ed075a15fca4683ef029a104c0fe94210516) (ReplayFast.packedGroup 6 0x38e40ee8077061a39dc02390e484e309c408081c51c7109c66b6821782ce37920a3c075041235b41418146841315cc08586c10d8e031402982090ada10745938aa7103108260808e3901f236fc029853f0216041473780c50722158c7358de5038e01148ac8e6d083e2c9c40c414780ea042c6b681a3028e381c1c8811d2259051e0d18e39000a3d3438a903c800b068c71c81dd0a7e041473780e3104600140a341a38a7e042c06680c90196244c6df910d0e1e1cf40d18e0704031ed4712821503e1068e0858391023a085c88840758a7e042c36286c10d8e041473780cd0196031473380751b7e068c71c8101132e35b4731830b040239c410481e303ca389470385631cd60a0c886870f0f362e1448284151cda07f425c849f050908266b6803d0102038c6af42019cce031406680cb034638e44cb8e63061601d46df81011ada00f404080e30aaa080470341a39cce07ec0d18d6d0206104a0e2c1651bc9068e0ef80751b7e041473780e3007a05dc0a38e7080eb041473780f901f635b471c81df02ee01d473841778aa20dbc73541478b9605dc800886c8217041473780e31ce6051c73881a31ada07146df80fb1c72172c0bb810b1cd20d14169820904e221b4733871503be4dca169c4c9098e131473b8e6b1cda156c2b084b5252d09c61a281c51b7e042c7348057028e39c40d18d6d01f638e40bb81051cde172c07e8e631ce6038c104886d29fa1c6435386a90f7a39dc73a84ed21de127c92786208413068c6b6803f1bc9042e0a38e71034635b40e28dbf01f638e40bb81051cde172c07e8e631ce60b5c1fb87150e321d6c3de810b017e08220e2c1a31ada051c738828305a639a40e280c5019a39cc06582711c72265c73181a31ada0414737910d11f61c3c38c82e105de0b9c3d387bd1c92398483d91791cee197433888d71cd90b4e0e280c5019a39cc06582711c72265c73181a31ada041473782d3221a23ec38c82e105de0b9c3de8e491cc241ec02c843322f239dc3028671063a0b962628e6c838b03140668e73019609c471c89971cc6068c6b681051cde127c25184a71cda39a420f81fd1c4a0b4c17881c510690b4e0d18d6d028e39c4141c1751bc909c60d18d6d007a051c7388e73020a39bc2e5886d02ee1c4438a871d0eb61f4471282831cd209c424f84a306c90a0e0d18d6d028e39c401e886d0e221c740828e6f094e09c20d1c0f9020236fc71c81a3040f071c6f241a381f236fc0828e6f040e39a425381a31cd6051c73881011c72172c0818e631ce6038c5d987210e4a1d6c3de84ed09e64e4c05f86a91cee435c73a816d07fe158c7034207834639ac0818e631ce6041473780cd083a11a422181bf866239d20d1c0f91b7e040471c81471ce239cc0828e6f01c6068c7348283093e128c736841f274607f42ce8e25037e076c103884f1bc9081e2e5874b0eaa081a141c1051cde040471c80f91b7e051c73888110f6e1c74138426581f20b4c6df41a3820238e407c8dbf020a39bc25388110f721e544598de4828f39cc1b08e6b028e36fc14181a31cd2041473781031cc6099473b828f8d4e003a132c061020a39bc26384a7051e399c1329366851f040471c81031cc602040828e6f01c60c2c0ef88cf209a1c6c354828f1ce909960828e6f094e16741328e250b5a39b44d1853f0b4109960828e6f094e040471c83cf022637920d1c283020238e40818e63028e36fc04081051cde0d8473584c700c239cc07180cd04ca127c2518e6d083e4e8c0fe859d1c4a076c6f2884f03461d4473b872d060e318a132c2830206398c0a38dbf020a39bc1b08e6b098e038c1328e49012e1c943de939309de39dc35480471ce909961418e73019a032406285a100a6154c2aa854d15de422c1d188390d92180c228844f04ca17140d781688507051c6df83611cd639cc6b682690506031406680cb1c72265c73182e5111d0bee29f88c085cb1c4438e82f110350a167318e4905f6408c04b4283828e35b46df82e5093e39cc0a38dbf020a39bc2518e6d094e39a420f81fd1c4a49b456d80c5019a032c1b08e6b04d238e44cb8e63098e01849c885530aaa1b24703866d03c24a9473b42699b7e35b40828e6f03f60a141b782690e3e1d641414365a77239b2141c1051cde038c5908271094639b42d68282828f03e407d8d6d1c7209a481e81051cde39cc1b08e6b01f235b407d8e3906de03f473180cd0e1e1c5c3bd8365204a051c733436f8a7e15543118e0686cb1e6c739836101f203ec13482d71cd203f47318d6d020a39bc73586a70d5239dc73a95011cce43bc308862120a214cc8de8e6c85af03ec71c80fd1cc603e46b681051cde39ac263806101c60334065804306ca450403786110e1e1c6438987a70f7a0b5c3538e7721de1a6c733865d03be0e3446b8e610ce239b216bc1051cde1e6c460853f01f638e407e8e63098e0184071921b1cda0c3c712808303b6233c05089b71cce39dc16b8e6086cb03e407e82b486c339cc2a8834481d3132407443458b4239ca198c6a9001d0c760828e6f01c639d444786a924090c1e24f84a713da107c73442858e260a1217dcd6d2ac23922172c713111d0b4e08082711c71042e0828e6f09e2556473b810b1ce909ee0e38fc5215104267128e07030618b2023c1031cc601840828e6f098e))))) (q (q (q (ReplayFast.packedGroup 6 0x1674792416b83f615cc0c88e071bca044c00d8f271cd24324399873d27ee1ed4735853f2af1057e0798202828f127c251844d00ae36fa0a1cde5003607dc0f681f31c0e38e471281bd040904d6a27812a825340cc82283fa823b010c4364119893e12d417284ec82170774102854101fa1d52082d10d01ca444a081c4e301c103f63cd873d08b600540a140cd89be0c3c0f98e6d019a1702050c00501420c2c73b89071ccd03a644184c7000a1ee4254830501c2138c73b80e9027a0c3424f84a31cc2398c9228dbe81c726ec73740d3902e2702032c53f00ca11a2068c29b0662398a065c5cb1c7103260028d3a805716fc7394029a0da443200dc0291c7200140b1802b1cde03440148e39005639bc82080291c72032c6b68de502ce381c0f480c9005639bc0b180d309aa134401e913903aa046c7ce801b175d032e0158e6f02c63c9c98780ca81a356f410c40cb805639bc0b18f271ce214f41f540c982c6032c0148e391bca058c0b381751c0e032473840cb9f4635b2015cde5005635b40b381751c0e39c40148e3902c603260f48e732aee155408f84790b7d03166b68083081210447338e630616555a015d095005501ee030800525220a8c7348e49082e012c29488c10f3a1e4c7dd86fb087208fc09a406d92320ad2032c4df1ce501468708e72805b00b401ec15f0afe0192015c02b0052104471c402b805639a40b18005252200f2024c0eb29f6025201ec02b1cd20ad4156860500b235b46df80291c72058c0028de502ce381c0f4803d093e128c062844e807b00f4ab187110e3a03ac04a81bb043100ae6df802b1ada129c0be87110e3a2ecc1f0881a805736fc03d802300a239246f2802b1cea17dc253804901921d7c3ca934100da10ea064c0291c72058c38f8bb3012f06ec0e0826d1c4900ae253804902c60aa473180970e3e1c947f587950f7a4e4c73b93431cd615e401588c11ce2149429f859280f7058c002807c80eb132473b8b9b1ce501b600b812d049500a601481c51c0d011e2538638805f39dc3198e6c805305c46b68163000a37940b98e71259e40bc73940059ce6042c00280471c7203040178e69019635b4014804300da011c71c80751c4a06f46f24075805e39a40828047019600a46b683f70e1e1e9c03d810b1cde032409081b3265a01d2066c59d268d032e0238e3901f236fc103802f1cd2041473780f91b7e01ec0858005008e38e40608bb30e361d2c065818f03e22c847038b8b1c49032e0818047082501ee0178e69008e041473781bb00f6040c07c8e631b7e129c5d987250f7a4e4c73b8129082501ee0dd802f1cd2042c00280471c7203046b68029008601b2017c047005e35b407c81d7008e38e40178d6d01f236fc1038103000a042c209818f1c0e09c403d896a818b107c73640c183be0774733818f1c0d00be0238e39000a041473780cd0182381c0178e71018a457473540c58a82188a017c0471c72030470381dd00d600a402d810b020a39bc07190e11cd6131c13480fd1cc640f438989b71cc208d40628087010639b47128121005d0316085806b008e38e48708e6b04d203f4731805b0182381c0ee81051cde131c0718029207a1c4c4db8e61046a001436380c51cce028473b83c51216048406840c580d6011c71c90e11cd609a407e8e63020a39bc263802900b6233c3878146818301ac014805b008e38e4002810b020a39bc07180c9031e0474ab681611cce0d746f28197007e43840378e6b0e1e131c13480fd005e398c7368087119d00a6023800502161b1436080c902c600a40b54047800a042c36286c1019204046b68119018239a406280cd0196265c73180c9122636fc0808d6d020a39bc023849f094639b420f81fd1c4a05b40b7883482db042c06580c505c20bbc1738e491cc208ac02c8b2705b1011e88687110e3a00f407188fb012a011c0b78e248183033406580c9122636fc0808d6d020a39bc0608e2502da44540b7c1c11bc905b606481011ada001408586c50d8204660b18029042e381a060c0c9019603344898dbf020a39bc25380c5132e398c0808d6d000a011c40d871b0f4e2c8418780758b3a0462023c10b0d8a1b0436380cb05c20b9c0d14005820a39bc29f80471cd201d40608d6d20661c3c3cd873d118239ac2a885631ce2381c0028e672912379208cd3471cd9030603a853f020a39bc07180f9020203046df8e391cd615442b18e711c0e172c0ee827b1bc901d603a81011c72030473585510ac639c40b68e068183011c73480f91b7e041473784a70a7e23043ce871d04c901d629f80471cd204147378d6d00ea39ac021846a80eb15442b1816e808f14fc0828e6f008e030405f84c9098e131473b8e6b1cda118c87085631ce2381c03a81771ada05bc08c41778206040420941199cea042c36286c10d8e041473780e3019a032406580c51ada05dc71c8913132e36fc731803d0d5207d481f811905c20b9c71281a38c8a39820bbcd6d020a39bc2e581470e1e1c5439e875b10461ed484e810f14e238920a3d03d1ad901d60828e6f008e131c73585631c0e438473880e3041235b40b781a3000a38e43a085cb0eb24af2023c53f021604147378075028e39c42a885551cd6381c13880471ada05dc8a78e391e9a0802023c2711cd6042c36080e3019a032c08181011cc6) (ReplayFast.packedGroup 6 0x1404780e1003602d4703811121921ccc39d90070f361e644998e6b0ade511c24f8435002e03344bc81cd1c72172c4c940cd8cba0c141dd82d5058a398205ace7303e616b426d80591b7e023c00288dd023606e40e680b5225a2c641ad850d074902d602c8dbf1ce623740e68e390b5a06e408d84db255639a40f98005011e03840658e6f1ce2013c05a849f019a1e7c16a8363120e19e2066cde50a52012c20a8425086a39ac3ca87b9102102d602c8dbf009e39c40658e6f1ce623740e68e390b9616b40dc811b09b64aac7348de50a5207cc047801b1bbe46e494f8499082a39ac45480b50a7e3092065c0591b7e001473984b30b5a07cc0fe8299006a008c2f78f9d0156402c8c040599ce60a9402c8e391ce637940e3802f1ce2044c0ed816b03ee02f439b85c902da39a43ab8f250e9a2d2205ec75902e9016602c90a31ce5017e7388de5003600140f4817b00fa007c029815b1cd2447c89740599bca072c0174049a0da01ba00acde5008a00546b6829b1cc6012473b830d0d4a111a024c02f09ae05bc01740158c9a00bc6f28045003601ac082910d106a127c387871105c21e6c3a58fbb21aa398c00a8e2502264c54098852506ce08b4841805f1bca044c00280bd246a27ac18d83bb0cea303c0ec819c802b398c02c88831bca006c024805f1cee02f48558e6b23e2105400a931b08a502f673b864d0c0621649b18e6d017a39ac20e84d30fc63cb205ec41b23e1017e26b924c8093398c17080591bca006c21989eb0452180c0c58de5021e04445ca8e070cea07bc0594047853a39d2017c02f1ada011c6f280490226389473780450036041424f84a31cda107c0fe8e72805f00bc73782a301a239d2017cde50092044470381131c4a07bc0238e6f1c92033402f80bd05de398c73a8de500360acc0c1817b1ce238e42e5800f04161a8c251802e817b017c73a80cd1c92379402481111c0e004c0238e6f01d6011400d80930e3e1d7c3e982470492049c15981831ce2003c32a817b0196163202fc0cd1c92379402481131c4a022c0888e07008e39bc07580450036001415492911cc6060c0bd82ef211a39c471c87230b9644cc02f877b017a399c19a8e73120e073a066c0cd1ada006c41a40cd81fa35b46f280490222381c0898e2503de39bc07580450122006c00289f713d201bc388871d241a39b404ac4db1ce501266f28045003601246b680cd2219012673780470092063c02980951e82470c007919f211e19649318e7505361aa47314095808e063c6f280450036025424f80d702661ccc3a58e73083e37940fe93a31c4a167442792a71c72078c0fac4091ccd035e0c78047083e025424f8053263902567378e6b098e011c0248e71031e03ac6f280450036025438f87250e6e1ef409984ed0a4a15d406b80d8831f012473780eb1bca011400d8e6d0946025438f8737031e04ca0e7c6a71ced063e023801b1bca01147378e711cda128c0828d6d00a6149407580950e4a1ef4262809109da15d48ac8e6b083a4362024c0491ada39bc0758de5008a024400d850f019b063c41a40498ae6011c2188e6f01d6379400d800500a642849488e390306381c0248e6b098e0334736841f03ea06cc0e741f583ba011487a8351093e4c720e7c08f1cde03ac73984db061e38940e784eb001d073e02e8de5008a006c00280951fa6238c182846d1ccd0336263805d01d6011404084a308360254873871f0e361cdc3a086fd0f4e04c4854834d08fe150c2a285df0d75012602880479cde39a45d9871b0f4e1c7c39b8feb003644546b684a71bca011404881f51ce2011c2928527040204c40248e6b03e23d042c984bb031229240e780cd1ce501265d9871f0f2a3fac38d84a701020184024841711820ca421b86f70db608fc327834d1f7108066f281110226381c712818325762ee417d8e6a808f2ecc38f873701d601140238015026507d65d9871f0e6e03ac29490c9002a011a024c4c7009107c62a88e728093129c02440fd9ada392400d868f1cc5038e07e84b5003646f42c791bf01c506ce0d994791ce506ce0d98e6f038b12c406441b3800a06cc6b680d70b1e4a420d9c0eb1cd63794022841f0a7e006c03787190f7a06cc70385551ce506ce00d914f1e9a131c0478de5000a188c3da94891c7238947338e73036e07f4483831f093e39dc8388e6281fb467c8de40d7a37a36fc075841f1cd6131c29f8de5000a014c03e844d093e03f473880d702f638e498b901b1021035e29f8e6b011e006c0028e070ad24bbc0c884db036e0c1403b8f8703ca3894733879f13e6035c33b40fd9bca006c85081831c72381c98b81dd01fa1c6a0d1cde51c4a07046b6801b1cd2445473784d120a5063e3888fbb03170f74098417d9bca071c022801b1c0e04440ee817d0a7e063c39b81330a4a062c24f90f50aea1aca0c5c0050315063e6f280050e3e4c5c24f818b954239ca0becde50222071c022801b21521cfc7a68fbb031604c20b7c00509f905b66f281bd0226006c738816d219235b40b78e6882ef4c5c6df4175800a303c2688de50e9e426c0ba8e6313d20c7c1e0417583b6006c0af417380360c840b8c15f1cc505be20f8053264105b66f281db0bd639bc07684711cd23c942ce85c282d7076c6f281131c0e05ac6b680ed11e211c43a78e69033e)) (q (ReplayFast.packedGroup 6 0xcdc73140bd800a4a440c18199017a07448ad40bd9cde3794703811100d6007c73684cb00c2127c5cf80bd016a3cf473384131f8e532473040bda6de1e743a680dd033d02d600f8e6d083601840438e77024a23cc73140979bca071c0174095800a0244948818309aa13dc25b817d1b7d024600f8e6d004239ac20d84cb1cd2025422e8097012203b40798e6308de0492048c09709aa007c73680211cd6132c20d80751cd202443ab87111bca012c0308087003600140378d6d015a1ca418280b5011203840f98fff1c4902d6002809709aa007c9944097803e39b40108e6b0996106c03a8e6901221edc388809508ba01840fd8087003639bc1fb80f5243635b404b8729015b076c0ee8108812f18441828687238a39da04ac075003e39b40108e6b0836132c3ce80918f52007c736800500ee39bc26a84f7093e037423e40778f5203749a34075804239ac00f8e6d1bca14fc2aa8905012e381a01dc883000a1aa43518e63075639da010c55109be11a421390e10a76164200fc01f1b7e01d471c8de5038e00bc268816e803f39cc0108e6b28f2007a010c0751c7202442598e6f01ea379401d8e690096006c03084c700ee3894041811303b606f4010880b0e5a1ccc3a892da804302b47398095011e001418280e103f2399c18c8311061639dc731867105ea008416d40ad80ea074403bce73012a02442598e6f098e01d471c80f5003e023c00d800503e60384182830f0a7e155470381dd00ed02460648e6f00ea38e401d8e69003e379473980910a7e15442aa8e6b1c0e131c87c80979e9e42a2048c0ad012235b489e8e7300ea0c3c0e84091819239bc263803b1cd2105c0308e7300ea38e407a8de5009611cc00d903322821c3c3cd874b11821b6c1878e250106044c0ed81bd106e067c84d86f71e06141c1a585dd1eed01d60488dbf00ea1344259905280eb025c737406d81b639bc6b680f100b600140368e6703ca0ad403a89e9071a398204bc0971ce6136c9c840a9893e491204bc03b1cd2007c00d80a90e1e40cc6b68189012d02a629f803b1cd2007c3cd88c103e239aa04bc0911f4636fa048c01f1bca02440c4836d012e00ba048c0a90122007c6b680e503e235b429f803b1cd2007c6f2801b1cd6143c387879b0e7a43e405f8e73171e09f2054c01f007637940548e25038202c46b68e690096006c082849f034502c60c48598815b3d04735403b803e379401d8dbf0366071401781c7038238e471280a98c6e39ca02cc11b04e500ee00284b51e2a1e8c12e80c9000e282c737401f9ce6379400f8e25022601646df8e7100360014054849f096612d47378e69015a029401d8d6d206603c438887350f2606f44598e391cd607b410c9533032500ee05480591b7e12d473484b31cde127c738808f1bca00ec73588b30f221e543cd87b9126623044088e070a7e38e40fb817b007900ee05480591b7e02b40528de51ce212d47348529096614f401d801f1c4a10940588a4b1cde127c0418de5000a06f471c81ed043205ec703805d03c202d415493431cc623cc73b40b59bca39247388e690a5214f473a860f0bee340c626826103363d8467e40b1815201646df80ad014a12cc7378ff5054606fc73140ad9bca39c402c8dbf015212d473485290a7a00ec2bf882a8153136c6f2801f1c4a044c02c8dbf1ce2006c00280b51cd202a405680ab1bbe06ec0118d6d219211c424a87330162167486e40a99bca02d473484db003e389402c8dbf0036001417080a90046013c02a8495192e35b4724859d0cba170c71c81b7060a0b2c730821f05821dc43899033237e39ba054c0b51cd22b6c26d8de5003e389408980591b7e39c400d8005015206ec86487330e9602f471c80cb0932189c216859d033e02c40f081e30e6a381c7338d6d21da425a05ecde51ce2007c71281130036432439b81db098239bc05e81f702d5032e32e81bb1c4a00140e881b70596398488481f4816b136c00f80591b7e0014071915b2722074201dc01f00b236fc7388de5000a02d42d4803b019614a4734805712c900ee05a85a9003e3794002803b0096259473440cb8776379400f8e25022601646df801b000a032c71c80cd0e9e1c4c39b80d1026639a40dd94b681a300140db80b509b6379400f8e25022601646df8e71003643240dd80d11ada40cc73784b309f50346047804f0ec244f41648489164e0f4a066c005036e02d42ce83bb1bca007c71281130342078c1f88e66816b0eec26d801f1c4a01646df8e711bca006c00292ab1cd2012c29480cb1c7206dc0f680b51e7e33b414c8499006a39ac737849f11661e443cc879b0e3224cc46090331c0e14fc6b6817b02b5032e08981bd2626426a05ac65d1bca39c402c8dbf09b64aac734852900963df41dd801f1c4a044c047801b000a0c1416a8e61016a04cc3999007221203341618e670436087c17089071c9221649c640b580b236fc00281bb016a02a401191b8816b379400f8e25037a38e402c8dbf0376023c24580b50d8a2c9c5e3804f00aa0ab205ac2d507aa466418f83410ec20ab200fc0591b7e023c00280cb1cde39cc26d85ad03e6038418280b503764cb40da801f006a048405480a70f3e45f424f82e1120e0c7c73b8e630992120205ac0cb1cde39c402c8dbf1ce6136c2d692ab1cd23794294804b03e6) (q (ReplayFast.packedGroup 6 0x106421a849f094a11dc23a8dbf0b86022471281f3078e03840598e6102e6398c0dd91f3289e3922009c1fb1ce6008400f8e6d0016132c73584c51cde133473b8e711bca004c7348529002a07dc2b18f2307fe00d495a8e75192601a40b040159bca39c429481fb003e39b400d8e07032204447d180471b7d004e0488f268017004c73b80151cce077c0108e711ce6007c73680871bca00140058d6d007e03b4436805b0e2a0c2c188875b1cc60f1c022814303e636fc2e58e2505ea39bc0de847115be39a2005c0131cee005473380211ce239cc0fd801f1cda379400280a10016024c18583111cc60f1c14d81f303ee39247128191022606f402e82a91e4e39d473485f70832172421c87990e7501766f28e73002639dc00280151cce0284005809306220f1c0f98e25037a044c0fb8e0703be008473881fb003639bc04b85cb098236fc0858094801700847388e7303f6007c7368de500ba002c0308e071cd6029c73780971b7e01d47348529094201aa053c0611cd6017470385631ce2379486f8f231cd24ad429488fe814339cc01081fb01ea039c0798e6f1b7e398c04480b303ee2832049ce73002639dc27180151cce077c0108e71003e39b40438de5000a1cbc405877b0eaa01146df8089009e024c0dd81bd014e389417081f301c20c847f08e628127077c00f8e6d010e202c3aa801b02be435c731846f1cdd01160ef8de50036071c1014013802a399c0ef80211ce239cc0fd801f1cda021c6f2801b0cfe0c640098e69012636fc02280e7038e025c02d8d6d1e4e064486f8e6b00c2106c5399161024a1d540b8405b80b60282054c4b721a5024e00a8e670632077c0108e71003e39b40438de5012635b402d803f01da02867d2886c8127004c73480151cce0c640108e711ce607ec00280751cd601840498e6f09aa13e2049c1df003e39b4043801b000a03d42e593f3219a1ef40dd811922b501d686f8a0c802700847388de5086214a4009853d11fd01ae00f8e6d08323794025801b086a1e443cb87a70e7211f4099859d037606f48e78e24808f12948734013803e39b404380211ce2005473381df0632011c6b68de50a5210c400980f31cc60aa473a829b1c92183c29e8c8a8027007c736808703be0c640238d6d08323794294804b00363fbc39491610e6e1e547f98755086a127c2528dbf009e44f46ef81bb05c2057c8648e630026491415f8e60808f016c0768fa5023900560108e711ce607ec00f8e6d1bca00140fc806b09aa247473080151cd2012c2948419008e35b40cb805b01da047438787110e261e9c3c98435094a36fc04489071cee04f480281db03ba16747128e070372046c2869110808f37940108e71002a39a42948e73003e39b400d8005008e39dc79e89071b7e022c25290e702263892023c0151ce607e4002806b09aa24740108e61003e39b4330867f1bca39c473485290a7a42d200ace7303f2001403584d5123a398401081fb003e39b400a8d6d1e4e064486f8e6b0836011c73a8883120e240c73b88171cca185473191f10d4a49aa023c1f9000a135448e8e61003e0a8c1548e491cc6011c73b832d0f9243f48774047843e007c7368de5000a198480c84f91b7d00560768de5007e39cc0fc800500d6135448e8e61004239c443687110e3a01d46df81c701261eb44fb8e63002a011a03ac7111f761c3c8038de5007e07e400284d5123a398400f8e6d0036022456f883d120e053417081bb1cee205c18282bf0586004c824406b804239c4739801f1cda379400d80051cde025c07a85cb1b7e02244838e7700d635b401f812910da53f4734870f0e321a9c02b90070f7a398c08c80ab248a201c1708e611c92087c15f406b803e39b47398e6f01ea008473885cb012e36fc03a8e6b083601ac0028089120e39dc05082a9024a39d49b786a31fd61ee449c40a1812e36fc7398e6f000a02244838e77051e398a03ac0050112241c73b81f9003e39b426f807501c22474182831f1cc2398c27886a70f760fa43f08e690d22107487b40959f4639a47358091a1be064203ac01f000a3cf40fc891d102d00867398de50036001404880951ada00fc076806f0e221c7401084d509ee127c25b81768043006c6f28e73012a35b401f80ed00de1c643de870f0e961cf43898091003e39b40108e6b099601840438e6f012e36fc02b80751c0e04440ee8141101602840f981f91c4a399c1f2909a80eb39cc04880971b7e015c0448e6f00ea03640108e6b003e39b4265841b0036379404a8d6d007e03b4037870f0f36117436d87190f7a1c4c0308573010e00140fb80a103b603040ef8e251cce046c8f68907073239dc84586190072086c37b8115022e42c428540a18112007c73684cb08361e6c22e8061010e001440583050142038473184e31cee04f43438e61015213ba04ac09100ea00847358de5000a01ac05680951cde025c6df80bd037606f48ad8e25093e07cc00f8e6d0b7e171c2ce84e311ee02d41b940bd812a025c6df8e6f01ea0244056805300d601d400f8e6d004239ac20d84cb00c207ec04380bd1c4a07cc06484e31cee032c73182a9024a39d49b78feb01d1032e18686a7066d032604480f500d6007c736841b09960184043801b000a1704070859d060a1ca4398872d219a1ea43d2875b08fa11740b984eb024a) (ReplayFast.packedGroup 6 0x19c5b24045875a0a04121403d891a260463c895a80770cfc046933d28a6477411883ef075a0b3420993d5039a03ec0f3803b0432190413b803d025609841d686410462514c2c88c870186060400f829707f900f60b1933d0d2e0b84385837d1cb23a8475a81af061622646c28079052e030c5e886088077073434b803b025613d4505870b1db100ee0519311088a196c79a82b6805f15fc1ef898e805b15fc4c7402b80120612014c68302ad008616483f107a1007e1ad945323ba0fbc0d781ad059a007c4288355087e0cf200fc26701464f5200dc505064d0056289825704d65094083400b8a0a1692002c37509b64aa42de833b01c20b2c31840019ce6002c0028e69002600046f2801b0ac615442ad81931ce214e4897400b80160084737400b803e39b40028e69002635b400d90330e2201dc739400580021074032800100a239cc0108e6f0026001406c8001083a007c736801b0ac6156c0c989b30a6e051a002c0d9002635b40108e6f01e2007c000801508c639dc20e8de5007e002c71c801b000a127c014806f0e321ef49c98e631ce607b42b184df162a064c4f4914701a500a60288000804300147958000802b000400280151cde008470380a91b7e379473a8883002635b400d910d0e1e1cf4a448e671ce6240c15a40218042000200ac001002a381c010d0df1ce5005600d80131ada39d46f2803f01e201bc387873d0e26139c4418001001638e400287b51c4a39cc26f806d15d9004e0008013004210740058e3900a6019406c8015003e39cc58a855b005246ec226908f0b6e043495084bc805300040058e3903da3e3a009cde51cd2012c00f8e6d0832005473784a1004239c429484350f2e1ce40058e39003600a44da8c7302f612ec703811100264322014c53d004300540058e39003e379400d8005031242847d18dbf18ca12ec2bf802f132206ec0e0812f1c4a27240f386d1076500568528001801638e40008021002a017c0bd8f27261d00566b68de5007e005400f8e6d1cd6006ca5140218042002c71c81bb005e36fc7378001005203c47da8d6c8053007c73680151cd624143d287190042002c71c81bb005e36fc0448e6f000207a46f2801b000a2bf46b6817b007a00a425092911cd100a60058e390002006c6f2801f1cda005473589050f4a1c6457e8d6d02f600840dd802f1b7e3fac3dc81cd1c4a044c73781e90996021c2778e730076155473a807b1ce1008600a80011cd6002c71c801f1cda379400d80211cde3cdc6b6803f01e20122010c015001638e400081e9003e39b4735841b1bca006c0028f37043235b40bf803f1ce200a46df89050a4620f43d087931cd21f544598529093e04d42c54015801638e400081e90a7e39cc00a8bcd1cdd005673580211ce200040058e39002a3cdc6b68de5007e07a429f801f1cda132c00d80f1005601bc2ba87111f7600b40b091ed021e38940e18132805b39ac0108e710002002c71c80151e6e35b400f8e6d0036379401f80f100de1c3c3cd936f0c221c4438e87a7099600ac2bd8e730a7e011c734800503d2086420d814b005a36fc3f6849f11ee11fc2ce865d06f900b60058e39000207a4735801f1cda379436e84a31c4a4e6447b402b801638e400f8e6d1bca006c01f80f1025201bc73487190f7a13b424f84a30fda36fa010c53f001638e400081e904e605fc01640158a7e002c71c800103d200541398059023e00aa00ac0151ada06ec29f8e73008a002c71c800103d239ac0108bcd1b7e39bc02b80471cd1011673980151ada14fc0228001023e379401f81bb001638e40f4801f1cda39ac20d8061010e006c0108dbf011207345e68e251cde044c078804700de39a438784210dee086c01c4045847a39c2015c5b3005500860058e39000207a45e6802e802b14fc0058e39000207a4002817b259e056a000ce6b1c0e000400a853f0a8239c400580b11c710056703801f1cda39ac00a890480330f2459a40159bca002c71c801b0f423d34a4481f48003381c735801f1cda379400d8d6d007e000400a8904800300646b680010a7e39cc0058e3903da379401f801f1cda39ac20d84cb0036008473780f100de1c3c38c879b0f4e1ef49b788f708fe011427740219cd6002c71c801f1cda006c6fb80210b3a12dc47b8dbf0f561c4c88640199bca35b401f80011c0e007c7368e6b0996002c71c801b1cd20064739853f008e39bc6fb859d11ee1eac3898072808f002c71c81ed003e39b4265801b206603c4387871922821e9c3de88d7268e486c022c6810b3a309473b4021800a2a8200cc04b21f200563d087a51e9a1c645488b8e8003381c00082af1cdd000624f8de50222007c7368e6b083601840058e39010e006c00284a3094236fc73480571e2a1f5c71281e1002a03c407b8d6d1cc6428417a82f91ce2398472485410002087c00c401583c239ac0058e39003e39b400a874109520c1473981ed1226138c73b830d0626398c17a8e60802b07846f2801f1cda39ac265800b1c72006c5c785411ce242846b6803f0189004e0dd8af48017007c7368de51ce60084738800b099639ac0098d6d007e21b4387873d002a39a486f841d1c0e019485440159ce6008400f8e6d0016131473784cd1cee39c46f280131ada00fc43687150eb61c443c9870f200e02fc26180050a52)))) (q (q (ReplayFast.packedGroup 6 0x64227825d09ea2ebc1818007008a0734505802d15560e5200cc0010032144429d844902d1001619f91db0a2214dca128f35014a00640458005007206a40909413014a001493c8215081e007416f941f01be08e200ec0010596284c3f94019811614440d38019284a02948ed813b0822001200cc01d112a006200ec1a70116144400e809f00b200e412a82cd00b6101c17e401d867e069c045867d06050066288853b089e016400e9491074100168168302800300d40028001075a00c2000c01904b60a0400086e30086055401f84ac8087010c000849b1949010e288800123f600d455740199f02144429d801900860a041d682b28033006493040598a5e14ea00cd2650086000494686250a221ff40028019194a016414986e3054e0e7a02cc51112c20c0a00cc6e302aa0ee400c83a6808700d400080050dc6144402182ed251a17cc92c823305fa10342038122808700d400080050dc614449468aa50a7500fe20183a6806b0eb42888035089214ea01ac001251a179412e926513aa05548d2800500ba09742f3829305f90006986800106be0d7436280050dc6144401a803f011200e413c841d10ce3e8c19f83ad08260f14876838f07ea0bf4981839b056900fe8cf835d06b600040eb8573000a3d7c11d825d06b60d4c22f835b06a601a412f8f1b145900d61ae835b000a119a000c00506b60d740008467261900c601b865b143100060008aa70822497a000c35b000a3e04208800105da27d41a382c68003102420880311f02105420781fb06b6001428881bb042a14ec29b82ed19ee1fe4000839d274e0bf417f87d70e860a2c01b8358800301f419184f50ae6074c0dd835f06ba0d6c1bb853f05c204dc1c985550002010c031805f006a0fcc175864d00b2282c4dd80f102f2018432d803f01c2184490784c31d5638ac57d8e8680c303c40008305065e1a5c30882750ed6400c3d28779103a0ccc74a405986ee3a2c71787651d5900d617b8242804f023c1b54005800a096c00285110afe5094013835b070a007600e809f0422524c51d83010d950016013835f06ba0d6c3628511000a499401c930d172a107433a867b10ce0b2c02280351476209403182f500be074402c840f0a120ab202fc35f06b60af44918f9c806b009c1ae835f000a499401c930d083a219c3628b950cea0bb401a40459f462a1403e4035808a4f54529915a800b009c36294e50a2214ec01386c506ba0d7c5ca806100720d6c02f8065006a19d49b383810a2214dc2aa85ed0e860012032c5110a7601940ea406180be009c1af835d06b61b14288934f00c214ec0318065972a0bdc33d4061804e0d741af80390a2201842b992b5083a49ea030c02706ba0d7c1ad86c50afe01841c88383261a2e5433a867b05e619fc20981fb08be0d0c51386cd23ad0186013835d06be00e437185110ff215c202fc02706be0d74288808b0072017c0f98923083a14ea02fc02706ba0d7c1ad86c503623e7411181eb0b5a19ec17b83c7042a075a013c6e30a22009c0a880d51482163c5bb402794264a342f1805f004e05541d6833f27aa46947d1865b0561009e0aa86e3053e0eb4256828b006e009c70c8d8302ce00b202fd28d0bde017c19f925f0cf9017e371851124ca04e44b093d480bb101c270405b876a009202cc1ed0205015e5b2826124e100be03486e8805b00b44e28057138200bc02483d7005626a202bc02d138a19741ee83d712fe26a40178049138e17640c28517007708ec01d402f938a0f744bf8241005e25aa029c009045d00d62898034809f0ebc320404d8bc62aca021c8a7069100d601a848e8083002419c4017912a0122009c0510092014c009804f00a6016400b94130049005e0278017008200ec217404199b6015c1ad8ce904ba098c12886050c06195c11283f90082036200bc35b009e33a4003824104c60944302860319e6195c11283f90332013406c40138092014402c80530026005c021804f809e18ea021c04900b6010c128805c80870d6c67480432952069c1aa826300bb001c217405b8092013e12e803a80870d6c67486590c2e0364012825d0482183402086bd049901066698ccd19060e2c657401780b2014c1ad80170c164ebc131825119d233cc53a819901b2010c0208657009b1a5c30b804d00d20eb4772404d99b6057465740438dc20a041bd4041a75e18ea00bc05d0c1d004e024805100b2016c2f0849f00a6185c34b805d0c1e017c0098297052a361475f8e5901de013403887110f2610dc20b84191d8e470c76840138092178400b80410556004c72c847b0dfe37440448fa3009e0962020cd6b1b0e35c423d804d0ec61e4c21b84170832362c8e18d8c802f03bc00b8e791c96013403887110f2610dc20b84191cf6470c73e40178612010472d8043002e4522020c041172211ea02fc3ad0d7a3a84148837e80bb016435e805304ba2b8202dc049093e18343038659053a0a8414582a30c2e1a5c0008d851d423afc02191490612005e38787111f921e4c1378017086d0166004805280af19fca69814480a7197ca1c836704821a62028c04900a2127c5f8800704ba014a028cbdf00a2504c029c1a5153901461ef8a34809701a480a4049998a331c366800f00922fa403486e9104e3c3c2bf8b6129ae330400483b680930ddc09f8cc4808f) (ReplayFast.packedGroup 6 0x1e1c03f80870102008c46a895312ae1b4c01988ed05a200c401383e3062e02944a1916f123d009e37893c3004d00ce0418085078500c6437857f07be22e2013c67f28f6243a011c57f11560034414801f0f62021c04083d70046504c01f8895129245bc490402387be21aa00fc011030a20143d880870102021433489570afe232c4a8916f124e504c1ef8876801b20a40068805010a021c334857f11460f74465400d801a22442bf8648801b00440c2800d111a20a43ec8083010e007c2d18886803f209c78788290f62007c44291771111007e00884930cfe4b94451400d87ba15fc41487d90f62020c043808107c20f6443188a516be45bc45782e90b4622da001c011003e00744148805003e45d43ec8083010e00c4001800d001252bc49e9165125a001449a400d9052007c1d4880522ea004403487d90f6201fc04180870102008c00683d7004e001447c88e91862169c8b788eb002a2392013c3d700221f643d88083010e0204473916511d630c48b78581004e2392006c829100a007c8ba83a900460044034800d010e020c3ec88b122ca22dc3d8801101022d7c8b78581115e009e8da80a5091a10c425f400d90520ea40088069104e3c3c41787070fb21ec404180870102001446588b516be169c8b793ef116e22bc01e890e800720a400f880522ea0ea402083ad1052007c402917500620ea40088083001a00b40018039006600d417a82f70086009c09540438106021c71691371c2100d604180851c4e44dc7044027805a000c25984b5013a028c01c807f006a214c55c89d913b60b2c3398487004e26140a940398022021c0428de71bda0bd417b8853025612cc1444033826e059c019818d1f46358a019cfa31a1d000e0418081000636e489b8db502ce05946a68dbd02024b3c6b7400d9052007c402917500620ea41bb882f0e0e02bc00680b7017202040b18039226e00cc6da81410e8a1dec19f83331b8500ce19f8039002201a40438085041e06d40d885210066011c02286a71d2e3a149768042808f021c04291bf01fe3a2401185b1059613540674033836200cc0da8521236e00440348087010a011c7448ecf1da20bdc31093e3025619bc3fb4047836206d429091b7226e0044034808525da010c7478e910c42294ca6382dc8087004417b8853008501160088087010a1aac7458ec90cfe0bdc97680438256273c01140398106021c04080851c5a389c6dc8853007101060048872807338d417a91bf1c521a9c7174035859e0b34011403180222244015887d07ae0ea443c401f8afe20a40188035008e20a4018803900120f74448894900121f643d8807f0106021c040916f0b46248400f893c80730f5c01c403fa82623948bb8c308073019c4774035900a0044042809b23061db448740318afe22e41eb88ed0012254c4ab8011010e02149d4804a8047272c47740118062021c0418023127e00e449791650fbe21144b1803510ba010447a8011126e013c46d86d90dde19fc7c183e3007e45ec4ac91e312b900464a78023008223d40438083127e00e449791650fb21f943ed87cd0a0a00d442e80af002202ec05b857502ba1b5c3df85cf0a8e4bfc5d188c707be080c3ac8feb0e821174416861915f101061eb80308073258c011803510ba0524463893f0106021c2d183d711ea1f7c42287dd101202147c0893712ba05741ee93ef0cd219fc44e890f10aa256201ac94f004624fc04180870afe231c01a81fb03fe21d42d187dd0f6625748bb83dd124a476c44e40358046253c49f857f118e00e44978087006a1bd449b4039825a160c7c240358afe231c1ef8875000a00fa011c57f118e008c0208959006a21d44a78963004a52bc46d86d912ba06ac4b18083010e0204042868300724f2c49283e3014a0c541e888531b7501062bf88c7006a21d403f8041150e06ac1ee889d05a20ec48cc884700aa2c9a020c57f0046231a01fc3dd113900e60438081010a1ebc8b7403587be00c62bf88c680470f5c47a401d803a00c40118185009620a43f883dd05c204ac11d857f00ae00ac35a40238afe00c40c2804b10521fc4034802307c200d401c91b113ca09aa01cc185009620a43f883dd00d21b341714035830a0f74018804b104e3c3c17086b500824b9400483bc806306141ee82e1018e0f641d48b408047008c1f082e1030a15fc1ee8b5f07b200c4063882b0a922d1a018ca250a92288a00ec57f030a0f84170801d018e51fa00ec57f0039008e2bf818505c2008c35a804f075a014a011c18505c2031c34c401d85c21dca009c01316d1001600281d5014a00040118195004600140e8820d003a1b7c0ea8099014a3e042888537090a14ec01a800100b24cd43fc81590bf62a84016813f14160a32011c005081e074200ec00503a2103c00281d5014a00040ca8031000a3e040e880010822103c43d800503aa02940e8840f0a2214ec242804d00020bdc33d81950f4500660a28cda800b144429d80050846110417680230afe14dc7c08001003a0064a5888bb18b20f2c9304019800a0bb4288853b088210c40008018806b428403e80f903ad0076288853b000a108c20e844105da008c2bf84310a6e000400c8f81175e52c42fd81f3117631640d5900b10950066024800f027e336c0a28a0b044e3332002c5110a763e040008005067e)) (q (ReplayFast.packedGroup 5 0x30dc56594af06b632ac10e80d9000a013c6478f990059004e001857f04c2012422a8013196e2d941ef8a55282633540078c7f202a13ac41887eb0b9a1fa47b540138afe004c00c8a5b07be2daa00cc003001e09844a54013800615fc22a800d84820122001c57f16d2084c00781871876004c0248cdb001a334c01285d9000600a49ab833f24f20ae41188fb117e1000e0c38c3b001a0094669801319b6003c6419481195e000c9bb9223085100360098cdb0092061c61d800f0afe2da448d842f05a20ec4449823b001a13746664013830e30ec2bf8b690026334c44a842e8027061c61d865d004a504c00c8013030e30ec32e8025001e000c9c093830442336a00cc1871876003c4048843002652bc5f88f7519b5004e641800f195e520466d4003800616ec2de80130356008444580ce8007000c363801303561c14010888b036e0742001cc010afe2da400981ab2332000c2d940138afe2332001c50119b6003c0018519006600c4a0982128007334c0078cdb0d06140406c86d70dde20fc0018c3b0696207c2ed85d9199a0434024400399b6334c007868301b21b5c37788410a020d9c00185f5021a33342ed8af90025000e66d8cd3001e1a0c06c86d70dde20fc40288410d8e1b0c35f85010092000c2ec854f15f20ae45f883cd0502503419285aa8007336c36b8049001e245c6668019006e4fbc2eb861d107e210442184590fe2207c3fd8af90e0e4e3c1a6834f0c3e1ab41228309000500ce007804919b614440198ccd0daa102c1ee84e70862093c56783df25c22962019c5190ab615743638cdb123600d427180330072197c21786c70d860a1a01cd3cd0d3a4e7c19583cd28fa05a201ac5190d861404024800f289250ec32683dd05022b3c0b4885507be334c018802914b100ce66d800f00922b6c36380330a7e14442ae855b049e112c205900b1e5e282c25781d903e63bac71b8e1f1dda058c26587c6806730946008252806332bc546928119a500be0288b2e804f2d7c00ed50d0b9900060008069202a0aec3764001804e00040349015003a00bc01380010bc252942bf8698805f01a401786cf202a333a013c0690dda40544a2401d809200745684003a666000c37d402391c230c200fcc2906ae30aa008d50d16cd00361688388800700340088003003e25540c2804b12bd007e00680110006007c80a895e803f15fc461801114da097444b400d8022000c006802f027e0044001800d0dd2194c487857f11560434440400d80221b34006857f1195003600886cd0da6237c1eb80110d9e243c11880110d9a23e2001c00f000620a4006801f002206144138f0f0f62) (q (ReplayFast.packedGroup 4 0x2b0c00e8f8912562c1c00d84e709d60f8c55f8379157900760018ac50af62ba42c380d91f0200b2003c019002615fc00186990056012417481ab08ca001a004c0190afe1a640098003001e00845af814f1f1220c43f5800905d20072004c021003215fc34c8013000600ac024814f1f1220c43f588271e1e178c5af800f299a00240178b5d1f06140c00d83e3004e139c1bc8b58804315fc00c801300062dac0e483dd0056005c56840198afe000c0098a0f046e0b44015872b0091004e2bf80210032004c5b283df14a9004e001857f0042006411b8013030a477415c8001105220142a7800e8043000c0098185000220a43f8857f04c22dac66a81c907ba49c401d8ad08033000c0098185000220a440287f104c200642ec928924e210c411d8031004213fc01240218042000c2bf8013030a0004414880500320984366882f0e0e00a2018c0210026000c0c2800110521fc413080190d9a20bc38388050afe1a644ca802996ae446400740218026000c0c2800110521fc41308019251210c493885d90d9a20142bf83d706d2207c28080210d32265429d801e8043004c00c800307ba061400088271e1e20a4402835b238e00841188ac88043000c0098185000220a400c87f104c200ec938401980061b340098185000215fc5b283d707ba) (ReplayFast.packedGroup 3 0x380030032003400280210026003c2bf8003030a00aca0380010012520c0a74009905e1c1c41487d90f82000c32a8005000e0064009800907ae007c6158c35001600f46174009905e1c1c0018655000a001c2bf80210d9a00640098b5916c6216c2f48b57003600f45ae4005800e006400280d90afe000c01086cd0026005c4568b5f029e2cac004892b077e0f9c3e18b2f16ba01a400a8010802f0064009800307ae0024618802b002d002600c800501b2000c01086cd002615ec13f8b2b125619fc1f1875d22f607ec8ed8022800f15fc00180210d9a0064009869900560124a6685e3001e00241ee8ac5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35290 : (runProg 6 (evenMask 217) (s35290,get4 s35290 0) p35290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h47 h64 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s35290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R Z4895 u120 120),Z776,Z776⟩,⟨(R u96 Z1638 96),Z5467,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2589,(R Z7192 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4207 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5055 u120 120) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,(R (R (R Z5660 u36 36) u100 100) u120 120),Z1897,Z1897⟩,⟨Z2826,(R Z7627 u47 47),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4474 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5287,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,(R (R Z5771 u112 112) u120 120),Z2083,Z2083⟩,⟨Z3323,Z7851,Z3323,Z3323⟩⟩,⟨⟨Z580,Z4774,Z580,Z580⟩,⟨Z1369,(R Z5375 u112 112),Z1369,Z1369⟩,⟨Z2254,(R (R Z6845 u28 28) u47 47),Z2254,Z2254⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4941,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z5502 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,(R Z7287 u47 47),Z2640,Z2640⟩⟩,⟨⟨Z291,(R Z4250 u127 127),Z291,Z291⟩,⟨(R u84 Z1011 84),Z5212,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1925,(R (R (R Z5678 u36 36) u100 100) u124 124),Z1925,Z1925⟩,⟨(R Z2877 u127 127),(R Z7696 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4539,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R Z5307 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3376⟩,⟨⟨Z625,(R Z4796 u120 120),Z625,Z625⟩,⟨Z1390,Z5392,Z1390,Z1390⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z6891 u28 28) u74 74),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z4975,Z882,Z882⟩,⟨Z1746,Z5534,Z1746,Z1746⟩,⟨Z2660,(R (R Z7450 u28 28) u47 47),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z316 7),(R Z4302 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R (R Z5249 u36 36) u100 100),Z1046,Z1046⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5694 u36 36) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7750 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,(R Z4646 u127 127),Z514,Z514⟩,⟨(R u84 Z1220 84),(R (R Z5328 u36 36) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2198,(R (R Z5866 u120 120) u124 124),Z2198,Z2198⟩,Z3425⟩,⟨⟨Z657,(R (R Z4845 u36 36) u100 100),Z657,Z657⟩,⟨Z1461,Z5408,Z1461,Z1461⟩,⟨(R Z2449 u112 112),(R Z6972 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),Z5006,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1790 u36 36),(R Z5563 u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2735,(R Z7568 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4374 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,Z5269,Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z5714 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R (R Z7766 u28 28) u47 47),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z545,(R (R Z4730 u124 124) u127 127),Z545,Z545⟩,⟨(R u121 Z1279 121),(R (R Z5357 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6762,Z2232,Z2232⟩,Z3498⟩,⟨⟨(R u7 Z716 7),(R Z4867 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5444 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2535 121),(R Z7077 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u32 32),(R (R Z4903 u124 124) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5478 u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7228 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4227 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),Z5197,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,(R (R (R Z5665 u36 36) u100 100) u112 112),Z1902,Z1902⟩,⟨Z2833,(R Z7646 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4490 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R Z5291 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),(R Z5780 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3337⟩,⟨⟨Z590,(R Z4782 u124 124),Z590,Z590⟩,⟨Z1375,(R Z5379 u120 120),Z1375,Z1375⟩,⟨(R Z2264 u36 36),(R Z6866 u47 47),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4946,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R (R Z5521 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z7343 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z295,(R (R Z4266 u36 36) u100 100),Z295,Z295⟩,⟨(R u84 Z1015 84),(R Z5221 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5682 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2897,Z7729,Z2897,Z2897⟩⟩,⟨⟨Z452,Z4554,Z452,Z452⟩,⟨(R u71 Z1172 71),(R (R Z5311 u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R Z5831 u127 127),Z2151,Z2151⟩,Z3384⟩,⟨⟨Z632,(R (R Z4814 u36 36) u100 100),Z632,Z632⟩,⟨(R u96 Z1421 96),(R Z5396 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2332,(R Z6895 u74 74),Z2332,Z2332⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3981,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R Z4991 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,Z5542,Z1758,Z1758⟩,⟨Z2664,(R Z7491 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),(R Z4309 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,(R (R Z5253 u36 36) u100 100),Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R (R Z5698 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7754 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z519,(R Z4659 u112 112),Z519,Z519⟩,⟨(R u57 Z1239 57),(R Z5333 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u47 47),(R (R (R Z5872 u120 120) u124 124) u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3437⟩,⟨⟨(R u30 Z664 30),Z4849,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1487,(R Z5413 u124 124),Z1487,Z1487⟩,⟨(R Z2453 u127 127),(R Z6996 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4074 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,(R Z5011 u127 127),Z915,Z915⟩,⟨(R Z1813 u100 100),(R (R Z5571 u112 112) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7589 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4387,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1081 30),Z5273,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2038,(R Z5740 u120 120),Z2038,Z2038⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7793,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z550,Z4737,Z550,Z550⟩,⟨(R u30 Z1293 30),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2237,Z6789,Z2237,Z2237⟩,Z3505⟩,⟨⟨(R u71 Z736 71),Z4877,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1571,(R (R Z5448 u36 36) u100 100),Z1571,Z1571⟩,⟨(R u121 Z2544 121),(R (R Z7118 u28 28) u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z795,Z4926,Z795,Z795⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5484,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2613,(R Z7251 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z247,Z4239,Z247,Z247⟩,⟨(R u84 Z1003 84),Z5202,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1911,(R (R (R Z5669 u36 36) u100 100) u120 120),Z1911,Z1911⟩,⟨Z2848,(R Z7651 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4497 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R (R Z5296 u112 112) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R (R Z5787 u120 120) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3352⟩,⟨⟨(R Z595 u74 74),Z4788,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1379,(R Z5383 u112 112),Z1379,Z1379⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6880,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4950 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R (R Z5525 u36 36) u100 100) u112 112),Z1712,Z1712⟩,⟨Z2649,(R Z7358 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z304 7),Z4275,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1019 84),(R Z5228 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1951,(R (R (R Z5686 u36 36) u100 100) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2939 57),(R (R Z7738 u28 28) u47 47),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z461,(R Z4594 u112 112),Z461,Z461⟩,⟨Z1182,Z5316,Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5840 u112 112) u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3390⟩,⟨⟨Z646,(R Z4823 u120 120),Z646,Z646⟩,⟨(R u84 Z1428 84),(R (R Z5400 u112 112) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6899 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4002 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R (R Z4996 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1762 u100 100),(R Z5548 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,(R Z7526 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),Z4334,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1058,(R (R (R Z5257 u36 36) u100 100) u127 127),Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R (R (R Z5702 u36 36) u100 100) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z7758 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,(R (R Z4671 u112 112) u127 127),Z529,Z529⟩,⟨(R u57 Z1248 57),(R Z5337 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R (R Z6738 u28 28) u74 74),Z2220,Z2220⟩,Z3446⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z4858 u127 127),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5417 u124 124) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7000 u28 28),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4105,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R Z5018 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1817,(R (R Z5585 u120 120) u127 127),Z1817,Z1817⟩,⟨Z2761,(R Z7593 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),Z4408,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1090 30),Z5277,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2055 u36 36),(R Z5746 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7812 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4746,Z557,Z557⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5366 u112 112),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2241,Z6817,Z2241,Z2241⟩,Z3521⟩,⟨⟨(R u71 Z745 71),(R Z4882 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1581 96),(R (R (R Z5452 u36 36) u100 100) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2551 121),(R (R Z7133 u28 28) u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u112 112),(R Z4934 u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u1 Z1666 1),(R (R Z5491 u112 112) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R Z7255 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z287,(R Z4244 u120 120),Z287,Z287⟩,⟨(R u84 Z1007 84),(R Z5207 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1921,(R (R Z5674 u36 36) u100 100),Z1921,Z1921⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7692 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4506 u36 36) u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5301 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R Z5806 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3359⟩,⟨⟨Z599,(R Z4792 u112 112),Z599,Z599⟩,⟨Z1386,(R Z5388 u124 124),Z1386,Z1386⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6887 u74 74),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z4968,Z859,Z859⟩,⟨(R Z1736 u36 36),(R (R (R Z5529 u36 36) u100 100) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2656,(R Z7413 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),Z4291,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,(R Z5233 u124 124),Z1023,Z1023⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R (R Z5690 u36 36) u100 100) u112 112) u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7743 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z497,(R Z4618 u127 127),Z497,Z497⟩,⟨(R (R Z1207 u20 20) u32 32),Z5323,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z5858 u124 124),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,Z3417⟩,⟨⟨Z651,(R (R Z4841 u36 36) u100 100),Z651,Z651⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5404,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R Z2347 u125 125),(R Z6922 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5000 u36 36) u100 100) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1779,(R Z5558 u127 127),Z1779,Z1779⟩,⟨(R u84 Z2696 84),(R Z7530 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4362 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1070,(R Z5265 u120 120),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R (R (R (R Z5706 u36 36) u100 100) u120 120) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),(R Z7762 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z540,(R Z4715 u124 124),Z540,Z540⟩,⟨(R u121 Z1271 121),(R (R Z5353 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,(R Z6754 u28 28),Z2225,Z2225⟩,Z3471⟩,⟨⟨Z705,Z4863,Z705,Z705⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5427,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2512 57),(R Z7048 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4191,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z944 84),Z5043,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1879,(R (R (R Z5656 u36 36) u100 100) u112 112),Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),Z7611,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4419 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R Z5283 u124 124),Z1114,Z1114⟩,⟨(R (R Z2079 u100 100) u120 120),Z5756,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3318,(R Z7846 u47 47),Z3318,Z3318⟩⟩,⟨⟨(R Z569 u28 28),(R Z4750 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1358,(R Z5370 u120 120),Z1358,Z1358⟩,⟨Z2246,(R Z6839 u28 28),Z2246,Z2246⟩,Z3547⟩,⟨⟨(R u71 Z751 71),Z4889,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z5460,Z1590,Z1590⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7158 u74 74),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u32 32),(R Z4898 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5470 u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2596,Z7197,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4208 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z5193,Z969,Z969⟩,⟨Z1898,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1898,Z1898⟩,⟨Z2827,Z7629,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4478 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5288,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z5777 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326⟩,⟨⟨Z581,Z4776,Z581,Z581⟩,⟨Z1370,Z5376,Z1370,Z1370⟩,⟨Z2255,(R Z6846 u28 28),Z2255,Z2255⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4942,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z5503 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z7289,Z2642,Z2642⟩⟩,⟨⟨Z292,(R Z4251 u127 127),Z292,Z292⟩,⟨(R u84 Z1012 84),Z5214,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1928,(R (R (R Z5679 u36 36) u100 100) u127 127),Z1928,Z1928⟩,⟨Z2884,Z7714,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z431 65),(R Z4546 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),(R Z5308 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,(R Z5826 u124 124),Z2131,Z2131⟩,Z3378⟩,⟨⟨Z628,(R Z4797 u124 124),Z628,Z628⟩,⟨Z1391,Z5393,Z1391,Z1391⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6892 u74 74),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R Z4976 u120 120),Z883,Z883⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨Z2661,(R Z7451 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z317 7),(R Z4303 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,(R (R Z5250 u36 36) u100 100),Z1047,Z1047⟩,⟨Z1977,(R (R (R Z5695 u36 36) u100 100) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z7751 u28 28) u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z515,(R Z4651 u112 112),Z515,Z515⟩,⟨(R u96 Z1222 96),Z5329,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2204,(R (R Z5868 u124 124) u127 127),Z2204,Z2204⟩,Z3427⟩,⟨⟨(R u30 Z658 30),(R (R (R Z4846 u36 36) u100 100) u120 120),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1473 u61 61),(R Z5409 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6982 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),Z5007,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1791,(R Z5564 u124 124),Z1791,Z1791⟩,⟨Z2738,(R Z7578 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z334,(R (R Z4376 u36 36) u100 100),Z334,Z334⟩,⟨Z1077,(R Z5270 u112 112),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5728,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),(R (R Z7767 u28 28) u47 47),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z546,(R (R Z4731 u124 124) u127 127),Z546,Z546⟩,⟨(R u121 Z1280 121),(R (R Z5358 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z6769 u28 28),Z2233,Z2233⟩,Z3500⟩,⟨⟨(R u7 Z719 7),(R Z4869 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R (R Z5445 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R Z7078 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z784 u32 32),Z4921,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1649 96),(R Z5480 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2610 u122 122),(R Z7238 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4230,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1000 84),Z5198,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1903,(R (R Z5666 u36 36) u100 100),Z1903,Z1903⟩,⟨Z2836,(R Z7647 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4492 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z5292 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),(R Z5782 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3339⟩,⟨⟨Z592,(R Z4783 u127 127),Z592,Z592⟩,⟨Z1376,(R Z5380 u124 124),Z1376,Z1376⟩,⟨(R Z2266 u36 36),Z6868,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4947,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R (R Z5522 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z7355 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z296,(R (R Z4267 u36 36) u100 100),Z296,Z296⟩,⟨(R u84 Z1016 84),(R (R Z5223 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5683 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7734 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z453,(R Z4562 u112 112),Z453,Z453⟩,⟨(R u71 Z1174 71),(R (R Z5312 u124 124) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5834 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z635,Z4815,Z635,Z635⟩,⟨(R u84 Z1422 84),(R Z5397 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,(R Z6896 u74 74),Z2334,Z2334⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R Z4992 u36 36) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5544 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2665,Z7500,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R Z4311 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1053,(R (R Z5254 u36 36) u100 100),Z1053,Z1053⟩,⟨(R u7 Z1990 7),(R (R (R Z5699 u36 36) u100 100) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z7755 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z522,(R (R Z4662 u112 112) u120 120),Z522,Z522⟩,⟨(R u57 Z1242 57),Z5334,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2214 u47 47),(R Z6713 u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3441⟩,⟨⟨(R u30 Z669 30),(R Z4852 u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1490,(R Z5414 u127 127),Z1490,Z1490⟩,⟨Z2472,(R Z6997 u28 28),Z2472,Z2472⟩,Z3718⟩⟩,⟨⟨⟨Z141,(R (R Z4075 u36 36) u100 100),Z141,Z141⟩,⟨Z917,Z5015,Z917,Z917⟩,⟨(R Z1814 u100 100),(R Z5574 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7590 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4391,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5274 u120 120),Z1082,Z1082⟩,⟨Z2044,(R Z5741 u124 124),Z2044,Z2044⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7798,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4739 u36 36) u100 100),Z551,Z551⟩,⟨(R u30 Z1305 30),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2238,Z6805,Z2238,Z2238⟩,Z3506⟩,⟨⟨(R u71 Z739 71),Z4878,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1572,(R (R Z5449 u36 36) u100 100),Z1572,Z1572⟩,⟨(R u121 Z2547 121),(R (R Z7128 u28 28) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z796 96),Z4927,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5485 u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2619,(R Z7252 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z268,(R Z4241 u120 120),Z268,Z268⟩,⟨(R u84 Z1004 84),Z5203,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1914,Z1914⟩,⟨Z2863,(R Z7686 u47 47),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4502 u36 36) u100 100) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z5298,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5796 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R Z596 u74 74),Z4789,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1381,Z5384,Z1381,Z1381⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z6884 u74 74),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z4951 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R (R Z5526 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2651,(R Z7360 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z4278,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1020 84),Z5230,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1954,(R (R (R Z5687 u36 36) u100 100) u112 112),Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R Z7739 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,Z4602,Z462,Z462⟩,⟨(R (R Z1203 u20 20) u32 32),Z5318,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2164,(R (R Z5842 u112 112) u127 127),Z2164,Z2164⟩,Z3412⟩,⟨⟨Z647,(R (R Z4838 u36 36) u100 100),Z647,Z647⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5401 u112 112) u124 124),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6900 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4003 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,(R (R Z4997 u36 36) u100 100),Z895,Z895⟩,⟨Z1763,(R Z5552 u112 112),Z1763,Z1763⟩,⟨Z2671,(R Z7527 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),(R Z4342 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1060,Z5258,Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R (R (R Z5703 u36 36) u100 100) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R Z7759 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z531,Z4679,Z531,Z531⟩,⟨(R u121 Z1265 121),(R Z5338 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,(R Z6743 u74 74),Z2221,Z2221⟩,Z3447⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4859,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5419 u36 36) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7031 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4107,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R Z5019 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,(R (R Z5653 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2764,(R (R Z7594 u28 28) u47 47),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),(R Z4412 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5279,Z1103,Z1103⟩,⟨(R Z2056 u36 36),(R (R Z5750 u120 120) u124 124),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7827 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z559,Z4747,Z559,Z559⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5367,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2242,(R Z6819 u28 28),Z2242,Z2242⟩,Z3524⟩,⟨⟨(R u71 Z746 71),(R Z4884 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1582 96),(R (R (R Z5453 u36 36) u100 100) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2556,(R (R Z7135 u28 28) u74 74),Z2556,Z2556⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R Z4935 u124 124),Z811,Z811⟩,⟨(R u1 Z1672 1),(R (R Z5493 u112 112) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z7256 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z288,(R Z4246 u124 124),Z288,Z288⟩,⟨(R u84 Z1008 84),Z5208,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1922,(R (R Z5675 u36 36) u100 100),Z1922,Z1922⟩,⟨(R Z2874 u120 120),(R Z7693 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4508 u36 36) u100 100) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R Z5302 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z5810 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372⟩,⟨⟨Z609,Z4793,Z609,Z609⟩,⟨Z1387,(R Z5389 u127 127),Z1387,Z1387⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z6888 u74 74),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z864,(R Z4972 u112 112),Z864,Z864⟩,⟨(R Z1738 u36 36),(R (R (R Z5530 u36 36) u100 100) u124 124),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2657,Z7418,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z310 7),Z4297,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1032,(R Z5234 u127 127),Z1032,Z1032⟩,⟨(R Z1973 u118 118),(R (R (R (R Z5691 u36 36) u100 100) u112 112) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7744 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z499,(R Z4622 u112 112),Z499,Z499⟩,⟨(R u96 Z1210 96),(R Z5324 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R Z5860 u120 120) u124 124),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,Z3420⟩,⟨⟨Z652,(R (R (R Z4842 u36 36) u100 100) u112 112),Z652,Z652⟩,⟨Z1447,(R Z5405 u120 120),Z1447,Z1447⟩,⟨Z2438,Z6931,Z2438,Z2438⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4034,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1787 u36 36),(R Z5559 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7545,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4363 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1072,(R Z5266 u124 124),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R (R (R (R Z5707 u36 36) u100 100) u124 124) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R (R Z7763 u28 28) u47 47),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z541,(R (R Z4722 u120 120) u124 124),Z541,Z541⟩,⟨(R u121 Z1274 121),(R (R Z5354 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6759,Z2226,Z2226⟩,Z3472⟩,⟨⟨(R u7 Z707 7),Z4864,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5428 u120 120),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2518 57),(R Z7049 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4192,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z945 84),(R Z5044 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1885,(R (R Z5657 u36 36) u100 100),Z1885,Z1885⟩,⟨(R (R Z2770 u118 118) u125 125),Z7617,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4420 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),(R Z5284 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5758 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3319,(R Z7847 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z577,Z4768,Z577,Z577⟩,⟨(R Z1363 u28 28),(R Z5371 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R Z6841 u28 28),Z2248,Z2248⟩,Z3550⟩,⟨⟨Z758,(R Z4891 u120 120),Z758,Z758⟩,⟨Z1591,(R Z5461 u120 120),Z1591,Z1591⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7163 u74 74),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R (R Z4901 u120 120) u124 124),Z780,Z780⟩,⟨(R u96 Z1640 96),(R Z5472 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2602,Z7198,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),Z5194,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,(R (R (R Z5662 u36 36) u100 100) u127 127),Z1899,Z1899⟩,⟨Z2830,(R Z7633 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4482 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,(R Z5289 u120 120),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z5778 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3328⟩,⟨⟨Z582,Z4778,Z582,Z582⟩,⟨Z1372,Z5377,Z1372,Z1372⟩,⟨Z2258,(R Z6847 u28 28),Z2258,Z2258⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z4943,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R Z5505 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,(R Z7322 u28 28),Z2643,Z2643⟩⟩,⟨⟨Z293,Z4259,Z293,Z293⟩,⟨(R u84 Z1013 84),(R Z5219 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R (R (R Z5680 u36 36) u100 100) u112 112),Z1931,Z1931⟩,⟨Z2885,Z7719,Z2885,Z2885⟩⟩,⟨⟨(R Z436 u74 74),(R Z4547 u124 124),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u71 Z1169 71),(R Z5309 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z5827 u127 127),Z2136,Z2136⟩,Z3380⟩,⟨⟨Z629,(R Z4798 u127 127),Z629,Z629⟩,⟨Z1392,(R Z5394 u120 120),Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6893 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R Z4977 u124 124),Z884,Z884⟩,⟨Z1756,Z5538,Z1756,Z1756⟩,⟨Z2662,(R Z7483 u47 47),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z318 71),(R Z4304 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R (R (R Z5251 u36 36) u100 100) u112 112),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R (R Z5696 u36 36) u100 100) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z7752 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z517,(R Z4654 u112 112),Z517,Z517⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5330,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2209,(R (R Z5869 u120 120) u124 124),Z2209,Z2209⟩,Z3428⟩,⟨⟨(R u30 Z660 30),(R (R (R Z4847 u36 36) u100 100) u124 124),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1484,(R Z5411 u127 127),Z1484,Z1484⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6993 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4065,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z5008,Z907,Z907⟩,⟨Z1805,(R Z5565 u127 127),Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),Z7587,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4379,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1078 30),Z5271,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2024,(R Z5729 u120 120),Z2024,Z2024⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z7768 u28 28),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z547,Z4734,Z547,Z547⟩,⟨Z1282,(R (R Z5359 u36 36) u100 100),Z1282,Z1282⟩,⟨Z2234,(R Z6783 u28 28),Z2234,Z2234⟩,Z3501⟩,⟨⟨(R u7 Z722 7),Z4871,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,(R (R Z5446 u36 36) u100 100),Z1564,Z1564⟩,⟨(R u121 Z2541 121),(R (R Z7097 u28 28) u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z787 96),Z4923,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5482,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7248 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4231,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),Z5199,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1905,(R (R Z5667 u36 36) u100 100),Z1905,Z1905⟩,⟨Z2839,(R Z7648 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z386,(R (R Z4494 u36 36) u100 100),Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z5294 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),(R Z5783 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3341⟩,⟨⟨(R Z593 u74 74),Z4785,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1377,(R Z5381 u127 127),Z1377,Z1377⟩,⟨(R Z2268 u36 36),Z6873,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z4948,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R (R Z5523 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z7356 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z297,(R (R Z4268 u36 36) u100 100),Z297,Z297⟩,⟨(R u84 Z1017 84),Z5224,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5684 u36 36) u100 100) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7736 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z456,Z4575,Z456,Z456⟩,⟨(R u71 Z1175 71),Z5313,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5836 u120 120) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z641,Z4816,Z641,Z641⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5398 u112 112),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2336,(R Z6897 u74 74),Z2336,Z2336⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),(R (R Z4993 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1760 u100 100),Z5545,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2666,(R Z7502 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4322 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R (R (R Z5255 u36 36) u100 100) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R (R (R Z5700 u36 36) u100 100) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R (R Z7756 u28 28) u47 47),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z525,(R (R Z4666 u112 112) u124 124),Z525,Z525⟩,⟨(R u57 Z1244 57),Z5335,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2216,(R Z6721 u28 28),Z2216,Z2216⟩,Z3443⟩,⟨⟨Z680,Z4854,Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5415 u120 120) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6998 u28 28) u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4086,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,Z5016,Z935,Z935⟩,⟨(R Z1815 u100 100),(R Z5578 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2757,(R Z7591 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z339 7),Z4399,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1087 30),(R Z5275 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2052 u36 36),(R Z5744 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7803,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z553,Z4740,Z553,Z553⟩,⟨(R (R Z1312 u28 28) u58 58),Z5363,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2239,(R Z6808 u28 28),Z2239,Z2239⟩,Z3517⟩,⟨⟨(R u71 Z740 71),(R Z4880 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1574 u32 32),(R (R Z5450 u36 36) u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2548 121),(R (R Z7131 u28 28) u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z798 96),Z4931,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1659,(R Z5487 u127 127),Z1659,Z1659⟩,⟨Z2620,(R Z7253 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z269,(R Z4242 u120 120),Z269,Z269⟩,⟨(R u84 Z1005 84),(R Z5205 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1919,(R (R (R Z5671 u36 36) u100 100) u127 127),Z1919,Z1919⟩,⟨Z2864,(R Z7690 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4504 u36 36) u100 100) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),Z5299,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z5799 u112 112) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨Z597,Z4790,Z597,Z597⟩,⟨Z1384,Z5386,Z1384,Z1384⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6885 u74 74),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z4954 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u36 36),(R (R Z5527 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2652,(R Z7361 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z4279,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1021 84),Z5231,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1957,(R (R (R Z5688 u36 36) u100 100) u112 112),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z7740 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z465,Z4607,Z465,Z465⟩,⟨(R Z1205 u20 20),Z5319,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5847 u112 112) u120 120),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3413⟩,⟨⟨Z649,(R (R Z4839 u36 36) u100 100),Z649,Z649⟩,⟨(R u96 Z1432 96),(R (R Z5402 u112 112) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6907 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R (R Z4998 u36 36) u100 100),Z897,Z897⟩,⟨(R Z1764 u100 100),Z5553,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2677,(R (R Z7528 u28 28) u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z327 71),Z4347,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1064,Z5260,Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R (R (R Z5704 u36 36) u100 100) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),(R (R Z7760 u28 28) u47 47),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z535,(R Z4683 u120 120),Z535,Z535⟩,⟨(R u121 Z1268 121),(R Z5339 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R Z6744 u74 74),Z2222,Z2222⟩,Z3469⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z4861 u112 112),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1499 u125 125),Z5420,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,(R Z7042 u74 74),Z2507,Z2507⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4115 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R Z5020 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1873,(R (R Z5654 u36 36) u100 100),Z1873,Z1873⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7595 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4415 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z5281,Z1105,Z1105⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z5753,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7843 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z561,(R Z4748 u120 120),Z561,Z561⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5368,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2243,(R Z6829 u28 28),Z2243,Z2243⟩,Z3545⟩,⟨⟨(R u71 Z748 71),(R (R Z4886 u112 112) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1584 96),Z5454,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2560,(R (R Z7136 u28 28) u74 74),Z2560,Z2560⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4938,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5497 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z7262 u47 47),Z2634,Z2634⟩⟩,⟨⟨Z289,(R Z4247 u124 124),Z289,Z289⟩,⟨(R u84 Z1009 84),(R (R Z5210 u36 36) u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1923,(R (R Z5676 u36 36) u100 100),Z1923,Z1923⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z7694 u28 28) u47 47),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R Z5304 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R (R Z5815 u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373⟩,⟨⟨Z620,Z4794,Z620,Z620⟩,⟨Z1388,(R Z5390 u112 112),Z1388,Z1388⟩,⟨Z2295,(R Z6889 u74 74),Z2295,Z2295⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z871,Z4973,Z871,Z871⟩,⟨Z1743,(R (R (R Z5531 u36 36) u100 100) u127 127),Z1743,Z1743⟩,⟨Z2658,Z7440,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),Z4299,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,(R (R Z5247 u36 36) u100 100),Z1038,Z1038⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R (R Z5692 u36 36) u100 100) u112 112) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7746 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z500,Z4635,Z500,Z500⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5325 u124 124),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R Z5862 u124 124) u127 127),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,Z3422⟩,⟨⟨Z653,(R (R Z4843 u36 36) u100 100),Z653,Z653⟩,⟨(R u30 Z1449 30),(R Z5406 u124 124),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2440,(R Z6936 u28 28),Z2440,Z2440⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4043 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),Z5003,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1788 u36 36),Z5560,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2719,(R Z7561 u47 47),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),(R Z4366 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1073,(R Z5267 u127 127),Z1073,Z1073⟩,⟨(R u71 Z2019 71),(R Z5710 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z7764 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z543,(R (R Z4723 u120 120) u124 124),Z543,Z543⟩,⟨(R u121 Z1276 121),(R (R Z5355 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,Z6760,Z2228,Z2228⟩,Z3489⟩,⟨⟨(R u7 Z710 7),(R Z4865 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5430 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2522 57),(R (R Z7050 u47 47) u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3738⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4199,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z948 84),(R Z5046 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,(R (R Z5658 u36 36) u100 100),Z1893,Z1893⟩,⟨(R Z2771 u125 125),Z7622,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4470 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5285 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5762,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3321,(R Z7849 u47 47),Z3321,Z3321⟩⟩,⟨⟨Z578,Z4769,Z578,Z578⟩,⟨(R Z1364 u28 28),(R Z5372 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2249,(R Z6843 u28 28),Z2249,Z2249⟩,Z3551⟩,⟨⟨Z765,(R Z4892 u124 124),Z765,Z765⟩,⟨(R Z1605 u127 127),(R Z5463 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7167 u47 47) u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z782 u32 32),(R (R Z4902 u120 120) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5474 u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7217 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4223,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5196 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1900,(R (R Z5663 u36 36) u100 100),Z1900,Z1900⟩,⟨Z2832,(R Z7645 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4486 u36 36) u100 100) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R Z5290 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5779,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3335⟩,⟨⟨Z589,Z4780,Z589,Z589⟩,⟨Z1373,Z5378,Z1373,Z1373⟩,⟨Z2261,Z6862,Z2261,Z2261⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4945 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R (R Z5507 u120 120) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,(R Z7333 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z294,Z4260,Z294,Z294⟩,⟨(R u84 Z1014 84),(R Z5220 u124 124),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1937,(R (R Z5681 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2888,(R Z7727 u47 47),Z2888,Z2888⟩⟩,⟨⟨Z450,(R Z4551 u127 127),Z450,Z450⟩,⟨(R u71 Z1171 71),(R (R Z5310 u120 120) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,(R Z5829 u120 120),Z2145,Z2145⟩,Z3382⟩,⟨⟨Z631,(R (R Z4801 u36 36) u100 100),Z631,Z631⟩,⟨Z1393,(R Z5395 u124 124),Z1393,Z1393⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6894 u74 74),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3927 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R Z4978 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,(R Z5539 u120 120),Z1757,Z1757⟩,⟨Z2663,Z7485,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),(R Z4307 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1050,(R (R Z5252 u36 36) u100 100),Z1050,Z1050⟩,⟨(R u7 Z1984 7),(R (R (R Z5697 u36 36) u100 100) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7753 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z518,(R Z4658 u112 112),Z518,Z518⟩,⟨Z1235,Z5331,Z1235,Z1235⟩,⟨(R Z2210 u47 47),(R (R Z5871 u124 124) u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3430⟩,⟨⟨Z663,(R (R (R Z4848 u36 36) u100 100) u127 127),Z663,Z663⟩,⟨Z1485,(R Z5412 u120 120),Z1485,Z1485⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6995 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4068,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z5009 u120 120),Z909,Z909⟩,⟨Z1808,(R Z5566 u112 112),Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4383,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,Z5272,Z1079,Z1079⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7791 u47 47),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4735,Z548,Z548⟩,⟨Z1288,(R (R (R Z5360 u36 36) u100 100) u120 120),Z1288,Z1288⟩,⟨Z2236,Z6788,Z2236,Z2236⟩,Z3503⟩,⟨⟨(R u71 Z733 71),(R Z4874 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,(R (R (R Z5447 u36 36) u100 100) u112 112),Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R (R Z7108 u28 28) u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z790 96),(R (R Z4925 u36 36) u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5483,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7250 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4237,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5201 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,(R (R Z5668 u36 36) u100 100),Z1908,Z1908⟩,⟨Z2840,(R Z7650 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z387,(R (R Z4495 u36 36) u100 100),Z387,Z387⟩,⟨(R u7 Z1141 7),(R (R Z5295 u112 112) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),(R Z5785 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3351⟩,⟨⟨(R Z594 u74 74),(R (R Z4787 u36 36) u100 100),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1378,Z5382,Z1378,Z1378⟩,⟨Z2272,(R Z6878 u47 47),Z2272,Z2272⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z4949 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R (R Z5524 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2648,(R Z7357 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z302 7),Z4271,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1018 84),Z5225,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5685 u36 36) u100 100) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7737 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z459,(R Z4583 u124 124),Z459,Z459⟩,⟨Z1177,(R (R Z5315 u36 36) u100 100),Z1177,Z1177⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5838 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z644,Z4817,Z644,Z644⟩,⟨(R u96 Z1426 96),(R Z5399 u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2339,(R (R Z6898 u47 47) u74 74),Z2339,Z2339⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3996,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4995 u36 36) u100 100) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1761 u100 100),Z5547,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2667,Z7518,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4324 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1056,(R (R (R Z5256 u36 36) u100 100) u124 124),Z1056,Z1056⟩,⟨(R u7 Z1996 7),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7757 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z526,(R (R Z4667 u112 112) u124 124),Z526,Z526⟩,⟨(R u57 Z1245 57),Z5336,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,(R Z6737 u74 74),Z2219,Z2219⟩,Z3445⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4857 u124 124),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5416 u120 120) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6999 u28 28),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3722⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4099,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z938 u20 20),Z5017,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1816 u100 100),(R Z5581 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2758,(R Z7592 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z340 7),Z4407,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R Z5276 u127 127),Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R Z5745 u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7808,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z555,Z4745,Z555,Z555⟩,⟨(R (R Z1336 u94 94) u122 122),Z5365,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2240,(R Z6815 u47 47),Z2240,Z2240⟩,Z3519⟩,⟨⟨(R u71 Z742 71),(R Z4881 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1580 96),(R (R (R Z5451 u36 36) u100 100) u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2550 121),(R (R Z7132 u28 28) u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z801 96),Z4932,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u1 Z1663 1),(R Z5490 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R (R Z7254 u28 28) u47 47),Z2623,Z2623⟩⟩,⟨⟨Z270,(R Z4243 u120 120),Z270,Z270⟩,⟨(R u84 Z1006 84),(R Z5206 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1920,(R (R (R Z5673 u36 36) u100 100) u112 112),Z1920,Z1920⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7691 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4505 u36 36) u100 100) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R Z5300 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5802,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R Z598 u74 74),Z4791,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1385,(R Z5387 u120 120),Z1385,Z1385⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6886 u74 74),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z4967 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u36 36),(R (R Z5528 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2655,Z7372,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),Z4283,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1022 84),(R Z5232 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1963,(R (R (R Z5689 u36 36) u100 100) u112 112),Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R Z7742 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R Z4615 u124 124),Z493,Z493⟩,⟨(R Z1206 u32 32),(R Z5320 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z5856 u127 127),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,Z3415⟩,⟨⟨Z650,(R (R Z4840 u36 36) u100 100),Z650,Z650⟩,⟨(R u84 Z1434 84),Z5403,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6920,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R (R (R Z4999 u36 36) u100 100) u120 120),Z899,Z899⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7529 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4350,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1067,Z5264,Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5705 u36 36) u100 100) u120 120) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),(R Z7761 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z538,(R Z4691 u127 127),Z538,Z538⟩,⟨(R u121 Z1270 121),(R (R Z5352 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6753,Z2224,Z2224⟩,Z3470⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4862,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5424 u112 112),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2509 57),(R (R Z7043 u28 28) u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4119 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z943,(R Z5036 u112 112),Z943,Z943⟩,⟨Z1874,(R (R Z5655 u36 36) u100 100),Z1874,Z1874⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7596 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4418 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,(R Z5282 u120 120),Z1108,Z1108⟩,⟨(R (R Z2078 u100 100) u112 112),Z5755,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3317,Z7845,Z3317,Z3317⟩⟩,⟨⟨Z564,(R Z4749 u124 124),Z564,Z564⟩,⟨Z1341,Z5369,Z1341,Z1341⟩,⟨Z2245,Z6835,Z2245,Z2245⟩,Z3546⟩,⟨⟨(R u71 Z749 71),(R (R Z4887 u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1585 96),Z5455,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2576,(R (R Z7155 u47 47) u74 74),Z2576,Z2576⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4940 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5498 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7267,Z2635,Z2635⟩⟩,⟨⟨Z290,(R Z4248 u124 124),Z290,Z290⟩,⟨(R u84 Z1010 84),Z5211,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R (R (R Z5677 u36 36) u100 100) u120 120),Z1924,Z1924⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7695 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4531,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R Z5305 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R (R Z5820 u112 112) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3375⟩,⟨⟨Z621,Z4795,Z621,Z621⟩,⟨Z1389,Z5391,Z1389,Z1389⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6890 u74 74),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,Z4974,Z873,Z873⟩,⟨Z1744,Z5532,Z1744,Z1744⟩,⟨Z2659,(R Z7449 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),(R Z4301 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R (R Z5248 u36 36) u100 100),Z1044,Z1044⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5693 u36 36) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z7747 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z503,(R Z4643 u124 124),Z503,Z503⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5326 u127 127),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2189,(R Z5864 u124 124),Z2189,Z2189⟩,Z3424⟩,⟨⟨Z654,(R (R Z4844 u36 36) u100 100),Z654,Z654⟩,⟨(R u30 Z1450 30),(R Z5407 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6961 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4046 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),Z5004,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1789 u36 36),Z5562,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2731,Z7563,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z332 71),(R Z4367 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1075,Z5268,Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z5713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),(R Z7765 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z544,(R (R Z4727 u120 120) u127 127),Z544,Z544⟩,⟨(R u121 Z1277 121),(R (R (R Z5356 u36 36) u100 100) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z6761 u47 47),Z2230,Z2230⟩,Z3491⟩,⟨⟨(R u7 Z713 7),(R Z4866 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5443 u36 36) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2525 57),(R (R Z7072 u28 28) u74 74),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3739⟩⟩,⟨⟨⟨Z194,(R (R Z4206 u36 36) u100 100),Z194,Z194⟩,⟨(R u84 Z950 84),(R Z5048 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,(R (R Z5659 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2825,(R Z7624 u47 47),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4473 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5286,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5769 u112 112),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3322,(R Z7850 u47 47),Z3322,Z3322⟩⟩,⟨⟨Z579,(R (R Z4772 u36 36) u100 100),Z579,Z579⟩,⟨(R Z1365 u28 28),Z5373,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2252,(R Z6844 u28 28),Z2252,Z2252⟩,Z3564⟩,⟨⟨Z771,(R Z4893 u127 127),Z771,Z771⟩,⟨(R u96 Z1637 96),(R Z5466 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7169 u74 74),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35290 ok35290)
