import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s23222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128653330300956) (lf 57349) (lf 57349)) (node (lf 90068884532267569981440010) (lf 7822257251347178405932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 6051225691885624573972) (lf 1663051) (lf 1663051)) (lf 140203773485287)) (node (node (lf 7526974222789667537028) (lf 109963645616186) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 7896107283534492270646) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 6789149506826970382372) (lf 123709085556881) (lf 123709085556881)) (lf 1040449)) (node (node (lf 954862087519248516) (lf 136354475212896) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819325099) (lf 9371927879724791709760) (lf 12819325099) (lf 12819325099)) (lf 66526426865737) (lf 3424565)) (node (node (lf 10625756967207516225552) (lf 1035913683719208988) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235342531) (lf 1026943867859796064) (lf 15235342531) (lf 15235342531)) (lf 1876069) (lf 3506533))) (node (node (node (lf 1597579) (lf 15435874344) (lf 1597579) (lf 1597579)) (node (lf 11611234469) (lf 954857686519414828) (lf 11611234469) (lf 11611234469)) (node (lf 44535388921925) (lf 6493992585651732906004) (lf 44535388921925) (lf 44535388921925)) (lf 974947)) (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (node (lf 34638441930775) (lf 1144014369366868022) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916739) (lf 6789167522324991524902) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 120407194837147) (lf 864776894657396764) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8486466154184659615816) (lf 1564735) (lf 1564735)) (lf 1117015867454570708) (lf 3547567)) (node (node (lf 12013838499) (lf 1144013269854748712) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 6051198665889813790732) (lf 112713432342661) (lf 112713432342661)) (lf 13208400242012120989734) (lf 3482023))) (node (node (node (lf 11074117765) (lf 11543642156) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 7084387492795500675124) (lf 11879702699) (lf 11879702699)) (node (lf 114362968211596) (lf 7453277320681902964756) (lf 114362968211596) (lf 114362968211596)) (lf 8121147495)) (node (node (lf 10805715085) (lf 116561923440716) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 9371846811632964010042) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307530389) (lf 7969822195638356869162) (lf 119311307530389) (lf 119311307530389)) (lf 3195163)) (node (node (lf 1279038238836817932) (lf 7822230220953321111580) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 1117002666804641864) (lf 140200551866527) (lf 140200551866527)) (lf 69825498701911) (lf 3342667)) (node (node (lf 125905692565667) (lf 1144019866924613672) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393167559) (lf 7231817308207136849932) (lf 118211393167559) (lf 118211393167559)) (lf 16711999717) (lf 12080734260))) (node (node (node (lf 352267) (lf 136351522422836) (lf 352267) (lf 352267)) (node (lf 62125695639569) (lf 963869283820683316) (lf 62125695639569) (lf 62125695639569)) (node (lf 16040714443) (lf 8781623039076013375510) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 14161191059) (lf 125358687682646) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 8633977051981774651456) (lf 66524816023605) (lf 66524816023605)) (node (lf 118211661586583) (lf 7969930289725995352120) (lf 118211661586583) (lf 118211661586583)) (lf 3260711)) (node (node (lf 4228112407) (lf 8412616103305648078876) (lf 4228112407) (lf 4228112407)) (node (lf 12953575585) (lf 1035944470044786772) (lf 12953575585) (lf 12953575585)) (lf 15101198496) (lf 3178841)) (node (node (lf 100067236438178) (lf 1053965465221333032) (lf 100067236438178) (lf 100067236438178)) (node (lf 13490512069) (lf 7453232280287582666764) (lf 13490512069) (lf 13490512069)) (lf 131407411765419) (lf 116557561593940)))) (node (node (node (node (lf 286731) (lf 11543085096) (lf 286731) (lf 286731)) (node (lf 8633859947400709554314) (lf 864785693971841068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385855918090) (lf 7305604288900155785236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140203773452495)) (node (node (lf 139275) (lf 125356808634426) (lf 139275) (lf 139275)) (node (lf 6863008549520194945170) (lf 8265060179407863906358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322158224) (lf 7969759141945038684196) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 925793)) (node (node (lf 10256777044239291965446) (lf 139653278580836) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855786745484361882) (lf 9371954901322555981888) (lf 855786745484361882) (lf 855786745484361882)) (lf 12691900407449987481672) (lf 3359031)) (node (node (lf 123708011454621) (lf 864785690750451752) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412161093) (lf 9371981940512506298464) (lf 46734412161093) (lf 46734412161093)) (lf 1603336999258325028) (lf 3424615))) (node (node (node (lf 873787397950750852) (lf 17046683688) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 792728653582860428) (lf 8412724198492798189612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920104516) (lf 7453223277486374420500) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 811059)) (node (node (lf 1433759) (lf 139650862661696) (lf 1433759) (lf 1433759)) (node (lf 93696104703966975552176150) (lf 8265006138411358617658) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 7305739406784581795878) (lf 14430134419) (lf 14430134419)) (lf 3260687)) (node (node (lf 120409073868947) (lf 1053928081825529884) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 981894677446475848) (lf 69823216705591) (lf 69823216705591)) (lf 1794139) (lf 3162439)) (node (node (lf 15235080355) (lf 864793387331960872) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 6789068428839538032652) (lf 125908377182341) (lf 125908377182341)) (lf 16577847527) (lf 3252619))) (node (node (node (lf 13221798021) (lf 102266661453876) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 8043645206227906461748) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 7674674278363839266836) (lf 6376005711) (lf 6376005711)) (lf 7986798647)) (node (node (lf 1450129) (lf 136353133035596) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925142) (lf 1008908578629353530) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 972894631594852500) (lf 8781623050071129653290) (lf 972894631594852500) (lf 972894631594852500)) (lf 3375389)) (node (node (lf 10537361557) (lf 8264961085922410414108) (lf 10537361557) (lf 10537361557)) (node (lf 9371810785588751548590) (lf 8486511192379956658252) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 105785658228184424395685918) (lf 3490125)) (node (node (lf 1026919682631049378) (lf 109958679560232) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035941177416278210) (lf 6051252709085342334988) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 136354878750920) (lf 16644137080))) (node (node (node (lf 1400971) (lf 109963377180726) (lf 1400971) (lf 1400971)) (node (lf 105564995961004) (lf 1008905280094470196) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843418185) (lf 7305631313796454940698) (lf 62127843418185) (lf 62127843418185)) (lf 136905708208312)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297269) (lf 918839884616663104) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108004270019068054) (lf 7969903271426765963326) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3522857)) (node (node (lf 10805829783) (lf 8634031075386093895708) (lf 10805829783) (lf 10805829783)) (node (lf 12953526449) (lf 1144030862041284692) (lf 12953526449) (lf 12953526449)) (lf 6913040483) (lf 3359067)) (node (node (lf 1035927981531652258) (lf 136347495825448) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564270279) (lf 7969786150348663422988) (lf 14564270279) (lf 14564270279)) (lf 130857655943338) (lf 94568469331996)))) (node (node (node (node (lf 548899) (lf 12885426216) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 7896107278036934131756) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 6125039689778361270292) (lf 129207314784459) (lf 129207314784459)) (lf 1076488969238724782)) (node (node (lf 385035) (lf 139650460008506) (lf 385035) (lf 385035)) (node (lf 1387139475112869908) (lf 963870383332311094) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107603027) (lf 7969786163542802956324) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 117658348609682) (lf 15704391786) (lf 117658348609682) (lf 117658348609682)) (node (lf 1532061) (lf 1144019866925006912) (lf 1532061) (lf 1532061)) (lf 123709622509769) (lf 3440955)) (node (node (lf 1008911880453079196) (lf 94565516541992) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926090784102505085681668) (lf 9372063005305799114848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 125909316706469) (lf 3441003))) (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 8634103141776224976940) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082885) (lf 6789149498030877360148) (lf 114912724082885) (lf 114912724082885)) (lf 2023635)) (node (node (lf 1187857) (lf 119860189937736) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 7822320309438543102010) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 828753597209968678) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 8043618172539877081226) (lf 7527046286976412385308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117051) (lf 1008916275210747976) (lf 140200686117051) (lf 140200686117051)) (lf 120410684874907) (lf 3293511)) (node (node (lf 55528357404707) (lf 900825483422728232) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670170696942895236) (lf 7453151215494289850380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3473785))) (node (node (node (lf 1179780) (lf 116560312827956) (lf 1179780) (lf 1179780)) (node (lf 16040452263) (lf 9371810779537410097204) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 7969876226739257507860) (lf 7449731147) (lf 7449731147)) (lf 16712130775)) (node (node (lf 14027202705) (lf 125358553464916) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1035930176393625658) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 7969885249331675054128) (lf 52232775721031) (lf 52232775721031)) (lf 3178785)) (node (node (lf 1302559) (lf 9371783744745506291740) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 9150639015030982262860) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332690018337) (lf 3260753)) (node (node (lf 1026919682631049348) (lf 116555749425192) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 7674566187574735667212) (lf 1646665) (lf 1646665)) (lf 16644866248) (lf 98963563118603))) (node (node (node (lf 80999653353768227677749252) (lf 119858981978166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1116991671688364084) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 7969741122048971030554) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204310388927)) (node (node (lf 46732801187861) (lf 126458467762266) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475188) (lf 9150539929242110165056) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332287348821) (lf 8781623067663315697738) (lf 53332287348821) (lf 53332287348821)) (lf 3440941)) (node (node (lf 12819095703) (lf 963856089681149980) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 9371927891819419615318) (lf 1597507) (lf 1597507)) (lf 15772459235) (lf 3277151)) (node (node (lf 31339370061861) (lf 7084360466799689891884) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399365) (lf 7674674273965792755724) (lf 14027399365) (lf 14027399365)) (lf 69826572574823) (lf 105563585773596)))) (node (node (node (node (lf 1335429) (lf 14362001448) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 7674566191972782178324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7584211025)) (node (node (lf 647215) (lf 117660629778496) (lf 647215) (lf 647215)) (node (lf 12416622741) (lf 9371954895824997842998) (lf 12416622741) (lf 12416622741)) (node (lf 6107586627) (lf 8781478931584518651940) (lf 6107586627) (lf 6107586627)) (lf 3350935)) (node (node (lf 1269787) (lf 17046683760) (lf 1269787) (lf 1269787)) (node (lf 1482925) (lf 9150503904843137646664) (lf 1482925) (lf 1482925)) (lf 136904298930389) (lf 3244351)) (node (node (lf 2885984291) (lf 864790088797028392) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1144050653250650224) (lf 125907840311491) (lf 125907840311491)) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 1220741) (lf 123156845821996) (lf 1220741) (lf 1220741)) (node (lf 7449468971) (lf 1144008871808729132) (lf 7449468971) (lf 7449468971)) (node (lf 114362968260804) (lf 7969741118750436147220) (lf 114362968260804) (lf 114362968260804)) (lf 1728691)) (node (node (lf 3288604689) (lf 128656283091016) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 8486403096093294919738) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522515988) (lf 7969885243834116915238) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227927)) (node (node (lf 15944730714125) (lf 8633850931400998748188) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 1035937872975020104) (lf 140200686117039) (lf 140200686117039)) (lf 120410617757850) (lf 3162443)) (node (node (lf 55528894308389) (lf 1026926274868150312) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 8781316788803793485836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 135805726941383) (lf 3416479))) (node (node (node (lf 1638544) (lf 125356405981236) (lf 1638544) (lf 1638544)) (node (lf 35737416605737) (lf 9371846808334429126708) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448523) (lf 6789149499130388987926) (lf 14027448523) (lf 14027448523)) (lf 17114783927)) (node (node (lf 1812127763) (lf 136353669906516) (lf 1812127763) (lf 1812127763)) (node (lf 35737953558569) (lf 7896107289032050409536) (lf 35737953558569) (lf 35737953558569)) (node (lf 52232641372183) (lf 7674728341350577111096) (lf 52232641372183) (lf 52232641372183)) (lf 3293473)) (node (node (lf 6375612447) (lf 9371810766343270563868) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 9150593983432754987092) (lf 35738356162593) (lf 35738356162593)) (lf 53332287299617) (lf 3424597)) (node (node (lf 88859811084653856798556166) (lf 1144031961552699432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 7453223273088327909388) (lf 48933703852101) (lf 48933703852101)) (lf 1630363545429098538) (lf 963880277192015879))) (node (node (node (lf 81000834017453136196747268) (lf 12214730806) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959873587) (lf 837769593765707830) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 8781623041275036631066) (lf 123709085573325) (lf 123709085573325)) (lf 17114710206)) (node (node (lf 810733704834072708) (lf 125359358771296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576050203) (lf 963875880890449984) (lf 34638576050203) (lf 34638576050203)) (lf 66526963769431) (lf 3244337)) (node (node (lf 53330676293661) (lf 8634085118581622439964) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1144031961552912470) (lf 13356277955) (lf 13356277955)) (lf 15504007363) (lf 3375461)) (node (node (lf 58826892337187) (lf 9371756731943835041836) (lf 58826892337187) (lf 58826892337187)) (node (lf 14564335817) (lf 7674737324360576057356) (lf 14564335817) (lf 14564335817)) (lf 61030076833839) (lf 119857237147676))))) (node (node (node (node (node (lf 155655) (lf 10469900316) (lf 155655) (lf 155655)) (node (lf 129204361732267) (lf 8412553061706957799468) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 6125012668180596998164) (lf 58829979623499) (lf 58829979623499)) (lf 131407411994831)) (node (node (lf 7527046280383705464964) (lf 116560715481146) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 8265042165009354391606) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 7969741127546529169444) (lf 123709085524113) (lf 123709085524113)) (lf 991345)) (node (node (lf 10256632915856606773254) (lf 139653010145376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325083) (lf 8634085138372831739968) (lf 12819325083) (lf 12819325083)) (lf 66526963769417) (lf 3473717)) (node (node (lf 123705863954589) (lf 1144000075715706908) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 9371972933313251541088) (lf 14161633475) (lf 14161633475)) (lf 195719848542276) (lf 3539301))) (node (node (node (lf 1335443) (lf 15704342568) (lf 1335443) (lf 1335443)) (node (lf 11611234445) (lf 9371900847131911159852) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921869) (lf 6789140490831622602772) (lf 44535388921869) (lf 44535388921869)) (lf 974931)) (node (node (lf 1695889) (lf 128655746220096) (lf 1695889) (lf 1695889)) (node (lf 31339772698647) (lf 7379562422871689527354) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 6789194543922755797030) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 120407060603027) (lf 954848888546983964) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 963880278936961096) (lf 35738356244535) (lf 35738356244535)) (lf 1117012018962530504) (lf 3178821)) (node (node (lf 15235063971) (lf 1026920777309929512) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 6124985642184786214924) (lf 125908377215173) (lf 125908377215173)) (lf 16040911075) (lf 3359091))) (node (node (node (lf 13221601413) (lf 136350985551916) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 8633913994989921583156) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 7969786154746709934100) (lf 1695823) (lf 1695823)) (lf 8121147479)) (node (node (lf 11879456909) (lf 123158993305676) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 9150503897146556252218) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 8781478934883053535274) (lf 119311307415701) (lf 119311307415701)) (lf 3244315)) (node (node (lf 88521223397525) (lf 8412526031313100505116) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551833775) (lf 1144024264971518024) (lf 140200551833775) (lf 140200551833775)) (lf 69825364451415) (lf 3375437)) (node (node (lf 125906229436579) (lf 954873077803057192) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 7305604284502109274124) (lf 127008023060679) (lf 127008023060679)) (lf 15504023753) (lf 12483387450))) (node (node (node (lf 614411) (lf 139650057355316) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 8412697181293080428596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040714439) (lf 6051252716781923729434) (lf 16040714439) (lf 16040714439)) (lf 8120901689)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 900825486107148352) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 972878680890736696) (lf 135804116066455) (lf 135804116066455)) (lf 3309863)) (node (node (lf 6375596055) (lf 9371846795140289593372) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 1053958868554301524) (lf 106115691389105) (lf 106115691389105)) (lf 123709555343520) (lf 3211609)) (node (node (lf 126455515504802) (lf 123152819290152) (lf 126455515504802) (lf 126455515504802)) (node (lf 13490512069) (lf 6789167508031340363788) (lf 13490512069) (lf 13490512069)) (lf 129207851638955) (lf 1008923970718318603)))) (node (node (node (node (lf 548875) (lf 12080021544) (lf 548875) (lf 548875)) (node (lf 8633913991695816810634) (lf 9150449846254446313516) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385788735498) (lf 7674539170375017906196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773452463)) (node (node (lf 139271) (lf 126456320278586) (lf 139271) (lf 139271)) (node (lf 1482805) (lf 918834387058524214) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 6789194542823244169252) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 925761)) (node (node (lf 84023517546408279781031942) (lf 15435956326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581243) (lf 1035933474928508992) (lf 1581243) (lf 1581243)) (lf 123709622509781) (lf 3408183)) (node (node (lf 123708011454609) (lf 954857684640038952) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 1053965465624068192) (lf 55530505183301) (lf 55530505183301)) (lf 195719848296484) (lf 3457383))) (node (node (node (lf 1089541) (lf 98967589650476) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104460) (lf 7674584206371291693076) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 679987)) (node (node (lf 1695903) (lf 112163608428616) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 864793390553235514) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 7453313359374526644262) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 6862900449933387776138) (lf 85769423487004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 8412724213885960978504) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 52232909840411) (lf 3211591)) (node (node (lf 12013887651) (lf 954865381221548072) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 7010429357724455305228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 3375481))) (node (node (node (lf 188423) (lf 105565196386356) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 8265006135112823734324) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 7969822183543728963604) (lf 7449747535) (lf 7449747535)) (lf 7986667575)) (node (node (lf 1712273) (lf 117661971955796) (lf 1712273) (lf 1712273)) (node (lf 9076626847213796245654) (lf 9371954898024021098554) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112082825364) (lf 7010591507102250238000) (lf 117112082825364) (lf 117112082825364)) (lf 3440925)) (node (node (lf 88521223348365) (lf 819740901605031964) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588751548574) (lf 1008918474234003532) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 105785658223678075989245982) (lf 3178833)) (node (node (lf 1026915284114751620) (lf 1144024264971190312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 6789122472035066576908) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16644882660) (lf 963856091493089308))) (node (node (node (lf 1663115) (lf 112162400469046) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 9371954894725486215220) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192781) (lf 7674566195271317061658) (lf 62128917192781) (lf 62128917192781)) (lf 2089087)) (node (node (lf 14161240211) (lf 139652339056726) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 7896161332227578953792) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108004270018969750) (lf 7969930296323065118788) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162411)) (node (node (lf 12819112095) (lf 954848890426392604) (lf 12819112095) (lf 12819112095)) (node (lf 12953526433) (lf 9372062998708729348180) (lf 12953526433) (lf 12953526433)) (lf 7181475939) (lf 3440987)) (node (node (lf 26940786663461) (lf 1144050653250650152) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270279) (lf 7010591487311040937996) (lf 14564270279) (lf 14564270279)) (lf 129207784521898) (lf 98966515908636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 8265042159511796252716) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 6789122476433113088020) (lf 129207314800843) (lf 129207314800843)) (lf 1144045712696787118)) (node (node (lf 385031) (lf 109964048269376) (lf 385031) (lf 385031)) (node (lf 1387137825643986964) (lf 981884781841825846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 7010591500505180471332) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 117659959222418) (lf 136355146301546) (lf 117659959222418) (lf 117659959222418)) (node (lf 1581237) (lf 9372062987713613070400) (lf 1581237) (lf 1581237)) (lf 136904298930391) (lf 3473723)) (node (node (lf 1008911880453062800) (lf 1116987273641295912) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 97926681079912863791333380) (lf 1053967664647323748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3457387))) (node (node (node (lf 4630683653) (lf 109962706092076) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 1026915280557473836) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 7231871355800711905300) (lf 114912724082829) (lf 114912724082829)) (lf 2023603)) (node (node (lf 2214731789) (lf 123158724870216) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 7896107285733515526202) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 8781478932684030279718) (lf 46734814781461) (lf 46734814781461)) (lf 3227925)) (node (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 9150593976835685220424) (lf 106115691372719) (lf 106115691372719)) (lf 14698561738) (lf 3342663)) (node (node (lf 55528894275619) (lf 954868679756480552) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167501956) (lf 7674512144379207122956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407143526599) (lf 3539321))) (node (node (node (lf 13422952580) (lf 117659824472116) (lf 13422952580) (lf 13422952580)) (node (lf 16040583343) (lf 7896107282434980642868) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 972858889681436692) (lf 6375989319) (lf 6375989319)) (lf 16712130743)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1144016568390123578) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775720983) (lf 7969849224932702535736) (lf 52232775720983) (lf 52232775720983)) (lf 3211553)) (node (node (lf 2214846491) (lf 8043645193033766928412) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 963886876006727764) (lf 1581121) (lf 1581121)) (lf 6510338129) (lf 3342673)) (node (node (lf 1368103) (lf 1144030862041055272) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 7969714092754625363980) (lf 44535120453701) (lf 44535120453701)) (lf 1925227) (lf 100064887177270))) (node (node (node (lf 81000833945388945089052676) (lf 123157516910646) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 1144013269855240244) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487312) (lf 7969822186842263846938) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114775790)) (node (node (lf 10182836931262867980292) (lf 14630649946) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261814) (lf 9371900858127027437632) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106603593) (lf 1071975465952723032) (lf 48934106603593) (lf 48934106603593)) (lf 3457325)) (node (node (lf 1318945) (lf 9150566931048665137180) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8412724221582542372950) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 3318163)) (node (node (lf 10920724719606218145828) (lf 8043591158634331406380) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270277) (lf 7969822179145682452492) (lf 14564270277) (lf 14564270277)) (lf 62129856897103) (lf 109961632350236)))) (node (node (node (node (lf 1597573) (lf 14630469672) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458404) (lf 7896161321232462676012) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058123378647646346) (lf 7969714097152671875092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7584210993)) (node (node (lf 81605370723245044590002182) (lf 119859653066816) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 828761849185206420) (lf 1026920778115612726) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107586579) (lf 7969849213937586257956) (lf 6107586579) (lf 6107586579)) (lf 3178765)) (node (node (lf 50031738724379) (lf 139654620758136) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482909) (lf 8265096218100487585864) (lf 1482909) (lf 1482909)) (lf 136903762026697) (lf 3277119)) (node (node (lf 2886000675) (lf 981883680853491752) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 5534689831825006821388) (lf 125908377182403) (lf 125908377182403)) (lf 13208400242012121219142) (lf 3309935))) (node (node (node (lf 1351813) (lf 125355869110316) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 7896026217641687826484) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 6789167512429386874900) (lf 936861435992506508) (lf 936861435992506508)) (lf 135255098540210)) (node (node (lf 5436088337) (lf 13422690376) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 8633977048683239768122) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 7969930279830390702118) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277079)) (node (node (lf 18143888187405) (lf 774704905331245084) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 9150620998433449492552) (lf 140200686117023) (lf 140200686117023)) (lf 120410617757850) (lf 3195211)) (node (node (lf 55528894341157) (lf 1053947873035026472) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 6051225687487578062860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135805726941351) (lf 3383707))) (node (node (node (lf 13422952580) (lf 126455917625396) (lf 13422952580) (lf 13422952580)) (node (lf 62125695672361) (lf 918833287546896436) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448519) (lf 7969741119849947774998) (lf 14027448519) (lf 14027448519)) (lf 16577781975)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 8265042170506912530496) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441748119) (lf 7969876246530466807864) (lf 119311441748119) (lf 119311441748119)) (lf 3326241)) (node (node (lf 2080595991) (lf 7527172387765978988572) (lf 2080595991) (lf 2080595991)) (node (lf 35737953509409) (lf 9371954912317672259668) (lf 35737953509409) (lf 35737953509409)) (lf 123709622460577) (lf 3473749)) (node (node (lf 88859811120685952419553286) (lf 1053962166686400552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101460473106039095364) (lf 7674584201973245181964) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1630361895557480490) (lf 1008916274136809479))) (node (node (node (lf 112711552868493) (lf 136351656640566) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 8043645207327418089526) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573321) (lf 6493992592248802672672) (lf 123709085573321) (lf 123709085573321)) (lf 1040505)) (node (node (lf 954848892909928580) (lf 126458870415456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 9371909865326282195008) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66526426882121) (lf 3309873)) (node (node (lf 10625612834976808796176) (lf 1008892085954936860) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 1008926170815397978) (lf 13624713411) (lf 13624713411)) (lf 15772442819) (lf 3391845)) (node (node (lf 58827831877675) (lf 8264961094718503436332) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564335817) (lf 972854491634925580) (lf 14564335817) (lf 14564335817)) (lf 110620845065368920025317422) (lf 123155772080156))))) (node (node (node (node (node (lf 548871) (lf 136349911810076) (lf 548871) (lf 548871)) (node (lf 129204227498147) (lf 8043645201829859950636) (lf 129204227498147) (lf 129204227498147)) (node (lf 99739700883462732043010058) (lf 6789095454835348815892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140203773485263)) (node (node (lf 7527046286980976582794) (lf 117660227125306) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 900819988549009462) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 6789167521225479897124) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 991329)) (node (node (lf 10256777031044682629126) (lf 15301738596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 1008911877164236864) (lf 105015911276699) (lf 105015911276699)) (lf 12691792317210438565960) (lf 3506485)) (node (node (lf 123708011454623) (lf 9372062967922403770396) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 8634112177562782056544) (lf 15235375299) (lf 15235375299)) (lf 195719848542244) (lf 3359079))) (node (node (node (lf 1597587) (lf 917544) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8412679162496524402732) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 7231862348601457147924) (lf 42336231399437) (lf 42336231399437)) (lf 974899)) (node (node (lf 1302667) (lf 12885819456) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 7822284280641524072506) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602707) (lf 7010591501604692099110) (lf 14698602707) (lf 14698602707)) (lf 3211535)) (node (node (lf 120409073885339) (lf 1008892084880736284) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 9150548940839411433544) (lf 69823350956091) (lf 69823350956091)) (lf 1117015867454570696) (lf 3227973)) (node (node (lf 11476983971) (lf 1053942375476805672) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 6272559594774731063308) (lf 125908377247941) (lf 125908377247941)) (lf 15504007367) (lf 3391859))) (node (node (node (lf 11074183301) (lf 139649520484396) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 837768494254080052) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 7231952420594004721684) (lf 5436465227) (lf 5436465227)) (lf 8121147447)) (node (node (lf 14026940557) (lf 125358016593996) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 954865383100809274) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118761551708356) (lf 7969849217236121141290) (lf 118761551708356) (lf 118761551708356)) (lf 3277083)) (node (node (lf 88521223397517) (lf 810733702350274588) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551833759) (lf 954875278705459276) (lf 140200551833759) (lf 140200551833759)) (lf 105784551419033653416149022) (lf 3440973)) (node (node (lf 125906229436549) (lf 963880277192015912) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044291) (lf 7674539165976971395084) (lf 127008023044291) (lf 127008023044291)) (lf 16711999689) (lf 15033171975))) (node (node (node (lf 1155211) (lf 102266795671606) (lf 1155211) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 981883682330198068) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712209) (lf 6789122479731647971354) (lf 1712209) (lf 1712209)) (lf 1693419988264353848)) (node (node (lf 12013723795) (lf 128657222615126) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 9150485886046581620800) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108004270019068102) (lf 8781623057767711047736) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3326247)) (node (node (lf 6375858207) (lf 8265060165114212745244) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 9371999948313946046548) (lf 106115691389089) (lf 106115691389089)) (lf 123709555343520) (lf 3227993)) (node (node (lf 126456052375714) (lf 125351842578472) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027399367) (lf 7969759128750899150860) (lf 14027399367) (lf 14027399367)) (lf 130857656139978) (lf 1144031961552699403)))) (node (node (node (node (lf 286739) (lf 12214255656) (lf 286739) (lf 286739)) (node (lf 8633913990596238000266) (lf 9371810775139363586092) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416455883) (lf 7969687075554907602964) (lf 120410416455883) (lf 120410416455883)) (lf 1144045712696983758)) (node (node (lf 385041) (lf 12483166266) (lf 385041) (lf 385041)) (node (lf 31339638579237) (lf 954863184077553718) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 7231916400593078714404) (lf 1728595) (lf 1728595)) (lf 794689)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (node (lf 1532085) (lf 1053947873438023744) (lf 1532085) (lf 1532085)) (lf 119311441764553) (lf 3359035)) (node (node (lf 864779649745649808) (lf 981879282806915112) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042054213) (lf 1117015860944175200) (lf 55531042054213) (lf 55531042054213)) (lf 15369789637) (lf 3359083))) (node (node (node (lf 1409392645) (lf 100067101294636) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 8634085127377715462188) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 7969732111551181389844) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1666396739890462770)) (node (node (lf 1695919) (lf 116561655005256) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 9150449853951027707962) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 7674674288259443916838) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 8043492070650799079562) (lf 6641602571436743295004) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608588390430) (lf 8486511190180933402696) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1558297154224275482) (lf 3227975)) (node (node (lf 15235113123) (lf 102262098051112) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 7231790286609372577804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 3408249))) (node (node (node (lf 319495) (lf 109963242962996) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 864790092018352180) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 828743701605318676) (lf 5302214727) (lf 5302214727)) (lf 17114800375)) (node (node (lf 11879587985) (lf 119860995244116) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 1026922977138868282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118761551593620) (lf 7969822198936891752496) (lf 118761551593620) (lf 118761551593620)) (lf 3490077)) (node (node (lf 10805813389) (lf 837755300114546716) (lf 10805813389) (lf 10805813389)) (node (lf 9371810785588751483038) (lf 1026932872743518284) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1843297) (lf 3211601)) (node (node (lf 1026919682161262724) (lf 1008918473160097832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575865450695) (lf 7231844329804901122060) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 15436906696) (lf 109955994943499))) (node (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 105564995960976) (lf 1026919678603984948) (lf 105564995960976) (lf 105564995960976)) (node (lf 62128917192777) (lf 7969714100451206758426) (lf 62128917192777) (lf 62128917192777)) (lf 8523604031)) (node (node (lf 7748434236364146507923) (lf 123159932829786) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 8043735284817523802176) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108003719927611542) (lf 7969930297422576746566) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195179)) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 8634058128869695373398) (lf 106115288670369) (lf 106115288670369)) (lf 7181492323) (lf 3162463)) (node (node (lf 31338833174565) (lf 6715425585324827770924) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646791) (lf 7231952416195958210572) (lf 1646791) (lf 1646791)) (lf 1957999) (lf 100066027552796)))) (node (node (node (node (lf 1138821) (lf 13690830888) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 900814490990870572) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 7231844334202947633172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1144045712428351662)) (node (node (lf 385055) (lf 112163071557696) (lf 385055) (lf 385055)) (node (lf 1387139475112755220) (lf 8634085132875273601078) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5839151171) (lf 7674674287159932289060) (lf 5839151171) (lf 5839151171)) (lf 3260675)) (node (node (lf 117659959279767) (lf 139653681234026) (lf 117659959279767) (lf 117659959279767)) (node (lf 1581229) (lf 7822338331533634011208) (lf 1581229) (lf 1581229)) (lf 136903762043081) (lf 3506491)) (node (node (lf 1335331) (lf 1144008871808172072) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 1144039658134306916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 125909249589412) (lf 3539307))) (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1053936878321745964) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 7305658332095684329492) (lf 112713566560397) (lf 112713566560397)) (lf 1859795)) (node (node (lf 3288473613) (lf 125357748158536) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 8265042167208377647162) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 7969849215037097885734) (lf 48933972254741) (lf 48933972254741)) (lf 3162391)) (node (node (lf 18143888236565) (lf 8264916049926136627228) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 1026930673720262728) (lf 106115691372703) (lf 106115691372703)) (lf 14698561690) (lf 3408201)) (node (node (lf 29140078370853) (lf 963875879145439272) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 7969660049559096819724) (lf 1630279) (lf 1630279)) (lf 131407143526567) (lf 3187075))) (node (node (node (lf 13422952580) (lf 119858847760436) (lf 13422952580) (lf 13422952580)) (node (lf 1450033) (lf 8265042163909842763828) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 8781623037976501747732) (lf 7449731143) (lf 7449731143)) (lf 17114783975)) (node (node (lf 1543675923) (lf 128657088397396) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 7527172407557188288576) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 8781505964177399201848) (lf 48934106488855) (lf 48934106488855)) (lf 3244321)) (node (node (lf 2214846487) (lf 864776897878818844) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228145) (lf 9371909876321398472788) (lf 35738356228145) (lf 35738356228145)) (lf 53332689952801) (lf 3375445)) (node (node (lf 56628540153895) (lf 981902372551442472) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 6125057699778824273932) (lf 48933166964805) (lf 48933166964805)) (lf 61030076604459) (lf 900822189384204346))) (node (node (node (lf 81000834017446539126980612) (lf 125356540198966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 9372062981116543303732) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 7969849208440028119066) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140204243271870)) (node (node (lf 10182981046450943836164) (lf 136354072559706) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261812) (lf 8043744292016778559552) (lf 136352328261812) (lf 136352328261812)) (lf 66526426882133) (lf 3522861)) (node (node (lf 35736342749213) (lf 8412724189696705167388) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033730115) (lf 1008923971792142422) (lf 5033730115) (lf 5033730115)) (lf 15369789603) (lf 3342687)) (node (node (lf 1333096279248805924) (lf 8264952087519248678956) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 14564270277) (lf 8781478918390379118604) (lf 14564270277) (lf 14564270277)) (lf 69826572574767) (lf 116558702215196)))) (node (node (node (node (lf 1204363) (lf 15033172008) (lf 1204363) (lf 1204363)) (node (lf 1351104630041640972) (lf 8412670155297269645356) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 6125057704176870785044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856716849)) (node (node (lf 1187979) (lf 123158187999296) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1035927977370370102) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 7969885242734605287460) (lf 14430150867) (lf 14430150867)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 774704900767809564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1417373) (lf 954873079682203720) (lf 1417373) (lf 1417373)) (lf 136904298930377) (lf 3309887)) (node (node (lf 11208532131) (lf 1008905279020367912) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 5682263784414951669772) (lf 117111747322053) (lf 117111747322053)) (lf 13208400242012121219110) (lf 3342703))) (node (node (node (lf 1613957) (lf 126455380754476) (lf 1613957) (lf 1613957)) (node (lf 7449468967) (lf 8412535051706494795828) (lf 7449468967) (lf 7449468967)) (node (lf 114362968260748) (lf 7453250299084138692628) (lf 114362968260748) (lf 114362968260748)) (lf 2023543)) (node (node (lf 5436219409) (lf 136352864600136) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 900822187572265018) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531272257522401300) (lf 6789194546121779052586) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326231)) (node (node (lf 1279039888305635348) (lf 6862999529118679597084) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309487) (lf 1053952271484534856) (lf 105015911309487) (lf 105015911309487)) (lf 53332690034775) (lf 3244363)) (node (node (lf 55528357404677) (lf 105560632983592) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768226848774) (lf 6125012663782550487052) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407143297191) (lf 10470121500))) (node (node (node (lf 106507) (lf 128654940913716) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 9150503893848021368884) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 7969822184643240591382) (lf 16040730831) (lf 16040730831)) (lf 16577781943)) (node (node (lf 10403094675) (lf 119861129461846) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 8412616123096857378880) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 7969885253729721565240) (lf 119311441649815) (lf 119311441649815)) (lf 3195173)) (node (node (lf 4228112411) (lf 7822320292945868685340) (lf 4228112411) (lf 4228112411)) (node (lf 12953575609) (lf 1026937270790029396) (lf 12953575609) (lf 12953575609)) (lf 15101264080) (lf 3490133)) (node (node (lf 88859811120685952352403462) (lf 1026943867054456872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 7969732107153134878732) (lf 114912455614661) (lf 114912455614661)) (lf 131407411962059) (lf 109960491827272))) (node (node (node (lf 112711552835717) (lf 139650191573046) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550840499) (lf 8265006136212335362102) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 6789140497428692369440) (lf 123709085556937) (lf 123709085556937)) (lf 1040497)) (node (node (lf 954862087519248530) (lf 128657893703776) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629402) (lf 981890279399964736) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332287332425) (lf 3375413)) (node (node (lf 10625756950164884652048) (lf 1026906484464451612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 9372063002007264231514) (lf 13624729795) (lf 13624729795)) (lf 15772442787) (lf 3424613)) (node (node (lf 90067113590792198824411146) (lf 8412535047308448284716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712329) (lf 8781623033578455236620) (lf 1712329) (lf 1712329)) (lf 110621361578709332299202606) (lf 125354795368476))))) (node (node (node (node (node (lf 155659) (lf 139648446742556) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 8633941012189639344172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 7231817312605183361044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773485231)) (node (node (lf 7527046286980775231620) (lf 123157785346106) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 9150485880549023481910) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 7674611236765148987428) (lf 941365585509941392) (lf 941365585509941392)) (lf 991297)) (node (node (lf 10256777044238822162438) (lf 136354743648356) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015911211163) (lf 9150593972437638709312) (lf 105015911211163) (lf 105015911211163)) (lf 12691900407449987498056) (lf 3522869)) (node (node (lf 123705863938193) (lf 837764092583575592) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 1035951067114553440) (lf 1613893) (lf 1613893)) (lf 1603336999258325028) (lf 3408231))) (node (node (node (lf 1597603) (lf 16643981352) (lf 1597603) (lf 1597603)) (node (lf 11611185293) (lf 963864885774172204) (lf 11611185293) (lf 11611185293)) (node (lf 44535388872717) (lf 7305649324896429572116) (lf 44535388872717) (lf 44535388872717)) (lf 811091)) (node (node (lf 1695883) (lf 136352327729216) (lf 1695883) (lf 1695883)) (node (lf 93696104730989123407855654) (lf 8043645209526441345082) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134467) (lf 7231952430489609371686) (lf 14430134467) (lf 14430134467)) (lf 3244303)) (node (node (lf 120409073901723) (lf 1026906483658653724) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956087) (lf 9371909869724328706120) (lf 69823350956087) (lf 69823350956087)) (lf 1117015867454554312) (lf 3342661)) (node (node (lf 12013854883) (lf 100063074762792) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 6493920523659648335884) (lf 125907840311429) (lf 125907840311429)) (lf 15504007335) (lf 3424627))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 9371783757939645825076) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 7305739396888977145876) (lf 5436465223) (lf 5436465223)) (lf 7986798679)) (node (node (lf 1319057) (lf 13691125836) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925158) (lf 9371900854828492554298) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761551708308) (lf 972870984309342250) (lf 118761551708308) (lf 118761551708308)) (lf 3326235)) (node (node (lf 10805813403) (lf 9150395794262824747036) (lf 10805813403) (lf 10805813403)) (node (lf 7084410014100092207262) (lf 8412724216084984234060) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 105785658228184424664121374) (lf 3457357)) (node (node (lf 810742502000967812) (lf 1008916274136809512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583378350274) (lf 7969687071156861091852) (lf 963883583378350274) (lf 963883583378350274)) (lf 16711983305) (lf 15033171979))) (node (node (node (lf 1269899) (lf 105565330604086) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 8412724202890844700724) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53331750395977) (lf 7231844337501482516506) (lf 53331750395977) (lf 53331750395977)) (lf 16711884985)) (node (node (lf 14161207443) (lf 14362214486) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 9371846814931498893376) (lf 106115288719541) (lf 106115288719541)) (node (lf 972895731106496662) (lf 7969876249829001691198) (lf 972895731106496662) (lf 972895731106496662)) (lf 3457321)) (node (node (lf 10805829787) (lf 8265096193911231774748) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1117009263874408532) (lf 106115691323553) (lf 106115691323553)) (lf 1859683) (lf 3342681)) (node (node (lf 126456052433063) (lf 1144039658134208552) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027399367) (lf 6789194529629104635916) (lf 14027399367) (lf 14027399367)) (lf 130857656139946) (lf 10469310492)))) (node (node (node (node (lf 548883) (lf 12482723880) (lf 548883) (lf 548883)) (node (lf 8633913991695749628042) (lf 7822320301741961707564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206375243971) (lf 6051252713483388846100) (lf 129206375243971) (lf 129206375243971)) (lf 1144045712696983726)) (node (node (lf 647185) (lf 136351925076026) (lf 647185) (lf 647185)) (node (lf 1387139475112869924) (lf 8634040096878999814198) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5839167571) (lf 7674638258362913259556) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 100066162565266) (lf 139653412798566) (lf 100066162565266) (lf 100066162565266)) (node (lf 1532077) (lf 1116998268758130752) (lf 1532077) (lf 1532077)) (lf 136903762043093) (lf 3391803)) (node (node (lf 1008894837821505680) (lf 1008900880973791272) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 1144037459111051360) (lf 55531042086981) (lf 55531042086981)) (lf 15369789605) (lf 3391851))) (node (node (node (lf 2483134469) (lf 102266124582956) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 1008900882047959084) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920055308) (lf 6494001592850987663380) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023651)) (node (node (lf 927837191354318986) (lf 117661166649416) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015777091751) (lf 7527172404258653405242) (lf 105015777091751) (lf 105015777091751)) (node (lf 8043744303020015894674) (lf 7969822193439333613606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178773)) (node (node (lf 8043618172539944263818) (lf 7379472334386467536924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 8634085142770878251080) (lf 106115691405495) (lf 106115691405495)) (lf 1558295504352788506) (lf 3260743)) (node (node (lf 1351717) (lf 1144016568389681192) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 7305577262904345001996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959) (lf 3449251))) (node (node (node (lf 581639) (lf 112162266251316) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 9150449850652492824628) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 7969849205141493235732) (lf 6375989323) (lf 6375989323)) (lf 16712130791)) (node (node (lf 14027071633) (lf 123159530176596) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 9371972912422530613306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 8781478938181588418608) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 720662262378037388) (lf 9150422815860589019164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371810785588483047582) (lf 9150621000632472748108) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 53332690018385) (lf 3244369)) (node (node (lf 8412526040113556504708) (lf 963886874261880872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865442498) (lf 7305631306099873546252) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16644882632) (lf 98963563118599))) (node (node (node (lf 42334217805837) (lf 117659958689846) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 9371972909123995729972) (lf 105564995944592) (lf 105564995944592)) (node (lf 101553310987325458780586000) (lf 6789149501329412243482) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826438225983)) (node (node (lf 1220629) (lf 125358956118106) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 954868681635692608) (lf 105565532897460) (lf 105565532897460)) (node (lf 1777753) (lf 972888576495386698) (lf 1777753) (lf 1777753)) (lf 3260715)) (node (node (lf 12819095707) (lf 8634040082585348653084) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 981902374027870294) (lf 869299194036617376) (lf 869299194036617376)) (lf 15504023779) (lf 3211615)) (node (node (lf 31339370061863) (lf 6862999537914772619308) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027399365) (lf 7453313345080875483148) (lf 14027399365) (lf 14027399365)) (lf 62129856929895) (lf 102265050841116)))) (node (node (node (node (lf 1204357) (lf 14227767336) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 7305631310497920057364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372022478413690945710)) (node (node (lf 647199) (lf 116561118134336) (lf 647199) (lf 647199)) (node (lf 12416622757) (lf 1008906379606097974) (lf 12416622757) (lf 12416622757)) (node (lf 5839151123) (lf 828752497698340900) (lf 5839151123) (lf 5839151123)) (lf 3318163)) (node (node (lf 963870386419851410) (lf 16643981424) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581213) (lf 918844282663174216) (lf 1581213) (lf 1581213)) (lf 123709622493385) (lf 3522875)) (node (node (lf 2617548835) (lf 819754091852234792) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1144040757645934694) (lf 117111747289283) (lf 117111747289283)) (lf 1892455) (lf 3260783))) (node (node (node (lf 1155205) (lf 119858310889516) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 1116987273641852972) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 7674593213570546450452) (lf 114912724033677) (lf 114912724033677)) (lf 1859763)) (node (node (lf 5435957261) (lf 126457259802696) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 8412616119798322495546) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522516036) (lf 7674737338654227218470) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211543)) (node (node (lf 18143888236557) (lf 8412490002516081475612) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117047) (lf 9150611991234194735176) (lf 140200686117047) (lf 140200686117047)) (lf 14698496154) (lf 3424585)) (node (node (lf 55528357437477) (lf 981890277923356712) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 666609716973174796) (lf 56630687899719) (lf 56630687899719)) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 1638532) (lf 123157382692916) (lf 1638532) (lf 1638532)) (node (lf 35737416622125) (lf 900818889037381684) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 7969732112650693017622) (lf 7449862223) (lf 7449862223)) (lf 17114783959)) (node (node (lf 1812111379) (lf 14227996756) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 7822320312737077985344) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 7453367412465659838520) (lf 47834326425623) (lf 47834326425623)) (lf 3277089)) (node (node (lf 4228128799) (lf 9150449837458353291292) (lf 4228128799) (lf 4228128799)) (node (lf 35738356228129) (lf 1008922872280514644) (lf 35738356228129) (lf 35738356228129)) (lf 6510338081) (lf 3391829)) (node (node (lf 88858040197222780681601030) (lf 1008923970718318632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 6789140486433576091660) (lf 48933703852103) (lf 48933703852103)) (lf 1630363545429098570) (lf 105562445316160))) (node (node (node (lf 81000834017453136398098442) (lf 126456051843126) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3557187619) (lf 8264979114614571089974) (lf 3557187619) (lf 3557187619)) (node (lf 114912858317001) (lf 972862188216320026) (lf 114912858317001) (lf 114912858317001)) (lf 17114775742)) (node (node (lf 117110136283283) (lf 139652607492186) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 8634040102376557953088) (lf 1531963) (lf 1531963)) (lf 53332287348809) (lf 3178801)) (node (node (lf 53328528777233) (lf 8486511165991677591580) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 1053959968065929302) (lf 5033746499) (lf 5033746499)) (lf 15772475619) (lf 3514795)) (node (node (lf 1400875) (lf 810742498443296812) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 7969849200743446724620) (lf 1646789) (lf 1646789)) (lf 69826438324327) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 15301640232) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 8634031084182186917932) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 6272631656766815633428) (lf 1679437) (lf 1679437)) (lf 1657386792661942320)) (node (node (lf 1302673) (lf 125357211287616) (lf 1302673) (lf 1302673)) (node (lf 34638441930791) (lf 1053942375879884854) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698586323) (lf 936838888755429412) (lf 14698586323) (lf 14698586323)) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 810733698323644444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864793395117523100) (lf 9150539933640156676168) (lf 864793395117523100) (lf 864793395117523100)) (lf 1008925627905638600) (lf 3350935)) (node (node (lf 11476967587) (lf 98963563118632) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 5903624713299868942348) (lf 125907840344261) (lf 125907840344261)) (lf 13208400238163494748198) (lf 3441009))) (node (node (node (lf 10000375941) (lf 128654404042796) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 819754095744565300) (lf 7449600047) (lf 7449600047)) (node (lf 112713499443340) (lf 6789194534027151147028) (lf 112713499443340) (lf 112713499443340)) (lf 8523817079)) (node (node (lf 1187981) (lf 139651399532616) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 9150485882748046737466) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 7969786166841337839658) (lf 119311307530437) (lf 119311307530437)) (lf 3162395)) (node (node (lf 1279039888305635340) (lf 7084360458003596869660) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866551) (lf 9150639012831959007304) (lf 140200551866551) (lf 140200551866551)) (lf 69825498701915) (lf 3260747)) (node (node (lf 88253503491431971867082756) (lf 1116998268757737512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 6789095450437302304780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870067985174806694) (lf 1138728))) (node (node (node (lf 221195) (lf 12080513076) (lf 221195) (lf 221195)) (node (lf 62126769446953) (lf 954862084565925940) (lf 62126769446953) (lf 62126769446953)) (node (lf 13893198023) (lf 7969849206241004863510) (lf 13893198023) (lf 13893198023)) (lf 16577650871)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 8486403099391829803072) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 7674755362948341383224) (lf 135804250415255) (lf 135804250415255)) (lf 3227943)) (node (node (lf 6375596059) (lf 8265042150715703230492) (lf 6375596059) (lf 6375596059)) (node (lf 12953575601) (lf 9371972926716181774420) (lf 12953575601) (lf 12953575601)) (lf 15101264032) (lf 3539285)) (node (node (lf 127005875298467) (lf 1035951066443415592) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125765) (lf 6789149493632830849036) (lf 119310502125765) (lf 119310502125765)) (lf 131407411962027) (lf 1117002668079775816))) (node (node (node (lf 6346382602072256233604) (lf 105565599039546) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 864791191529979958) (lf 12550856883) (lf 12550856883)) (node (lf 114912724066449) (lf 6789149504627947126816) (lf 114912724066449) (lf 114912724066449)) (lf 1040481)) (node (node (lf 7822230220957683957892) (lf 15033303136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414162721943142426) (lf 9150566950839874437184) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66526963769429) (lf 3391797)) (node (node (lf 87046201075363972919820304) (lf 9371972895929856196636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 8634103170363527299168) (lf 14161600707) (lf 14161600707)) (lf 8634112179769926238370) (lf 3457381)) (node (node (lf 90068884478223274941366282) (lf 819749697698054188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777865) (lf 6051207677487115059220) (lf 1777865) (lf 1777865)) (lf 110621361574202983892762670) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p23222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce238bc7210e2d1c1e39087068deb1c8437a46e98e421ba2367c7210d9d1d763bb875c8e931ddc3a446cd8eee1b323c6c7a10f251e2e3d0878a8e8f1e843a3477f8f421dfa316c7bb0c591e163dd878c8eeb1eec3c2471f8e3e1e723b9c71f0ee91d9e38f87668ea71c7c3a947278e3e1c9a3b8c7730f351b763cc87708daf1e6436b46918f6e1a4234ac7b70db918b63d1862c80271a5400946938d26004a348c69100251a3e34780129bf30be40ae823706551bde02686f69af303640258d789bef011407c4d578ca2355a6a1c0691a8535160348d44844301a4110441580d61052043c065010d020e0328082882f01ac20b441b80d6106a107c069041d081e0348206841301a41044d0180d23402106c06904190206032808080ff019403f408580ca021267ec06719f904b6033812c8257019c0954d2986fa34a268cc03b1a31347e0658d1e8edb00f43b64df584a63672370c1690dc137ce2bd80289be308746f7c7030de71e843794a4391aa290a6ebc1691bad1c6635c87188e3b1dcc38e47418e3e1d0235fc7b50d7d37b634581809bd70ff42ae4de9848609aa6f3c169015d1bb637682009a0701a46814de5849a185a354c03b00a9026e354809a9bc700dc6904d71806e35c26f0c03b1a4134f601d8d3c9bbf034422d80ae9bbb00640284ddb87da01526ebcdd7021d37660888dd7802e348202dc03d00b5375630e847082f70d640bd4dd38b5a078a6e8c6c10e55373e20f84869b9b1e943c34db19b6206026e5c3771b6d076e0ed809a8def08d437b4dc981a2371a39dc7b70e75371e0348241015d106603584189b8b154c2a34dc38cde152a6bdc09b1af6041220ec06b0839370612180ae9b7f028c056826a9b7b028c1364dbb8e9611c2356c6ad013536e604f80a904d536de2ea840a9a23155468847b99b0e0ef2351c6a30135082e10581d88f4b1ee43d2862c9b6b0d641334d658aaa11d20edcd6503b51c6e3cc871a9acf026c6b381809aeb004c04d8d750d211c963d487248e671c7c3994d539aa636826c5cd8b01351a96352809a9a23026c23a8d110d4507f617c81fc9b6701840fe46ff8f721bfa48ac67b12291c3e3dc870e9b631ae436a4daf807234826d6c0cd04d936ae3a9871f0d41363e121826c844b019406182251b1d1a6634c87529b53217446ac8d501e220026d3c24303c11b9e38187a10dcd1aae355809a8eaf1ee43ab4da584ea0a426d1c27505f9368613a828e9b3f05bc1a8414b8182052a6cec45d015d362605f8d888c27028c30942b182e20ac26c9c2751b251bb604d8d750dd91bae3da86ea9a7700ec69d4d9b819636661fe80589b2f066c2cc81dc8dbf1ea436f4d958096026c6bd810a9b270a3c6a682fc8e1b1eec38646ff8dfe0a3a34ec7b70d3936462c28d6d8c5a35b43bc4d8f808201fa6c6c7b70dd935966b286de9b171a8c3da869a9b13019401b807e9b0f1ccc34cc09b0d321ab2353c6a7013536161b9809b07761a9c396c7a90e591b8e37187730e61360e1bb84d9077d1bee02586fa9a3f00ec68f4d8180720142081c04b020535fe0358459015d35f66bd809a8df71bec04d46b98f521ae26bdc6b91acb1ea435346fb8d5234bc08146978d2e1bea0a5c0650296359235ac7b50d691b163cc86c49af3056c08146c18f6e1b02394c7b50e5135de04d86c11aeb1edc3524d7386ce0d326b3cd670da104be033812e9ae302fc02846e181b6043a35dc6bb0f321b826b7c6d30d631edc3584d6d8f761e8a0e8c06903a135ae34b86e28f1f1ee43c742b18562043a105c6e301361a5c35541d18496082a0e4c1c9003207426b4c3f500ad04c603381308def066c0eb413181c604c2131c26301361bdc6b3c7b50d45359601f807e9ac706740f04d61849e357e0ce81e29abb006c01381c69a1700f46854d5b80ce04c21a5c67b0d0628e21a4c34b01520d226acc39d098935366a6870c9aaf143c33441a9834e06a431d4d55823604f26a9c7ad1aa31ee437f4d4f8ca60bac33447098f761c226a6c7bb0df9352e24884b88f4f09cc0ea82a68ed31e9c31647598f5e1d62364c7690f761b226a4c64d0ce9351e3dd87688d971b2c380c7af0e0115fe01180250afd351612582069a870924104449b874a10e2245c49109360e4400987230f6a1a3a242c4850146122a6a0c4f31a7f123c25b4221833e08841034d3d8192014269dc3ff00ad13ae1be84ea9a7301ac22f837d083934de06d80f89a6b169431d4d33814602ac0c74053818e014a698c72f1a5f1e6435d4d2d879216942d7863a9a57029c01441a38342068c31d4d2988be0f1a693c0cf07f6014a692c62f0c6a13a2691c0c702d2063a690c0c700a11db606383f500a5064e3da876c8323064c04f8190955b282c1878aac9a3f0ff402a4d1d8c9a19a268dc64f0cd1346606480549a2f0fdc02a4d15819a0db41364d1388de1ca4688c7b50e95343e123861489d701ac22f841489cf13ac31884e69a1b13a4273865b07b93426035837b1a110f7622d83dd06f20f22685c0cb07e2014a684c43108b21052683c45b07ce0f1a682c1c5038600a2681c24d041534060d282068ef71ee43bd4cff880614ba23dc47b090602ba67ec0eb025933ee67d8b5709ea2dd267dc4f909fe2d4a67cc4a1094600a267bc1a5049207a216dc2db05ca269a67ac25d0435) (q (ReplayFast.packedGroup 6 0x142c76a855f1dca157437082b9093a139426283dd0b6618ea3e9c1830ac11e563c286fc8e2f190432186450c4a188434286830d0e1f4c3ca87170fae385c1908a9f15f23bec1988a9314f239f408c82fc95f3385c1908afd14fe39f419f811905fa2aaa54fce170dc60c8454f8b0b14fe180419f8b0d15560bec17e81fb0236282418e8954953f385c37183211df60cc454e8a790c020bec17e8a9f03f6046c4ff831d12951f4e3e98a971df62c123e9c7d30faf2a4477d8af88fa7385c37185ed04a63c1c3eb8efb06762a743e986090c0202bc54f818b0bae100c5458ae9890215823ebcf071c2e1b8c12985ed16161f5c53f86090c020d1419f80af161a2aac2eb85d9080610040fd8ae91412120403d843c9e0f1b8c2f68e171e120cdc5858afd0c0238c47838b0c9e131b8c2f68a9d152618047188a9f1e0f10042eb47fd8e0e1ecc33246c990b21ff407888d0827f1b2409f4f058caa19ca781c49d1e03197c31d4eff8072015a77ec38d1d9315ac2c146238c4618947644efb8cb20cdc33b4ef9894a14cc3b284ec9def127c2ad8535028639da3c8c5711c021e442f247498e921e021d9c56b0766175a77ac5ef0ada175a779c043010d3bc62b585851cf339e43c14eef8c9a19da776c1b70b1537360ea8dcc9dd71734774c5151d753b9e2898eba9dcb1274771c65709d11f8634187e09dc311f42b24edf8bda19e276ec75d096d30166098c05026e2ea276dc51709893b663bf87029daf09cc1484ed58a1639a2769cc0f026e2e82768c1b7189d3b3e2b581fb0bb13b3600a809d00a13b2e03580670a6d176e20185da9d9312e4763c2911d8b1c1c3af4e1b814a386a761c5a30c753b060fd82ff0bb21e363c687129d7f06dc7414c4f8ad616125fbcc4f02722fda75ec4a50a713aee3288668978b04ec09a8bc497a704e45e94c73989631cc09c8bf29d7309240d281e2835b010c04141ab835606b431d4eb780c208b43554e1f86f2387a75ac59907793ace06c8d7a9d6339f420e4eaf80c6113c3514ead8572043a755c54f0a913aa60668ea782d602ba752c46307993a8e22d84869d43067c1034e9f804a15e467c80fa9d3b1a0c33d8b429d373a6474d867d0d022c3a74dcb990d162c4a74cc6830cf61a1c5884e97894a397274ac42308422eb2749c0cf01822eca748c52b08093a3e2de81e88f7700cc3dd4e8d8bce34e2745c0d501b22e726bdc04b1af515e62bc865d0c753a261168199042607fa743c0ad0146078c00c805484cf18741334e8582da038c08b476588be1d926bec1551afa042262dc16f060e092c1a3426f860e3512134c26f014209a2150ccaf0542316a741c5690b093a0624784f1097139fe3ba87789b2315a46c84e7d894a14d2080c0dd025503f6080801701f90e761ce84cc9cf7127c2624791849a08823b2c37d07910ece2c187650f210eae1d5801b076539e6383828e9cef127c2634e758eae1dec2c18627096d39ce24f84ca9ce3197c2764e6f8cbe0b22736c49d099139ae1d184cc9cd312742634e6784f60a6a732c3a50b2935366a68da49cc71d643884e618ae2179272fc4110a65397609285349cb7127c29941878c6214ca0c1c187030602ba72cc2530c21395e07881409cab067c1044e53866219da728c56b0bb5393e23086109c9b12442974d9f84960c1c6cf4e4b809a1cc43968d6b0d4e00240ec4e4980ca03040574e478512391600b81c687bf0de41ef83c69b9b37342ce4e4380860202720c69d0e5538fe02584d90efa34c4085432b84620d641954e3d8aee179271dc037010138e60b680e3025538de32b86749c6b032468bc03d1a2d38ce0b6810e9c631294299414381ba059c0a1812a9c5f02dc018842700e938b6095812f01d614ca715c0c91b3138a61fd805884d703441354df38afa37ca2dcc5b30b7218ea713c6590ce538961c0837f0c751bb6030823705f21bb2711c45b07913886068826c9c3f0f841e44e1d88921a8a70dc01d021d38660b880ae9c2f195c33b4e158c0a19ca709c2b11c23005c0284e0f848e09aa706c0a9031938260668e089c1714a408f4e09848a09b2703c50d093a3562702c373077137d60b88df48da705f4039869d0da5380e16082b90c7538062b885ea9bff1acc34f4dfd84ea0bea6fdc42700e5372e06580509b87199c17941cd804e07326ddc45b078d36de2ac817c9b6b041435d81dc9b2f0de41d64d8389b2042a6b2c6a31b751eee25a80f48f5f1ebc1a347b785ee0d1a3dac62d0df91ebe12986728f530dcc1dd47a3829a01fa1a4c3470692094c371c6570ce50b3638486fc858b0b1431982cc89331b8c1dd420b809a082a0edc04d03b5122e24c848a83fb01840fe47a1889235923cec2311b691e6e0318db68f33018c6e5479388ae370a3c4c04f1b2d1df62278d8283af01340eb407580ba01d203cc05d00f107fe03081fe823b017c08e411f80be047a1ddc04f077501c602e8070880f018c20343b9809e0ee21dfc04f077d0ef602783bc83bb01340ee41d9809a0762085c04b021504160258104820f012c083410980960422202c06308091026031840880e70174039407780ba01da100c0610401102e031840a8ed31ebc3b447778f5e1e2239bc7af0e6d1d963d7877c8d271ea434947398f521d92359c7a90d651a8e3da86a28d1f1ed434747218f6a) (ReplayFast.packedGroup 6 0xa1c0144fef90ce0b544084fed8d12245a7f5c68d0d1222925accb59087d3fa621f80c509113f9e12082089fcb23fc7f1c68b11393f8634188fe9fbf0dec20b4fdd85ae21ca7edc67d1fb319fc47f4fd7836a0a3a7eac49d0a1e13127d7c1a3038d39e624e8fae8c4b189473c4fbb83763eea7d7c50f1f5d3f4e012801b01f1268e16b82e3134526360dd898c9fa3196c31d4fcf893e012402284ca9f9b1dfc75f4efd871a3bf476ecedd0f0126260dd81b913113f2e16a828e9ceb0e3c73a4ec9871e3b243ad84b69f93030403f4fc789b22eda75ac0c91d693b1e76384bc9f8b06e44ca4fc38ca60bac1634341871e160a093c12706823f0629a8fbf8c6219da7dec7030efe3a0a316c2730c9218b24f5c273051d1d2616f89ea8b131934339442d885a1d242c44ec98efe3b2257ec38315f93eee0dc898e9f7301bc2164fb788c202ba4acc6310a690b3615382cd1dad255e4ab868712b126163c087830e0e1d744c282929f6b11642ae49858c5612ea4abc9850d02255a7cfcd511f3d3e2e0dc8e829733116420b4b91867e2e3e32c8676971b0e3c69f4b7d86fa117c20b4b6b8cae18ea5b3c65b0b7d2d6620e845908812c06035802901f23e2a57fcb010d0219ec57f4b0196021a1c5be4b5796ae1a243418b5896af2d5c3428b6696b72d6c33e867b16cd2d6e5b4868316d52bce579867d0cfe2d5a579cb690d122d6a578caf30d022bc2579caf30d0e2daa583cb07171e19f433d8b8c971f2c1c5c7868317212c1e33f86890d0a2e62535cb0714d219f45354b078cfe1a245394b05960a1a2c343868d17192c1658386850d062c12583cb0f0d122c1a7c7cfb50d0e3e3a7daca750d02293a7d9c47f015d3ec61c2841c9f5f19442724fad8eba1e027d5c24d0cf13ea60b680e302590a463d68d510eae0a4431584b89f4f15ac7c04fa581e2201a7d1c4a90c75256633d89589f3703c43f84d65817a35922cdc3b70b352c46588868b0d1a3e6a588cb110cfe19f45824b1196221a245844b0d871a3502525ca4b0d161a345344a4b94961a245264b0396061a343458b8a96072c0c3448b0c9f430e7c2ca4f9f85ae3b5a7cec167015d29c6538867d0d0629d25c1cb830cfa2e027cdcb8f0d022c126bec04b1af93e6607887fa989b0b5c171880c98273124609855518993cf679e84bc95e319ec5784f97834a09241074a7194e619ec5384f9589fa13c44574f938d122d8a7c8c67b10c53e3e33d8a508ddb05743764d8788a6361a038c0b900e13d1e0598f469f1b031c02c4ee580ba3b92133c0bd04cd3aae2248eaa9c7f058c71f4f43805e3d0a75ac2431e312c2e0af8b0a9d53115475a4dfb816e37ea3d0c2451d5107f611b81fc8f3b02ec3d0479b81721e723ccc4510f351e4e22687988f1305943c9477d84721e22155c04f0ef9069e0d382aa9ec711147b14f4b805a3d2a68ac2471a293d7e0b4811087bb195c1ee4f1581c63c526f4c0c91bd13a3e1288e8e9c67038c7194e138192384a6edc0c91bb5092e2d38f5e8443092c1104d01849234027c5c37b09953e262ab817c9f0f049429b4f85837608727c1c1890ac13e060dc85849eff19347bec5190cd13dee19b8f069ef3090c0f347a381821e8a155c2ab03c93dde0ce81e49eeb38947114f738c720b2a7b8c0c501093dbe230824d0bc218427b6c19703da075a57cc19b15f131b632b84a509c92fde02280fe97a72fdc63a4bc7978e2f4c6364f6b819209b27b4c099012e075c35d81089ecf0fec5744e3b817e38ea49bc931126e0e3c4994f65893e14d27b1c375084210127b0c35106160d3a6a1c5ab1e1d250e0d28d42925b03ac2988d5a924f031c78d491f8af6103c2f2460f8c1e247c49681b9126d247e0da81b71285183e48e89270376247a15dc06b05860aec0d4863b070a00a2306c60d015a183a7afc62f0c6a06a47aec24303c53d6e021807e9aeb017c06c815b1ae9361e02f804f09a2057c6c38f129eb30c540c64f5781923c6a7aac05900ae028c00d83c683b316640ec4071827601c27a9c14501013d4624884b69e8f00b47a34f17832e3c5a110c30104412f8602e806317c12f1e09d8135178d3d3e0b18f4d89b20412684c4311a1239de73b83ac80e308640384f4b827602cc0394f498d661b0a7a3c13b0da52f3e01680b3179d3d1631a84ca9e87086403a4f418a8a1dcc35e46998d3211ca79fc14703193cf63af870705293cee35e87730a913ce631c863309d93cde1b5855e9e6b066c1054f3383760a54798ced90b153cbe187812a9e2f07ac78b4f2d8c0219d26ffc72f0e5a34bc3538007020931a62e885cf0ade16525e7c13b1bfd2f0e5e18c6902722f3a5e1c13b026a2f0a795c37708093ace0ad8eb29e5306ec2c54dff80e637fc07a4f278ad2160a3dac7b5051d3c960dc8f239cf23a0a790c273037215a474186491ad93c7e32986689e3b3b146d24f1b87fe016278cc05100320782195c15706553c5e117820a9e2b05b426e81109e270dcc1ea83b89e23065c0ecc23d03b12ba601b8ae89ad300f46b44f0f88c60f22786c8050fe20b843f54f0b886a3c261bd84149e0f196433a4ee5846602d43534b0b8a56047a085c15b01b2042a57ec3850c752be611a81dc95d302fc02a4a9f875201142ca4149829204023ebc18b15d11b8623085dd070a105a1eec6e31c2e))) (q (ReplayFast.packedGroup 6 0x303409b8c1a980f301c09b8c149807305c09b8c089797300c09b8c10977f2eb45d18baf08aa065c1b983d5215128f65e58135177d279634189e493fb43c451e81b513f943c60dc81b713d943be72280f8856b079c0f182b5035143b606c8104a1d7037c07c50e982de0c1c71650e7834a374a872c1ab1a89438e45e90e18d0622ea86fc09f0156121a7efc4591fbd437603788429c53005c71441cf809200a41cd81ce87eb05cc01e83f50196159428b805697f3112c22a8bf89c5300941d74db182aa36c4081426380c208b4109826287eb05cc01e8d0b00aa0fd42b247278e4e1a826dbc0cb1c5125de05d8db69293252449281d512ed436e0d2824903c1432686481e701ce02a40874d8f8192363a649c0e31925436622f837d079d435e72583bb21ab002c008820aa1a7115c2ff50d184a2079a867c17102293ed67da85328c4b03c476b46218c4218920e7c049039d403e31c900ea19b151408e86c10edd37f62f381f71bf9432e19a836e9bab059c0954035817a3752009c375006a004a6b9c16b1ae543260d481e4a033069c1e79019004e0ad40f250c782c6134c84850c588a63c4a861c44709aa3c4a860c44d06ee0ee285fc0d702a604726c1c1631b0542f61b983d5217712d41c850b9818a116421980810036105285bc5710bcd1cd63ab873499a70a9466950b59d023692859ced71d033b1474050b1864219da857c5e1082d42b631b862f059542ae7a2859480e300b403842678466099a7a1c0b51e853a7e0138e9e9bff012c6ff50a98b3212640ec50a782aa4242852c64d0ce6094c77750a38caa182c33a50a1823614b284fc0f11b4942760678d9ca137062c8385099881a14ca844c67720e30cec19c80ae8c27028430945bf8bce34042df443f80ca01ac21f5065a0ea3e8a807c63309d1020e05f80828b7716ec31d5001892212ea7fec32510c9356e1418d5a829f05ac0a74ccd8cbe403a660cffd211240048384cbf905219fc40e421b83f6086a506ca0d09ea140456c47958f2a176265ec2f5191532261d2844097d30e6c25084ca97c732f4642821917c52f966608ccd042a2fca5eecbdd197e2fa410b8c9097bb2f74109821917c92f765ee821519113c0683a8f008247048c8324f01894a3c0284bc241040d332e01e8056992705b40884beb99962fac10c8c929bf700c46fd508f8cf6423a84ac16f1ab539160118e44a11f423c4314fdd9fba215a849c105000e1a8a848c0d50209423e1718828a11b0e0c20a508785960b1c0b88110894f421c7d184a6a117093c0f15089a002212a30bc2530c2d3ace26c8eb2a10f09ec7804ce599a6338c3378ce4a10b048429a50838cba420683a863aa0ff06d40f9507d836a368283dc2cb20f3039c31d4fa38cbe3e8a83ac28120e9137e26f84db0c7541de05080a30c2d41d614180289f2b09440f14a75915a13fc4594a518cbe12a4141863a8e9318e416342e191520b843a48a7485c30b8452848df8646224229fc53f11da150c46f44f79f2a13da29ec8f70a7a23aa839c2890c753ff64308ffd114d41c6172880aa0df229c43d82d9104d41b6329906c81bf037c070863aa0db0a0c163506b85be22a2834c27504e629da833c2df10391bb60cd86ec99d7119c6755065895a14d2675c38909fa33aa831c4930a5d1bae37586d0a0c31984582505f8d0633ea82ec8cd09ea237282dc4ab082d416646d867d11ad2de633e891a94af298427d8a5696872de427d8b42a0a7414c34586811231414e452867d115128e682988d8943714044654a0f941e140427a8a10941f286c27d8a0e941b2b5c27d8aea94132834340867d1411283651c868b1419415e2798852a0ab2c8c33e8b26a0a722f427988e8a0a340b4453504f9e620a3a826c2d5104d11c63a984708c871c5c332463f8c7e190c5bc504b8c7e1914550504988fa1572823c6610ba141161bc83caa0871a0c33d891896df12442478b6e93ab123c4ea504184e6408a81fc7ad0cc940f6341868711492bd6248848f15e940c61c79030931706e44c5503b8d1622ea2cdc5ef0b3511ce6d58472a07306242af5037923640d633e8916a06711f42914ee18a3a3b82818c38d163140be1c68eeca05b1a2c48b4b13890211e405749a393462162312c6250b090e5e1cb84ca8e931d245894d6d9ada3a0a813cdab08dd33d68138cf4a0573eb47a84fef9a8e40123dac27305ae1ed25cac68912092e0e5c1867f0d122e527f2cec5097515060dd85409f8b0e3c1c68b16931b0e3445d480d9fd63f923b4c09b0dba151239ec1b91319192e139864b0ed11a4e34984510e7a10122a0cfc513f114fe29f854111b90b4e7f782d305be2032814c56b0bb1409e62786f50f0540960db880aa04706ec77850218ada19242f7901f83aa167280ec46115fa10727d9c4771f65406e01384aea03338941e750179f5a162a80ac6551ca5404e3458b7a89ef13dc456500ba01622ca253c4a71a09044e0738112a023129c5b5500f894e18ea806c6b10e55402e27988de89ef13dc4654fcb84e606d47e54ff38d0a3fca804cfed1201401e32b8e52a00b1244296500389fe1404459500185c20b8c4084fff920222f427e88d89ffb0b7c4134ffb917e19ec45e4ff982220b127fbc64d1ca53fd623085889fe71a0c5344ff18c8a190c51d4a5194a20b944d04285850a) (q (ReplayFast.packedGroup 6 0x165c86084cf0176013c0318d75176e05642aa84d90d46026c5cd874b0dba1e7434a8c930c3a02840518b9d17721854295866b0a8d37061fb8cca9aeb08ac116822f04662e945d190e7177134861e98d1f975a00f4709472b86b6060234ac44708de345c74a41bf9bba028c1f680270b620f22083c453176d00ae1b68ba3045e031c02789271a2e2ed45d68373020e2ea46f08d2100b22e8401583fd032e07ac5d98447017a430c6ba872b0e622e746c686951ad6075c14e82a5175606fc1b28c5b1749041e11781ef054637045d08d1f1766430c39787311a5e35ac083800d03ad370615181971eda3da437287331e250db60848bb9018e09442d681659bba078a084c5ed02ca2e6c0848dc1174d0d9e17b8350821338d45d68455229a249c5da8f130e6235ac3978d2f018e34f45d0836d04863ad414e826d06ce2eac0b0810886db0ed45d18bbf047a16640cb81ed03ba2ea4152836d1c122eaa6e0c0c71a2e2eb48a68455124e01645da83d107fa3c4c5d9872d0c3a02f43a7914e82cb031c0b28d999b322eca0b2cbb9018e345c5d6837302d2453422a83b522920ee439786dd22a22e9c7ab8d3d1a422ed45d080151b8202b46d6836717562edc0b2866f1d5537066e08dc717462efc24c8ba4a2a32ee422a914d018e345c5d6837322920ee4396874f124e187405e8bb5229f11d42a78bb6a29b133c7e38b9b1bb305a46ec514b802e014a8a4c3d707a62ed43b68baca28f084c0f58264925b0a7419a8367065e2e7c49681551d16040a8a2c37706ea2ebc5d6914387c6016a79ac0611e6945060f5913f974244f468f8bb2a27b166422a80bd0c3a34ec6f08bb5173e44c41eb874f0e5a0ef489dc4d1176d3f7e2cc84550e5a1b7c1dd801103b1384e1e88056886310c47ef4c6788622eb2110c22f04163c5c0cd8ba104422e925fcc5fb083e174c20b477d82be2eda24cced307a238d45d683ed07fa2ebc5fc859906e6126471a8bad0192018411e804d0b321df422a8373053a375c5cf913b1752384c5d5805907a20ff41dd8c67176544ee14e8dd7173e38d45d68373009a07b45d08d191a3e0f445d983bb01761cb489cc6a7200705645db4fff847e112c1e383c9099e13742cb8bb7176a19bc0b285fd1d561b743cb4db38b320dcc22a83be837f066410981bf1b6635366a68da29d8716a47614c0587c2350a554cfff14eb29d48018503119d28f63fa87fb09fe201246fca3d180922a643388df1151219e433887c94fb29f41948aa88b3f15a42cf51379f4a236a89ac4e30c751fa641a87e901e220aa899c15509aa0422898c4470ab20f5c23a512f80360f2207fc04701fd44b6405881701e21f9a895cd7b1bfe3ff600783b890cf3ff44334fa59f4a218a53bc325064e29da894c0e90255449e25a83d5115926e64cc8989137141f6189831701f93f4616a88129da7032402c4e6b90221a044144def893a3f423dac6450f69303624784f509712f1e5e38c0c887f0e9421f4dd18a2e39aa631c217042a3082217c06f085d18b62b684930c59303e7698c0097932f246318139181d300e83e8def04352f0e5e18c028763130c1d84c678e66319a155c2ab1ba22c2a892c027004a0a227a2c3a51e8a3992891c06900d63802890c5750382399288fceb90496179a88ec6850d062a5a88dc21f1b1129363418a4ca233211c88bc86d01e21fb288ac2e3103d299e342881c93eb03540b18104933b035408341cd933a299c0db89f4809301240e683b09f773eec51481b513b91c2e314828e8dff1bfc38551138e521d82888c2e711f5443e42f867d10c5427670b86e30aba157c19c833b21394436341885ea2172c743418b1e8e471ca43914d13888e344c8604437886e390a599c6891665441e43081bb120d441627f88fea17b03c4492453f806642f229ec53f0a7a240a87dc65d059d43e613a81fb05fd2d9e5b383c30ba141fe2bb85e6a03f192480f4fe38dce41fa6fec7750df933d62bb86010bcd0b9e6fe860111fa43e4173887321f623e440e8cf5220a442442b4dfda1f2195433a832105ce21cc47f90fb11f2207467a82d10d162274176833110ae221c0dc91091b4223f437e85770e1a37f2173d0fb11f2207467a8fe303720b9a7f1ccf51fc60b9e42b82e905ce2c127f1c8ff220e23f43008f7b1fc5441e87d88f919ea0b4462787830e0e368444388ff06163f8a67ad0fb11f2207467a88570372441c47e8c4f0f061c1c884887322160b7c77d889ca21723e440e8857037223fc6d08887061e0c2c41c81c904d2227412e8c8aa21306e416a82731de1441e7f090f5120133d640e88ff21f623e4883860111fa0c4c44e830d0632221c41c81b703f633d2883cfe10b122402882c8ff05da3f8a881c6550c0219ca87cd0f911fd440601f8086a1ff18047bd50fd818e063a87dc8ff0b8243e63418900a1ef0e942625065a0ca00a287ac6010b11280e0ea8279054d27be2aa817e810700dc0414987940627bc0dc89869a6f127473484c5008e34da878ced50a16319602384c4947b43c451e813918c943ce06e80e10a6943c609d8a3c977b04ec09a8bbc8e9318c43a450a9833a0af412781e098cf055c05d86ac983709341074c1788b60f325e6c55d019e157a5e0cbc1027204d45e64bc1978204ec6334c0398062eba60acdbb1823006c02a4c0d976a) (ReplayFast.packedGroup 6 0x2e947cb8285047e2eac18382bd01da12b41978233174e08ac1a68bb11b7a10721a6c025003a005c0df823d177208e45d28f97050a08fc5d58307057a03b425484ad17360a745ce80d3176e14ac26c8e3f0bf22db2117c28301c60af4117423d837e08ac0118dd2846b16d42dd422f861e250c18441bf974608bc5d38091003a08ac7048ba31b0a2ecc11a8ba5045e2e9c11d8bab047a2ee4046822b01a6008c0488bb7037e1b1c1a88d73069a083c14e8283173e0d4c1b185df0aaa41ec1608db117351b1e11a8ba504760c045d541bf847a2ee42308bb1176e36145d98235174a08ec5d58099012a08ac06980230cd6181410782f7060e2e742958b0b0d8e1dcc2a38555037d361611e8bb9012211746e34d7d8ce618bc2f24d658b120bca688c4610bba3ac2633cf6f174917d60488110878317d4013801907821f8e1f683c88783028c1e080548beb009c1f683ca856f0564688410b847a13642cc810a832f15540ac8baf088e0f440cb83ff176a319c15b85f10f39065e2aa815902e62ebc1b9844707a236d4232809107761cbc39686dd0e9e1e741ff8bb50ac6134463385450bea19bc29481971b0e2eac03087e3173a2e942738307026124b62318091048e382400a8dda8ecf133c294854484db091c6ce41979b6a013c0158e35173e2eb40ac83d31b0905966ff83b882a3032c02c409181220f446be40919b1e2ecc8a88d8f176605444968b9f01222eac0b8816f17363a2c5db85551aca2ed426981050d7a1d4c3b3879d0d06141a048cd8f176636d46cc8091125a2e7c0b28ba3009a054411d809b0dae2edc2aa8181013e02a41a9835904da2e9a048cd8f176636d40cb8baf02ca2e8c055806300be02445d88b9d06fa05b40b78b9b17562edc00684cf09a60f1c1f58bb4925b363c5d98db502ca2e8c0a8816902ce05ac4968b9a9b6b02ec0df4d998b2e065c5d783ed032e2ebc055809f18220f220cbc1971af90ef61e98e04832f363c5d98447032e2e6c0b68b9d00be05440b28ba3009a05a45cf80bb02e22eac11d809b0dba1a9c3968bb7015602a41e883ff176a134475583bd1d5219ac2cb8615177124b65d58b9d1d1608ec152892c832f065c5da8d65813e3c6a0cbc1bf1b1e2ecc0a880bb0ab2065c35e86b90ea61b546f69130832f05945d19133032e35926c7c3fd1afb027c02c4d65854a2eaa68ac20f083a0bdc70547b9817206fe0158b9e832f05440b8816f17363a2c7a68bb682cb059404f819702e205a45d58bb7173e363c1598ba900a20d5c00c88111a2a3bec5dc866f1051065e6c7829d032e2ee45cd809f015206fc5d787b90b2e078c00c80271aca01520dfc0a9037e16c40f141979afa34520b2c09f01523c640b28b9b013e0acc5d4805100762e840f88197174d05960b28d8f815207846bec019013e01420b2c1650b2e16b42d88bb9175e1ee604f8d17175a0a740158b9f1b3211541b980bb07a61ee41dd8bab0e5e05bc6978e8b1b062eda0b2c09f015205926b2c02b173e0ffc68b8eb507fa2ed45d68baf176644cc69890c29a2b02a46e94c6789a243142a486dd0e5d2efe26c83bc8f73054411f84551f8e1ee2496c05f0df51ee66ff8d7d00c21aa60058ba5077e165c75c432d853a07820eec463079d065e0ee81971765077671a8bad05662ea40158b9f057a2eac1ab9153053a0cb42d881dd07a62eba196c0c9048605920eec5970b6216b45d78bb9088e0dcc11f83bb0e5e1c6c0ee832c876b03346f3436d888a0dd4203424b86fa01ac2f6861d174e16c41258eb91ef243647808e8c821300ac5cf80bb076a0ffc1fb8bb5175a2efc15b91310c3a2e9c0848d8e856f111c3a7872d22763c4a0ebc24b057e0adc31d8e35175a0dcc083802b173e1a541e98bb107761cbc697892d1b1d065e1218e2102130c546f4402b818e075c5d78109177200ac5d382471c1e0c54136402b924e2ed408380c71a2e2eb41b68ba302122ee46ba914d1e2600ac3988b9b1ad6375c14e819683af0fb47c641978d52065c0eb8f6d03d62ea468a8ba68d5337845d045fd8b2e17f45d98249174a090c5d382511772012c11580ad01423adc6e487710e5a07742ff85d5176216c45d783bd077e0f441b98c67090d17f61248ba500c2090c5d382511772012c11580bd08961874356871f0bfa07763378bb6801b058402582a500121a9c6ca86df001a0772004c007001236d21e2cbb90c3a455405e84cf0b2e018411580ad01421ee43548ba3049e2eac1e28baf009e3594356841f0e661c7c1df85fb06e20ddc2e9841717610f161e28ffe9acb08ac050804f1aca0f4c68b8bac8f73133c2cb83d107862ebc02787b88d53018478b86a91741042e0ee86bb0215359630e8d64a2ab2ee422bc457176d454e0aa815717360af45d5507981ca41e28a8c449176d453e127802301d2453c31d8fa30cb607a28a7c023049e16d40f14d11889234428a4c3e5176544e62e9820ea1cf00ec5d081eb1da62e9a849c74f0e961ae48494f6987da016275ac3ed0b623a1c1e44e13802a01ac04e8bb100aa0ff45d983ed0d2a2eba704c0c9015d37765ce82f70255372603082370d4d371e1178235174e37245d246959a4202ec027844500c6371c5d38d750d2a44e26e3cbb71c6a3a5405d84450aaa11bc3a7872d218213447ab8bb48d2b11141bb872d0776)))) (q (q (ReplayFast.packedGroup 6 0xbdc0af8d77161507760ee8baf03b22ee42288177003a024408180af016205745d580991746038c5ce809501a600941e78597046907760ec8bb901322e8c2cc823c83b30774081861501220394073815d17560acc0ec8bb103ba165c2dc823d175d07662ee81d90c750ace0ee810302ba2eac07380e51d86185a11ec177003a024408180af016205745d580991746038c5ce809501a6113411acbb7009a017c0af81db01360a74362835105ee2c2a0eec177003a024408180af016205745d58099174601340718b9d00be039c072809501a60094011866b0ce218ec5db815f045e2ec4227852b01361ab436286dd0e822c2c2a582f7099e07741078ba51e6a165c30841dd8ba615dc20581dd06ee2eba0bbc10301ce03940128177175e0fb46964177803a02440818099174605dc5dc91411c122e9a0bbc02501c603940738103003a0244057809917463b0c11a80b102ba2eac0268b9d00be02540ec863b176e057c356874102ee2ec4117c5dd0495076633882c11ec105de1bb852b0816174c308410382ba2eac04c8ba3009a038c5ce805f012a00740518443037e040c0bb81d9175e08bc5dc8df508c22ecc5db8bb102be14ac6908eaf01361d2c36e855308ea19f42a3422f974a450424c8ba683b302645d181bf02062e9422180a3009a038c5ce805f012a117c2318bb717622ee40af852b0d5a1d048a2879882ef02645d181bf02062e940718b9d01ce07645d7845f08c62edc29d8bb11772057c29585d502ee276a0ecc22f176602645d181bf02062e94221815d175601340718b9d00be0254069809103b22ee42308bb71762057c295809b0d561b1436e8d6b16161bdc17b829d06a219ac6e241d98886038c5ce809503b108be0df8103174a110c051815d175602645d180e3173a025400e845b1bea2ebc5dc81d9976e16640af8f34837f36d45d9802b173e02e47158ba68207038c5ce877d088602645d1804d01c62e7402f8095002e026c35586a70d5a1b146b5872d0e82040c5dc822f08be2ebc2cc81bf00220dcc0ec8bad228238d45d341bf8886028c0df83ba845f038c5ce805f012a110c04c8ba3009a026c36286ad0e82040c0698023176205dc10782f703fb2c2c5db41bf87a201520bbcbb10886017c04a804d0d5a1d042e98e6102ee14ac5db41778886009400b840b08120ddc1ba841f175e2eb41f083ae8207110c069802308c611845d78bb7176214ac58583770205057604c8ba3009a038c5ce805f012a034c011815d02ee075c11786c5037e110c23184610d5a2ebc5db8bb10e8214ac585837705f207f420541bf82ee039c0728ec302ee075c0718b9d00be02540ae80991746013401280e501ce08d43568741045e1b140698023176e08f45d8852b16160be45d281bf0bbe174c31d840b06ee2ebc27181dc847b2e7411e824b8a6a107211ec04d0ba617843768ba4846b2edc229844f175e2ec40ee8d11226908be0bb81d701c62e740ae80991746013402f80e701ca0254012809b176e11242298baf0b72452478741d7803a02440588db5015e11745d9417781c62e740ae809917460254069801d004602445dc81d7016236d40578bb308b611645d78bb717621664337852b02ee1e5c39f90d30f2607f62e981bf174905de6da8bb3176e11645d8852b011e1b1436e811d0a8e04cc2a681771a662e7a0ebcbb901c62e740ae80991746013402f809503ae115c04d86a70dba1cb40fe84cf045e2ebc6d98d1f1d5108be26780e3173a0574012801d012213745db8bb50cde1e2475585290a562ecc5d88e231f6613aa0fec0e3173a017c04a815d01322e8c02684570d5a1d0435587711ad600945db81fd0b322ebc86c83cb1a0e2ec41f08bb30a563d8c5d641fd8cde02645d180950046024486985d3037e2e9457c829d0229075e04881d70cb6197408a41d78b2e2ee40718b9d02ba0c8404c8ba3009a039c0728095002e008c31d85770ade06fc5d2830903360be40eb81fd0422115c79a81cb174206dc5db86750cde2b3a0ebc05f012a034c3778d8d0d8a1a9408f845508a214a45d78d39176106fe107830f041102660718b9d00be039c07280950b6a0a7416182bd056618ec5d58ba902ba06fc5d7804f013208d42bb8bb9045e3e5c22a8ba503ae1aac38e8df906a60d541ab8ba71b5a2e7a0ebc017016201420dfc5b501ca039c161863b004616dc0f14103881603b617b9138812b025411e8bb88133008c0f14095837e08ac01181e104662e9c11f8bab012a2ebc0df822b00460af45cd81e30b2e38ac0eb8bb2812b0cbc0df80ed176202645dc823f012a2eaa04cc02500463a3c2de85dd050617e204ac22b037e008c0f0801d045602441198ba71bbe2ecc0768bb108be0cbc11c8ba50bc606fc04c8095011a034c0128017053a0a0c15e82bf1f4618ec5cd83c7095a040c1e884eb0d7a092c20f847081db0cbc0df822b004610042dd82830d862eac15e80ed1c7a078a076c0250b7a0774254914f01d91b0e141832f037e009411f823717722e942de85df0bf33e8c0ee45bb837e08ac2dac02303c10cbe0df822b00460cbc0f0434d96162ec2197c1bf047a2ee411c8ba51f2e08fc5d58307173a009400e8017050a0bdc069829d057a2e6c07684ad065e2ebc69c8bb717622c2c36186b91af10cbe012801d002e06fc11e8bb90472) (q (ReplayFast.packedGroup 6 0x2e6c0b18103175e136400e8b9d01d603a404a80d30046360c35e873301da3654030806300162e945d883bf060e165c7cb81e90bc60afc31d40ed8046042a04dc0991746008c5d5809b01da1ee45d382430217047c2cb81e281db2eac0768103175e034c0088b9b0136360c35e87330d7202645d1816309b200745ce80e9009602540118d951b92002c5d283bf0492165c09481e917720b2473786590cde1f92076c103175e034c0088b9b0136360c35e87330d7202645d1816309b2012c04a80ed1b2a372435440ed803a2e7407587b9174e090c15a8597023d026e04c8ba301362e9c3dc829d00222e6c0b18103175e136401181e50bfa078204cc0111736026415281531755026604c8ba702062ebc0858bb90b3203b40088b9b02c6136404a80d3023e00246ca415381322e9c0818baf02162ee42cc80ed00222e6c048829d05462ea41b18d65069d03b60818baf00222e6c0698241048a2e945d582a501da360a085c099174e091c0858129803a2e74012802300c2018c5d281291761042e04c8ba7048e075c085409980222e6c0b18103175e136404a80d30f7200ac5cf8099177235ec011806100c62e945d8815302bb178460d40998f7200445cd816302062ebc26c80950b32450404c4153803a2e740818baf00222e6c06982f7060e2eac1528d830e320caa094c4610bc2083c094841c821700445cd809502c6040c5d784d901a635ea04cce4b21aa0efa00ec103175e00445cd804b012a017c0ad801d174e02643dc8597176e136422986ad0e662efc1df83d106e601366658bac803b01345dc80111736017c0818baf012a0074048824703ae042c05780d11766111c7598bb6821701345dc80111736056c02f8103175e012c04a844308c211743568bb1176e2ecc399810a813301345dc80111736056c02f8103175e012c04a8ba70f7205dc35687330132118422e8bb1176e2ecc085c37709b234841dc4099974e1ee40088b9b02b6025402f804b02ee1ab43b986a51b1a02645d1815305462ea41528bab053a042c0488bb702ba2e947b080991746066c0818baf00222e6c26c815b012a0094048866b0a9614a42958bb1083a174c10082f706ba0d1a0aec103175e00445cd8091009a2ee45d3810b02a60a7404c8ba3054a2eac5db84d9003a02bc3dc815b012a017c02581770d5a1dcc35286c101a600940ae866b0a9614a42958bb10bc210720aec09120ee0d442f082f70699054e0818baf020e2e9c3dc815c82171ee40268bb901322e8c0088b9b02062ebc1298bab054a06fa026c099174600445cd815b00be040c5d78455009a054c0818baf01322e8c0088b9b048209145d28bab03360a940858bb682a7040c5d78099174616640088b9b01a6007404881d902a602c46da87b9023e02bc5d98ba7054a0a8c22c8bab17522edc5d883630f6e0aaa0a9c103175e115404c8ba300222e6c0ad805f02a601360268ba682a700445cd80991746054c1518ba9054a2eac1b18f6a82a7040c0a98bae83b3040c5d7845501322e8c2cc80111736056c02f809501a60a7437d811f82062ebc0088b9b01a6007404880b11b6a02bc5d98459176e38fc5d840998046047c04c87b91eba2e9a04cc11f02ee008c04c815c82ef040c0838bae823f040c5d78023023e093c0bb81e1053a06fe083815c82ef165c0818baf00222e6c069801d004602440588db50f7202bc5d98ba708b2369c5db8bb1053a38fa08fc1bf1756169c2d6811f02062ebc5dc815388aa054a0aec103175e054e0088b9b00be056c06980951f8e365208fc103175e2ee422a80111736056c02f804b012a034c0128023053a026c5d387b903c2436c35280ad174a1b0417c811f0a52179c20e81fd1761040e1f6801700ad03b635d8af88137090c011832c81330a740f2405181420142008c01101423842026c7b90b323c5c89f401181c62e743be801d0122040c057804d173e3a4c0ec8bb9076a2e9c2258177016205745d580991746038c5ce805f00220882026c1d91772115c0718b9d02a600440768bb103b22ee40bb801d0122040c05780b101322e8c026805f012a034c012802301361aac362877103b63cd42ff8ba50ba63452008c011175e040c01285970fc5076e0718b9d02a6017c04a801d0122040c05780b101322e8c02686ad0ea600445d781d91772009433581db0b2e17c41e483d107ca2edc3ce8bb283b702645d1804d01c62e7402f8095003a024408180af0162026c3628011175e03b45d8817702ba2eac07380e501a600940ed8f35053a2e941a882f7023e14a420e85e30c76138c2d783ce802303b45d881d9177205dc00e8091020602bc058815d175602645d1804d01c62e7402f80e7012a034c012859908aa00ac5cf815301361aac0ed8e4b04161b143b88bb704960a7400885d3077e17fc2a1866b06ce047a076c1d9177205dc00e8091020602bc0588099174601340718b9d00be0254069802308a207743358235175e16640158b9f02a6026c3558f350d8a1dc45db8ba5161603b42ff423583ba040c07380e5004a08d41e786551a6908d60ee866b03b22ee4228801d0122040c05780b101322e8c02680e3173a017c04a84cf176e057c295809b0dba152a0eec1d91772114400e8091020602bc058815d175602645d1804d01c62e7402f809501a607740868351176e) (ReplayFast.packedGroup 6 0x38e473e4325864a368a1c0c6850d062dd2067c0cf0701129e28b904889331134795436d88420db21a6c0d106990ef622383bc88e313448624463826a42fa22bc49d21e104c60b68130886f031421b402180423a7a141c28320f51156145854088a30ce47d5432d865a28e2221c2d72099102e7a0909081830304721440981823d4a1e2c15b21d90f063188f72868311f41cf8438849f093c0f342ab8ad20aac7d68340877f192450143bb8a32131a1dac56f1cc90ec624e84e4870715a480f438188ba02421b3ce1701221b8a1adcbcd090e15721acc0f109790d5e078813c86ab06ec74143538b0a3b64180434f99862fd410a8cce869b1174244432f836a06dc536428981ca0a22196c32d09f6286a196c8ad09ea22ba195c4f72016233a193c04707610c267228bf6860309d414942d99f7a0a52161c2c90596093c00642c1849e07a215fc63109820a6433442bb8a86428215ac27b094d076e19081da8567129472f42af80620e443938072855b06ec3bd8d510e161612155c4f1171909fe7e28b1d07162d12136ce631b45099e3308b0684cb3f6448c4263a076224a126c275209d092e2d690d0849319543048672848b01b410a8be2848721a416c8892848338941e3423d8032008c07d42358142383204bc7ff11a603c442d408f8a0a1d8439c87290daa0ee404b808f02f90886229855109a20ee48898504841f195433b420b8f5e19da100c44f0aa215120fec9771ade1eea0f7c44f1d2107862ec878d05f5037606e812c83bb009c103820d049a247a0ecc1b903b20a520e5c023002e072a0edc1f705f5076676c858683af06e477841bf888210f41bd841c834f0cdc70b419b80d609447db419788fa11020c0d05f1202236427888e882ff09fc6ad41778c6218e41644157876e16820a9c0a903c5053e18b830b025504a613a81bb21f207ec7c281390525047e24e90f6821703c478e84bc821310442f54103818a01fa075c6370c5e0b1a048c2531d4d018643388a9064e0ca443f404d82de053a01dc0bb1c3900d6306861508c217aa015c5550a9100762d58ea4802316042e6400d8352078a004c009177200345d783ed1a86006c02b400d80222e6c7e3802b173e00445cd8d9b176636d40488ba71aea00345da83ff088e055401a801d225500d60488ba71aea00445cd8d9b1766111c0158b9f02aa36d40068bb507fe002c0b2801d87a60132006c44702aa0f5c26a800d001644aa004c091174e35d46cd8bb31b6a00ac5cf801117360554025844b0c3a00245d7801d176a44c426a9092803b2ebc6cd8bb3006a2e8c8a080ea801b0f5c08540099b362ecc22585ed01222e9c6ba8db500562e7c0088b9b02aa0fb401d810317460424030806300be2e945d88b9d1a521d942678597001200345d5829d003904265db8d9b176636d422580111736012c0488ba71aea00ac5cf81550d5a1dcc1f6861d0aaa1a6420f8109176234a43b384ea8213366c5d98ccb1d29040e1f685b11d6a3a1c0d383c107020f3466681e48077366c5d9844b01222e9c6ba8db500562e7c0088b9b02aa012c5d4835b176e155401d86d90da21a5c351826700c2001c0f78ba51b622e8c14e90da812300ac5cf8e13019202445dc810300b102466cd8bb300562e7c048892d023e2ebc34a8bb0820738d45d68d9b176600ac5cf83ed032e2eda008c0111b362eca01dc7b90e5500460158b9f200600ec0088bb6807700ac5cf8bb10d2a04245d7401180762e9c71a8bad00562e7c709810308ca0044048811f177204a41f684dd1bb60df45da85631d6a0f644e390e7174504a601d8ba71c6a2eb4064802b173e065c02c411f88c2091c7044011802217d2084c03b174e03247b4403b820635d40158b9f0022024401d8baf02122ea41ad8b9f1b6a11940088091022213745db856308921f1c3e28d6682130fb402c8f55021e015c05184e1055a006c696403b807637045d6410380562e7c2aa8bb68077111c0278d7500562e7c6da801101220f4c1b9803b07fe34ec0888ba1176e133c2aa83b902061cb45d486a703e21f3201dc37307a600ac5cf86951762111c0278d751b6a2ed42ac810317520d6c01d818117461b5436881ef1fbe1a8c86b8bb900c2165c6334103809e00ac5cf80110122044408782b1099e0a745d583b906b21cbc39686d70e361a9c0bf832b00be04cc6ee403b9aea00ac5cf8bb50ab21a545d8837307a6111c0278db508ca0d6c081810b173600ec5d081f102122ee42d690d11d72454c1318ba48217055426a816480770044035803b033a00a41c1802b173e024485482bb17563ddc6b190db022e055c2d683c51749040e015810303e22e84083c03b00ad040e2b289c681db111c1e987a8806b0ffc0158b9f0d2a2ec42238f5700b235a402b80ed174e02840518bad0032006c398872d046618741e981e30ee21d3c01a859717f103ae5d7861d046600ac5cf84471b6a03ac5d1913d0b322e8478886e50dbe1c7c37c85fb04ca1e6c8a385d304222eac5d2830103a103ae1ff80eb0df21cb4076c44700b235a402b80a1175a00641e9837303c6165c1dd40eb8c3a00ac5cf82670f360d4c1ad8bab17520abc6e1409b8ae2165204cc37918090256068826c8023040c5d78107176e008c04c8ba30136093c1968010803b3c146cf401181322e8c04d824f0022))) (q (ReplayFast.packedGroup 6 0x42723dcc31304c51ede3448b2a8f630c5413147af8d1222ca3d4c68915691b6636c8c4e8f372cf487a8b388f331a3459847978d121e5a36cc6d90f050bf619082fc8f2f1a2c56d47938046406a3b8c77115791e363188e1521190d4e0dd80f106a51e263448b1a8efb195479647718d062afa3b3cb1d0e831a2c56b473f966a1a2c56e4735957a1a2c5514731966e1a0c59a472b810e3bcc020809a8213104408490e90a6d1c9e58f9031166d177631a862f0a6617743394287909a06ec45a427d850e09f407c471f9d9617e238ec6070ce91c6e29186571cfa38cc77c465d860e04ba271c4e30cba0f3a38cc4d90c111c2e06d81108df741e4088459b8ada166a37ccc7d192e155464a46f78a3a353a37ac447077104a63bc87830e1a1bd438381288ddf127c67e46ed8d0a2cc2373c4610ce507367dd81cc8dbb1b7460746e58dca04e409b8c188dcb002409a8bd08dbf019c7ce46dd979204ec09a8bba8db31bd410d46cf80de0022365c21317ad0d4633983508d8f0d64078854082cb0594571868315c90596343868b1681002e895800b02c91b163428b808d87096412f8a3680eb1114211846f1b5601d235dcc4f0efe1ec432146ab8a2e1332354ccf909951a9e66690648d2f12d4110469589262bb2255c4ad095600a212ec9e9132609744df44758896187423a40ff97ee03fc2ca457d89f6239a102c57d040a179a336c4f511ad185e23090ae8c130ef47208e2e860b05bc18291288bff321c5ed8215191d161e6a9866488ab11544d08557836e06e44fc45498cfa252a296c80301e2217a21ecc6300110f1669883c487cb06ec79141f58dce07d21abc43d1eb610e2192c4f31a821cd41ed42ef88ca158211dc0a30156063211ac343214505d625180f8814b43dc31a8e6480bf0e7c2e7403180be0bbc01889010d1a155a018c5570d1a08ec02f831d061e0c642ab83e50422404c052888706ae233c08d84cf092203c48338235213e05d437e87051a8e1c34366875d1c9a14b41928e570976113c21280310b0e15240c9869a8aaf017c18a889d0aae08ec2fec3151135155e18a82ef0aae1a2458745578d120c5418c831d0aae0294577455787ca0c7418783150bfa1fc40788d4b0eaa1d7c6a386cf10fe046c6aa8557200917f634483e5063a0c3c18a84ef0bfa3aec16889551556046c11a909f0aa23fbc37e45fd85de17d618a88a68bab3b146a544fd909a215c27e88508b7b292449f811b14810296328849d0a1e02922dac50f023d14ee34485b287cb0c5418c805f14950d5e345897a85f307dc67a42ef80be0c5483042e18c0238f20edc6011e0e076c83f42cf873e026a14ec6570cee157c136c16b0415029669b84e880bf017c277855f179a157418e8319062a17fc05280ab02d205ac1b384e7201e3a6c3288ee71c4a0f9471185b121f60bba11ac11b213e1b2c1ab422783720932111ca4712a203c4563405f80be3b5418e831908ae03e406d826d0bfa157206cc8cd01e22152030c5b51091017e18c831d01fa14ec170826d0476133c18783150bea15742af85ff046a02ac0b4816b0c12017c0308c5f17a6012c06c83c52172088c11384371a5e33a46628c9b19ce06640094061862a0c3c136853b0bea157418e855f046a17fc055816902d60c6411d82e10c12349480784e701fa19ac030829d0cbe0b3c2de82f919e6314c09c8bfb2172088c67785e5198e17546d442f98476133c18e866f18aa318409c80d5133a2ff435b90b904461b046788cc905f22c2a304d00f09ce19ac63b8c750cde018463c865f059e16f62de86148a770b84136823b063a0c6418783150c1217d42af85ff02d205ac70b900f1a4a23dc448811b18ea22a47378f0305a214ec46d460d893a1312304c26d063a0c6418a855f0bfe05ac70b88628bff2f340c6855e85c309b418e831505c117f624e8d0d098914ee7d2853a85c31ef417088070bf7195c2fcc673019f19dc2ae80cf0abd0b8634087f084db0b8434082e10a16144c11d8319061e17e42fd85fd01e21a1c48d86570cee0c8447a888f1a96046c13645fd8d0e23622fdc68710c117e61708513063a0c642fc8687128d17e618c8513063a0c5478682e10a1608ec18785f90d0e25b22fcc5f90d0e25ca2fcc5f90d0e253a2fcc53b0d0e178a29dcf1d1a950b86285851304760c7418c830f062a14ec3f8851305c2293452742e18a16225c44d80f10a26352c3aa875f0e1a1c1c43f82750236369417e82e10642385a29dc31d06320c54108866b0a762bc47c78aff0cf603c42488aad1a96046c3aa8d470e1a14b43368da28a7719ac4ab423b863a0c3c18a853b04763a6a2fac31d179a157c0b38f588bc7236440280f110c1161e0598074847739f432b823a8a770c7418783150ca2161c2f18e7d047719dc29d823a8b0f19442528e7d0a26161a2f1c3151621177e31b82c28b7709d477845b995d2332c2dbcdb7088113de27b889e8b67229441282df10bd14ee32f84a50dc639f433b853b068614cc2308e390bba39c42d986108b6b1fbc07888828b432b144a680f1148916662528e7d0cae161e71c84e8847705bc1054237847608dc650417991fe22940bc88028aa71b84299454b8e0e0c022a1c4bd1d8a0c022a0cec5052514ee2528e7d0cae19dc5b5816f225113062608ef889ef207c16f88588983) (q (ReplayFast.packedGroup 6 0x21ea45ccb6b202222e2463c1d50ffd22ce525890491572094344881c81b715bc06d446b917622ac23588b29187231c47f846911852a0e86d824b216d2676341899c918f119c23688c68bd319f45a94035806a179a151c5e70bd201ac6f940fb808e03ea150c685131d0a7e150829f19a6317214fc2a3053e317a150c2a1196929fe48988fd8d0a23f2513cd3f144d2966341882494ab0284054818e8e332f9462e8ce317e63374670871919b5293e7528588949b433c33b4a4b8cfa2422523c67d10f928e633e88da92af195412489570cee426c2b24a37871a405c5864a1fa1160b2a50dc469142f0e24192471f87120edc192443f8cb21c7a062cf45087e0e945f48b5900821aa4890807f0146031420e849a942b05dc32c8b910ce61c9c230841705f6284e012812a8ceb059452c4481a222240a0a5c14b00fe12042b2425184a219d249cc93901e2287a501c4a51dc527e631384ba93e32d4c27d8b1c93df18cc31d469595ea1a524f4c3a51ce51fd63fa84f50fed276e0dc89ea938f15bc6f749b99f36225a4c9c1e50032015a4c4c989137206dc4f8452d8a5a235a053c5fb014e253a3e9cecb0fa51d0632b89928e7f0c2c39f4475817a11d2015c449005508be31a822e8cbb02ec4e346338c661d021cbc16f0cb90e16250839684ab057c866424584aa0912100c159040100ee0ac803a80570564015422f870a08ba4e3c15913dd004e03180128b37191c2cd49bf910613d444249bd8d0619b23a0c6390e8214d24dbc38d0716230216dc68305b5268658985608d2b1a54575426d8ac209b433b47d384923c1430587d2933b21e416e8824932714442fc42db85b626f416e8a7e92e7385c1b2856292db1a2c4d9466d8cda239a4afc6550e3d13fe54b84ff15191f1634187c492b703c4606495789061dc24aac68514d1254622e8350929f385c72c86e2929b09cc53c49478ada3b024a1cc4d101524fe0228028925b03f4611492181e23b1a2a9c62f0aa5247e38b904a8e830c1433b45038a0623fa090c7410242082a45cc4a91a0922d607e80088b23385c3eb90708a1709d428542879d2e0a1a1a2c5910689154e31a85530ce51a1e3438aaa915f42dc7008605082903ee06f80fa9153039c1644881924226a408d89b690cf441446b480790521fce33e882488f311e42b047e5970e13fc5b040db8c5e18dc31a82c301b6044405481710fc91fbe75c8f950bcd1f962ba81e301d50d1625f863a82ef19641a28676801b05dc00647e38e7a266a3efd11510b11f7624f863a8fab33e4841433d858e0b2c19e8e188043006c01047cd98ca131a3e3c501109918fe38b863e8f8b1a144bd44f991fe13e447346c58d061b12306c0db0595150614190868a17123c078854109710fd6285860c827b0fd409e47bd82ca3a723dbc2df109904a62b581290b091ebe1398f228ba31ff414a413f827e14ba0b2c8bb0f5e05942e885190f533b34067479b8ef21e148144799847618423c4c7890f2f1e5c211842117d91e5e66b842717dd1e265f88cdf084a33623b3cecd20e11d1e30886788e83425433b40cf8c9a033c2c447359a06074433a404d8416013433b426386a61fca0b2c16504c60cc477785d08e2717b41908e3686a703c442643498c9a144c2fc42fb8a6a416c29b42ef871e256a170c6570981061e0c38672850f129470b908506910596143816505de0b8458e82fb0e7e1e2217dc76705c322ec143816505de098c39f87130e6a1d0434483151426257c17d841105c20c4c5968a550ad20d4a3a0c165050e0bbc131873f0f6d1c4e18b826285f719345098b2f0ad607ec33b8321066e2a0c13c82fb03c21c4c30d86f3043606dc4e3473f9d961f1a398c5690c8e35b238dc4110a6d0bbe17788b30d1222ea177c71b02ca0a1c17788ac8e4f38b429b42ef86b613bc45a88ab1d961ef4457838f0c9a19dc19d8b8d0eb61d1c17784298a6e0c5c71642ef8c9a19dc76584011fea10a484d82ee8e370594143873f0e362c7413f8ae30f322c5c1ad84ef0a262c8c2478b8d0eb61dfc7648f270f351c6e39f8165050e1e5c1ad84ef0a261d043458ad515b20e3c2478b8d0eb61dfc7938adf21ea3b2457041658e6a0a1c39887270f5205945a08b331df62a1c13c87df0fae1dc459d871b0ad211e48389089062a19e43188a170bda14d472f81191d822cfa3d4c1650d061c9c3988735050e1bb477d8a8504f21f743eb877116721c6c2b48479211241c418a86310cf2285429a8e5f0bda04647608b3c8e373bec38d855c8e4f442c39387a916662d023d4c7270d061bb2393c1650e620a1c1ad84ef0e4e2c5c5a087170f5239d481f47a99df62a1416e89c88e4f0a1c0b2835b0e621a0c58c872709de1ea478291030bda2cfc1d98ec90802123429947a99df61c6a1adc71f06b618c47da47718caa092484447358ee22ac455b87d5050e2af439a87c5155e1ea43e3c64d214a3bbc3eb833b21122c4c7fa85371f0638b23e2c7a9071e19343ea87bd0e3e2acc277848f1a7e1d6c3bf8f27157243d47648aba848309ec12045bf8aee16fa143c28711591ee6190877c850f22c42e882630f6222043dc87c51a3a13bc18b8833109a1fcc14380f10baa0c023e2c5d104c61ec444087b9116a0c5c3e2835d1a9218042e647c5906621343f988b9102604a47d347bd8a26) (ReplayFast.packedGroup 6 0x1c0c881877f06a9011e4b8834b055a06ec31086830f5a2b4c332824d09de0e1c1fa84cd1686011c0a581968c4306ec31045b79386273c330858111fa1a0c34287c5160e2d5c148832f19f633d486d85b6939f3fcc4e1cecd1386247c1a58983934e1a0c51082911275247e15686830f5a247c33284ef1306410a4e1cecd12e221747c881091302269e27789838bf626f24c0c6830c86297c53287ad09221d5c29684b892e31604330896512e1253613a894c92e340f40378663862a07222a9c49f0aa627ba037c06f20790cbe3318683223a28bc1978b8692d71a0c56487171336161a037c31300de256688682e314b10d56485835510811f1e3e3885092ab0b544ed422f88c208ba15bc0bb056d018609980609287284c5cc492b8cf644da037c31700dd24464ac86728ffb06e48848a791de101be18a806e8c8b1404148406fa0863bec03790430c8a24445338661037224ac19083310d061a143e2911d16962b2451787fd049a364c2778387071e046c5ab8e7b16f524ae0dc86830d0a4474884827311fa3c8c3be8b86922319844b28ff28c8b3b34322891120861954037868310820ab43d6864309de17e2488c66112ca44323d7c2f106dd0cbe0dd87ae80df410c77d80a7122224ac3308965061627944f4868314662e4c5a6897d15360cbc7e581fb00de37c2495d04322061912488c66112ca1a0c53647f9837227da3dad12515f9191605385df8cc2172a2bec6830a590b0e3458a0c821b04341614075816e01d2053c0a72079130632f84c0897b12f47a880d981b21fe2281c6350bbd13b624f8add0fb903fe06f80fe897705a416240a7814e3bec8214457a07240f21f7c3ef07e6157216ec6830a05029e05383172079029e0538abb12860b740538abb0af90b7605382d715760b74405435b938613ec4e7429181e2188c1488664814f1a0c43c84570d0612ec81e8abb014e274452f8b45062a25ac5b18a211f9601bc0da87030de608740fd830b1589029e55d868310be12ec3418911207a115c25d868309da200c33d86450c4a1c1c3d986650dfa351c1ad85c3014d19b62b687b4814f13bc48c80a70cd90d6e28084ef0cc22c5c7fd868706b62ca4803849119fe046c55e44ed8d0612ec81e8abb0f8a255431286850e06278c5a58b8b0de60c54517806f036a08740fd830b159112ee55d865b207a0c5434184bb0136115c55d8a3f151a13b433d8aa112961a1454b80f11516269c1f983ef070e40f439589ff036a01bc79e8bd709ea25cc54844bb813613b41f083f3070e115c55d86610d0a1a0c25d8b57160e1f145348ae1125633ec2488c6d16f512ee81e8315097524ae0788fe50c4912ee2768a5b0d0619ec04d83f30b860fbc1c38a832246115c81e872b14e212ec495893b1302260c3fe81b503aa13d4640897312e112ee13980f10c4a248438284f50eba12ec2468adf1f6a1594473891903160d9a56fc49111e529c65b089d1168a28844b581d5036a01bc5ea4a5b8d06115c81e8abb062a296c4a2872b13ee01bc57144ed8cc2173c276867b0d06440c55044ed8cc2173c22b8abb0c8a440c341866116b63fec538850115bd115e22b84ec95cb1a144fd499d8d0a1a0c51747fd8c8a1ff47e544579576115c1d18dd11db6128c01c80f888af40f418a899d08ad196e4a182dd0afb0b8c42344578d062aec361856f123e209457287070f6619942be84571daa196c8754ae59082217c7e5887894f309d453c46ed9dfe42aa281c5030dd92b7e33d8adf13062a843d680f11f3d2b8e07e852d00112b8688e82d70c861eb43e28d5105ae19843128b5695bf19ec3328aa105ae29ca56ed1290a692b6e0d590e5212e0dba56bc6830afb15f445d499b8d0a3f7244fcbc70f890d667a8835913351b0e33085ce8817058c20542e5903e0b9444f425d8d8609722dbc5770c022d9a235cd690b6d0836235820c95ab448c682809a90cf448c43345b79ae216da567cb13068619da566cf8d1b361592201c8f508062322505c683104d1b0e3618b0f0d86282a3cdc79b189d2b2e1cc8c6890cf181c30280ae8e271a0c43343bf877e1c4c1c14ac784f23732505c25b141507de17f8e4d03ee10047004abf83161dc255dc3132079275624889d4953b1a0c5c34a998d061a145644a7d8d0624124f4c683159903164f480c494ef017c2ca49f180be026a3c8c4110f211d1e05480ab06761d1a228c4511d4125961898961a07a41424aec4a516d5231685286108e3b0e24462446d88da11a44b245e58bd617943038ea085831a2c344889c84a32f04603800883d307a4160825088d7081c6a2871c825f04bc0b786768207230c235403f96b200fc081807f0872028c7d8450d89261432343c9f109ea14045914641971e05dc71383431c9e1c9a297c6830d0d143608d852e85c3166428682e08213177472f81091f7d15ee32086450d062a72191c32314ee29f2023c047007e065a27cc68309f1103e05681e885df25741778960855721bc436887710d621d4155887283bb15ec0ee840e86472b2c58483231531185605080a30c292ae633e8844956f16b42f34ab58cae3852559c2070069103e20785ea956319fc48744ed8d0a3f82274c67d10f10fa627483e909d92abe2368a8a955b21cc344887895573b9c2e74aa39c66139a543c905071a235a542c8790d06))))) (q (q (q (ReplayFast.packedGroup 6 0xa365308a73148a0aec4a2427f839a0b44773802101be090432986690a3a16042e6851909de09fc18e82830b0219f425d8165061e0e3477e84bd0eb61d54345877f0e1a160c2c58629037216f442e8a4105f20bfa13fc1cd0042090477d827e8507124424788dc84ff0b4432986690a3a13bc33e88bf0cfa0b4477382830372218a120c1cd05a2194c33485190352235c77d8a3881bf0b4432986690a3a16042e6851909de3b9c06f827f048222ec5b7838d096e1d6c3bf8eed108109062c0830d06260b2c0b2824904820bf434586951dfa281c1468af685fb18042df42cb8626160433e868b14122bec280828d836e28da13fc31311ae1a2c44b40df85a2194c33485190a3a13bc773858101be0c5c16385b30a7a06dc0d484910cfa12ec0b28a37071a214c76e8f288353214416f889681bf16040e482d10ca619a428c851d1dce03f406f82c70b6609a40d481b704b6308413f885110a628dc1a9427f85be26e206fc2d10ca619a428e85810b9a14642778ee70616099c06f82cb0a5a235c5b784b90eb61dfc4c6858a81bf160451c867d11ee3e9422a8d4b05061d7c560854b0ce900860e682d104fe194c334851d0b02173441286530cd2146413d85811dce0c6c28e831309de25b44ea828d02ca0e3425b875b0efe162c2c181af0ace399c31d80df004212ba146c67d0d16270213fc1cd05de0c740e682ef05a2194c334851d0b02173428c84ef04fe16cc285853d102e204c248838d1dfa0d643ad87550efe1c34345858b133226ec146867d09760c3c3be89a911020bf2177c2d10ca619a428c851d1dce0bbc18b85b310261a2c24a846c85df0b4432986690a3214747738581074216cc40b867d0d16140424a82ee8743194c334851d0b02173428c84ef1dce0c2c13384970596267c4e889ad074214b42a142679dce05dc13344978cfa115424b453d9036215416f889a8a770b7c44a450b83521f9a280c16515cd07360e6831904c913b6473888d0a16200a132c2651df60afa25dc82920d6218a132c2650cfa1a24481446d93660bbe51b89b485970b2c3fc8990859706dc0dd899e858b1f8c39e81b713e507360e682c5059617141688653057e160477482e784f60c6c11e829b0397072c164d0871ac2357c16480a902210b2e32982d10a3619a2162c1cd0b020b142e68feb05cd0b1e41882df10550afe29d881d113a0b7c42b41a98fe20b7c3f5415384f6194c334851f01ef054c07b82bf0352421a11ec23d02a7054c845860d210d054e16482c702a61c2a162c1cd16210a0e1c68a370b1640ac5b841cd86260c5c0e6427f9df6201a0f1c6530046078c141400d8ca6003416241cd839a3d5c6a742679ef60cdc2d686ba839b137c133830b1a9e07341ff833501fa1604168836f066e074486581c909de147c2358d7100ae01646db80170036028c09584170dba3af4165827f05de24dc23685fe839b160418582d109be0dbc19b90cb0392353c3298d570a36173427684bb039a11ac6db853d0bd512ee16884df09760dba276c6930b4e13b226fc9271a9d12ee19b8806839b16040e6867f0aad0a06329828103c612ec35d428180460a043104267862e099a19ac5010669099e6a78f5704cd0b2e2c5878115e61d7425e42678f4a15dc6a7865305a2099c2dc828103be137c16545b985a2099c6a787a50aee0c2c2dc8d450faa41fc2d58603078239c221ec009183e309c6158c25087a1822301c4db1c0516e6168892706dd0cd640481b91055099e6a787a50aee0b442e287cf0ca60cd41408266866b353c16887a50b8a147c2bb87cf0616194c3e883351a8a13b43ea85d70b7117ae0818c9e8b73351428f85770bce17ac3018b01003616e420a47d58aee2ada3e8c57706de29547af8207156e0b123e7c023002e009452887d50a3d1ef619b8eee8f4b353c2c0878f87fe1732075c35f0bce447c0754771956223ea3a3c67f12491a4e34984ec870b3f4c1c246bba0da3fe2349c635215a324c29a46219ebe0b222ecc6891215175e32985b78c6a18e42a04129837604a2280c1bb204913d651b8ac10a16258a24bc9cb13a628dc4ec435b86b613d428089c4892b16044c4440da26e19f429643a193920e344e84355819611021a5c1770cb22b3a197c281059501f603e83a1032d0ab633082a192ca2562133c1df210d05d66ac81750739093681e81bd862e011e55d865b008e40f20d8c279108d011e55d83150362011c0de86830d0a44748208a2e837b3fcc0d8c31506161a0c02381b1129a1ff4811899083630c2c4b8867b008e09347c883dd0b02129c33a868304ce3fc42b5841f0fa227dc5308a570f9e291432186bb03f609e43d681bd03621e943c78495092e124c2ec86931ca1099e7f889ed147613ec133424d86160c54023824d055a0cbc572910905410cbe811868520d10ab67f9824d9d9a0934156891f13050ab612689711d9a011c2b585d3134e190c4c087ad0f1e1f5c3b887470e4e100420685d720e23b7a133c6650f5a265c3bd8ed0849b011c33d8f9110fa09cc88490231329011e18a804682972ad42c84047808e052c47e8267061626740dd868512d6440c197414b9fe6011e4b885b70b024434023891507ba129c3de814b0d0628d20a5c2ad0d061eb45bb84fb0c85011e33d830b008e052c3418840829706ec341894d051e) (q (ReplayFast.packedGroup 6 0x95217ec3610ac10b9e64c8ccf04322fd2172c6611596029a121c243062621347e8800d10d1090e81d800d048626c216fc2df14a60c4c1738ad8840f0ba410342df85ce2b6482a82df1df62a0216fcb2305fe284417282df05fa2c8217fc2e7062a2b6217ec9c505e7096c0ea8fe31f950bbe0fd87951b490b9e3458b2285b7096c16d42e5938a003416a8a8085bf2c8c33e8b2702ca17043418b2485b706d460142d3849205dc11a80ae8597003416941a1834218ea144c67f10e5044e08985348343068414441b785e60c4c1784191801a0b6c837417992ca0c6418985c106360c342cb85c5036e199c103829d032205e20dbc1b7047b259468e89271b3615820dbc9651a3a249c18c8313063617042cb817984d219ac2408689104a05e44208905047a06dc63d42bf8746026a15ecd29182e411421c42b5908607ec4474299a04237f476b42978142027c1a342838d6a1ca426c84531ffa3d3a12cc793034508f612c823d106109ee0b58eee84b3096c12c88a484cf19f447342658cfa2762103c31b06260bcc333820684bf375429a42418d162042103c29706260a6418c8269061a2b340c88d7100b2015c6658d9b0142027c00c8017099a1104095820706562f745e38931126a24bc6758932847b096412f884083e32bf45cc41e3918e1fb20e5c24f21a235220e0c81103531a2c412410d879a0f2c0518c1081f73a9433940f79e8a029a075d1071085036e31885b6804314b489b85f1012d0036766810d01ee197c006827b05a200842b789c7056a399c2e185c101f631a2010c1a9021a008406d80eb0b8a041a0d4c00d021a008406d80eb05a2399c0a9c5c51dfd04360068965001a0b4407b8153021a171c77f410d84f60a6c0e181c5021a1a9a0a9c0db01ee00841688eeb01d503ee18d80fa81ef054c07b800d0b8225920a9c1530042003406d80eb05a203dc13d82831e09054e06d905281ef003418d800d12ca03dc00681a905a2194c0a9827b047906a632980f7001a09ec168829b0b1e0b242a08d6104cd054e0f885c702a6194c13d829b0386071435483450cd103de00680db00420b4406f80eb85ca241a06fc27b0ca6037c07b827b05360c640e540db8626003600682fd004213dc2e38cc0801b036c00680eb062a3302075c0210b8209044828efb1495036e13282d11556173c16882650b9a07c400682fd05960af42d980eb03520edc15f817701b6070417386bb06860bbc0bb834b088210e403d8ff5015d036e15e82cb076e191c168826503e206a42d986530cd213bc1c3858d1a7e0c943ad84690f16162485282df0bda078c06d815703a6421a15fc2bf05fb0c5400642f9918a1622128c25117860f4c3728c6b0dca2f1460542e7a1163e546a442c784a22f1c1ea8bc2821b18d42b9810c857724ac2f1410d8cbe41d40868028838315d40e0859484cf22a431d400d801a19846608efb211e003600682c70cb20aec13382d119823b9c3348f7f059614742e081a90b6603ac15e83b705ce0bbe50d82de85cf0b44163865905763304235866885bf205429d884e8597206442982df11310b1e15d82bf858e12ea15ec82111420b7c42d42bb9df640dc26f800d1a9e0a066db856084cf0a041208021120e003401082d104ce22ca146c67d13cd0a0600685cd0482008437b89068483008427b41f18ca63df20e6ca5d15862d3c50c8b5104ea251a042c085108500360e681f100190736342800c810b232407e85e3010a1b3c402400d801a240434481cc83e3215c171881c83bf08941b741d183be12aa0e6c00d122d06ae0208fc8801b003415f41a98352205a0cec19d0fdd03ae1208812801b1ef400685c1039900360068d3b1a9d00d64bf828d14dd00363de82d1001a073401a80eb06be353c287907d039a0c2c18b865305a206ac2818d690b2906ae0e884cf057a1374301858d1ae2366c65f81ab03db3f6c89b41ab887a07b40f88c2e81d7353c16884df1eae0dba06dc399074e41d201ac5c71a9e147c01a90ab01b6165201acd4f0b1a06aa006c30b1a9e194c16881cd0b8e026c2b8800d0356147c07583330c0600d45598d01065d03ae185865306de36fc687911f01d61d2456d41ab8ca60ea425f839b2101003618583171a9e194c52a83610502003401a8ab309b606aa140c31714aa0d84140428d81e22d7a0e6cb83004300844b281cc84ff26142c541cd8042330477d82ad206e008676686530b020b440e68ee70cd21464010827b01be0a0c713831320a5008613f81cd05a2194c33485190a3a0a340d48241071a0aec18e8020858f19f42d94021839a0b443298669004214742c085cd051a16cc773867d0976389c3198282857716042d981c9058e09a40db825b1ad23232146c31505a2073432986690a3a16042e68267061609fc28c8ee7062e41642778335051a214c51b884c851b0aec33e84f511d509fe1688653039a19a428e8ee70b02173413f827b0506389c1898e6a8507194c2d185ad0a8109fe0e682d10ca619a428e85810b9a008428c8ee704fe16cc40b8813071a19f425d8e270bda18042d685d70a661a2c20083b3137509fe18a82ef039909063db889281bf0c641734021839a008406f8319039a008416886530cd214642778ee7048209fc2d98efb06160c5c141852d09721d546a382bb051a299215dc1b909d9) (ReplayFast.packedGroup 6 0xf4c1ec8ca9195e07bc0258d2901ea10ec25880c91185003e6568ca71bf61a7c359872d016230c40168215195e003c25884b3009603cc02e8ca907d607bc064851e80bb37ec34f87250e5a1a6c213805d009e0dcc1de80ed07261a3c32381b304ee3642025c0b11862035406b8c5918de3c54649804b1951003e6fd869f0d6602dc0168071001e03d210acdfb0d3e1acc05b84b50f76003c03841ef816e02c4618802d07d613746588c5903de035435b869d0d6237ec03980f5194e107c258803d1b2d07be0588c31099e13744fa8c58835b000421a80310359067e697817b9e9e32c202dc3d10002016a0b9c05d016230c400080d502c635ec848822b0d6e1b7c34e8f4b18fd05560aa80b1186204ec85386b90daa0c6465840b9848e094c65180b9194905761bd803d07e2342205cc0b902f504de06a84d91e763d3a082c471201a1eea064c001228600740588c31020a31646538caf096a032446541059bb2159207cc3f705bd027620f8435013a11ba074c22b015d039639486b50772003c08240e187c232a206ec3c5077903262698cb0816300046c0409981fa03e407084c480ef3d646c440758002345a038c427055d00be0008d17194e324c2678f1507fe34ec7ab8ca915d232046518bdf04321822015ccaf003b0ffc002c059000305cc65880c718fe032c656855508920074058805d005611bc3a6874b0ea21a7436b80050cba01cc000802f0076320469e8ca304ae01da002c0751862031c63f8005013e04cc09b80708057032c65684270056329a03ac0cb195a32c40638c7f0aaa112400e80b1005a04ec0ae8ca70056409c039402b800a032c65680a3083e108c7848caa800b00ac31c85290a6a05cc0158005026603a404f812b018e31fc09d80c91861001603a80bf17be032c6568cb1089200ac00e80b1013e15540ac8005194a039462c815d194e02642a2877301b9026665880a3099e136426980991951057621390271bf500166588159019632b42aa80bf17be02c40be8cb102b2032c656855500ba112400e80b10da21b6c0c987530a8e11bc335866f084632cc3098cab0bc208dc00286a3009e32a2072c0e51d59037636d817c819300e413e409d888a32aa038c0dd18dd012e26783bc805700ac0658cad1962155403a402b996200ac65480bf17be01d404e805d009e032c6568449003a02c40518159009600ec352874b1b1a11bc20f8423084e03246558ca7194600f41fb8344809702740658cad089200740648ca3046208b46528ca100961d3c3a6872d0e761a740388cab06ee108c86081ef080a1364637852918b20c1c0984071819632b405880a10bc208547a18c81033e39540ae8211060e01c403b4215883e109c30b837b194d012e00e80cb195a02c4237841f0846012c655409d99660a1402e804f019632b400e82330c3a0adc03a404b8c2e3dbc2d48afc805705cc6588215005632ac0658cad08920274350875300960a1204eccb1042a00ac655837d013a03240638ca318fe08cc1168cb31942185c2f0841f1a723d0c7a58c81186243cc0cf893e80e304dc637402b819632b422480710e9a1cec34e802b050b0324651402b819632b41188233045a32946598ca1017e2f7c0158f631bf614a42958133072e31ba038c01d019632b4058846f084610845ef8ca70186328c1198070842b00140b9c0bf17bd012e00e80cb195a02c4237841f09d600740658cad08ea32cc2d586e121b2257430a4005819632b46588449003a02c4051805d000a316402581630d461ab43a5877308de107c2138423194e32ac27585290a8a133c269809987be32ba002c00500eb031c63f4071813232ca015c099194d001602e80cb195a32c4224801d014200ac26780710e4200ec00080050192328c0b98cab084601d42038211043208542e98c811caa32820b9c3ed1a5101c600e80cb195a02c43a5846f084e108c6538cab07c634a2015ccb102b201740658cad0892007405880710d461da43a5852908de107c211802a80e305cc00e80cb07da1f643ed84dd0ac500760658cad01460f4400e8caf07b20f5c6538ca9019202fc06383790132328c5ef8c7f078e32cc30e8559099e08cc658828502b234b403884e100963162142c0cb195a007465783d9194e00f41eb8ca906f2027483a8285018e31fc2ac83d101460f1c70f85af013203242b1835106de329471b832280e3032c656844900ba02c434c8769083e108c294802b89d632aa00ec35307a2032c65680a300e2026400e85ab194e133c26e876518b232c406480bf018e32ac3cb8be10096328c5ef8c7f064e1a6c390819300760db4015822d0ba619ac6f28ca080e30d4c1e880a3196632c41ac8ca707be137462c804b02c601c21a8c09f01420274142907506a101c60658cad089602c406480bf018e328c5ef8c7f046601746c5807086b332c40658cad089602c406480bf018e328c5ef8c7f0c3a109c193855508e50d4e1e880cb195a32a41e98ccb194d0d161bd8617082e0ebc65085d30b263a246404071807a0c9c20f842319560dec03883ad098630c2193cf431a763202038c32700e2164c6404343860e3282193c3af064e107c7a58c30866700340de89a2865f00947148e7308290c963ae89f88637003443d426384c622b213fc0f104fd0c660598f8885ff1a2c42f42558a56))) (q (ReplayFast.packedGroup 6 0x32b420f8ca900662f7c6588163002631fc3b68caf09aa0fc40588c31000632ac226804f0002424435c8e351946121c772845d196500ce62c802b195a004c63f814d086d00ae20f80031956004c63f842308422f7c6538043018210240998c6f02b602c461880d5000632ac01586b70d8204742958cb0805702c461880d502f632a2009c02b00260154023402b9962004c65685550176000c655844f016230c41e8802b195200ec653803306ea1084237874f07d61c9485d8cae80770384015c3d1002601545ef8cb1195a155405d8159000632ac00083770056329c1f98caf09a21bd4397872d0dae1d3c02e89768057000c65583771962004c65685550176113c210846f0e9e00ac39686f4802700ec1fd80b11862000c6558cb102b2342c65380130a9a012c5ef8f670075012e2128f46802700ec0098003195602c46188cb1089e05640318001090a122420f845b1952013c02586a50d3a3d2c7b38bde807732bc6858ca7000632ac0588c3119620194637806700b601c401d4067800632ac6858ca7196202c461884b506ea0f441f38221195100ee6858ca7196232bc0588c31096a1544033876100d20f4401d850480d332bc0338761016230c40018cab1962342c653806518de113c25a855106ea000402d8069040214143b783d50e7632a4202845b1b9d01a60b68003099e13447428ca908b636ec1e6837f0af214cc0bf4067800632ac6858ca71962113c1ba80010e521c840c98471080a0804654841f00763a8a032c0d7026a14ac3dd8f4908c5004e65880010026133c01d802b182a32a2015ccb109a200aa01dc3e707f632a42688cae8027000c6558d0b194e0dd465880b11862004c1e883e707f632a434b8cae802700ec62c8003016230c400980d301ae31bc0b6806b026238c408840138076316403a8ca31a323204049808d1a16329c6588159000632ac0588c31000201a46508237047206646528cb3002637d41a686d700ce01942a68bbd02f901a601d8c5900ea328c1158d0b194e32c40588c3100d20204659823f194a05c46ef8ca9010604147ab8cae810702c461881330276446c5ef4081800632ac658844f016230c404a834d02da1534637813504a901d60008231045a08cc6528ca1196601a46fa403b9a16329c658815517be2ba40588c3101aa000c655844f07a20f9c01d8ca880e314a47d48311026101ae0338001045602bc22e8cb3047e08e41a18ca480b702c46188caf096a000c6558c5901aa2ba402d8bde80bb04cc04e8e4280b710945e74055816230c409d800e809702cc023cae917bd000e00e800280773d3c26c86bd0e663812001c0b100aa2f7c01b80470006329c21a83e30095000e02d8133008e0df422f800318de32c40af80b11862035c02a8bdf195e1eec35786bf023a14a420a8433195a07f401d405b808e01545ef80371962000c6378caf016230c40008081086610d42668cad194e0f642a784b500b6141428484cf09a619840648c59147a348c09a8c7e80b702c461880d70ec61ac43dd81350075011e02a8bdf006e32c465780b11862000465484d1008e020420f8433086a32b465383bd0e4614fa023ccb1195e32a426880b11862000c63780d700aa2f7c0998105194e06b402d80f88077378c63f40078376262a001ccb100e232b402a8bdf195e10040588c310a9e011c03a814518fe056404780bb02fa1b5436d86b90ea6431c62c816d01c6000c653843500b61e7402e806b0002020c05740038176153c0ac817d0db61d4c36a86b30da201ac20080b1186200041ec87bb0f3a000c003805d01d200ea03ac04700aa2f7c0388cad195e153c0588c311c7610d465384cd096a15744b3404780aa2f7c0388cad006e32bc2a7844900d602c46188001026638ec20f8435194e00cc25a83d900ea11bc3a7872d0d721c9439c8471218e0e441ca8509195231641b8804708be38e42719075067901d60388cad195e01545ef8133080238ec21a8ca707b202c46188033083e36242a784490232022c04480bb017a31fc6518075043e089462c8ca11902134c0cc840b091604fa038c05517be10cc03881331c7501c6038853100aa2f7c21980b9210a38ea05cc00100aa2f7c2198d7f017202047b880171e5d02e6038805517be32c42198459195e01ac0a2812318fe05640478083882e174c1158037010600a41088203032a081465081ff0dd602e2047c551016230c41b8837b06fa329c65484b507aa1344047407180aa2f7c658843308b232bc0588c3121723c2c2758415028a329c654837118fe12d41ea822080ab015463f80711961015602a80f3000b0f9c00240f380aa03b4653845f195e02c46188cad001e109c099813918de01d462c8cb1016e1124269817281db00048a14055995e02c46548055194e057465683d701d901566548caf01ea00f462c80b1186203cc658403d995e02c4618800102d2015400b803d0222329c736912681eb0f441fe80ec81e7431c698847081db32a465780b1186232b4007813300ea3164658854f09aa111c0b18283026e1d8433d850680eb15746914071816230c40168caf000202cc0ac813b0aa21b4c007817d083e057436a8ca70e5a11c465483e708be121a02eccab08c21864659404b86f639dc275400f80ea32b40588c31005a01b46538dfb0d3e1cb4359800f07a2) (q (ReplayFast.packedGroup 6 0x18cc393863b1ede12b433390871abe0a6c029c229063d012e00786590006389c5c886410c2211840a38536801f003c777804b0b95003e025801d00a62f3414b800f0a3a1732007c01d12ca0c3c007405382d6007476580530122094c23083471f0e0632029c16b009600740c6831d003a16244b2800e8097007402585370a66059c31886770416000c3398c5b024a38043cc404b803a012c2c489608097118402580c700a501de2f1825d187d014e76586df01223f02025c0a1000618c429a80a91e7e0076765830b062a012c0298189030a426c55f818b06ce1c9c0578eef0cee19e430386310a6a050c6ea8017004a01fc20b801d0aba01dc2e5839f088101de0c48523018a172200ec04b00a6062418581850e4e3b2c84d8679031602bc30386770c6214d46ea8025082e066c7778efb06ce00742ad8ef708fa3cdc196829f1509014e02583150616157c2b0831700a616243718673122219e4318833b0ece14cc09581010fae120c011808104de42dc197852280cb06dc1b740538ac2032c02587671dde2594029807706dd014e2b08315048e09aa025c30b0156012c2b084590851012e055830b03121c9c22c86e70aba18c412f801707fe014a023c4611cb500ee01d851b0a2e4022021c29505260034139887a807b3994053403b8d0a1a0c28b88fe80670c5c6e084ef099a131404c8635153d0046019803b0022216418b8037074a00f427780a50116133201ec03b0066004442c910f006e0c54415885f221a2184326880b04b6170442d85b510a6171c42683b701f6011c28c8f7f06d2334201bc85f006e1a0c2e38860806f00dc4288033221e1f04426808909fa415c1a48860806f00ec88780370b86010c0254037807600cc88783170fd6217c025864d0d12215c39f830b10aa04bc424811b006e11ac68e40379016216c01d910f05d6211c0e581d50cce31c2019c03310b20046887910d00222182019c85f109e1a0c43085c7109a11a42e0910f006600dc032808f221e0cdc0e5885b109a214c52783b71b3632da01bc84f0d06218401985c7109a11a42e0885b1016443c6a485ed006e214c32381570eee1e7c345861f1096096c01e40379c2e443a019c5c110b6202c88781d5108e3bec03240118076202c019885b006e17b400882eb108e0e0c3c3877b1d7e00f618a882a802300dc2f6858100222134405803310b615a47fb8d1d1dd6212428d885310a2191c2478ac71df6211a01bc5810022213401b884f10be00f468e851d008d00f66a483651dc2011a019c03300231f041e8801110b600f402140118b2e0f440084037861600dc18a8012813b165c2e64037809621244058859013a02c418a885110560e3c01b858b0bda1de43c28ecf10ba180442f885b0d12024c42b86f7108d0276025809d00861732058c04b0c9a212440588591df6146c2e288470cd2216c13c82d10c9207547418d910ef21c243ba83bf0552167c26b8852813b012c3e0803d807a215c04ac519019d024e1c18e7f1e4d023e1e886830d12218442b80838a263b9c371808312e502361d18dd10a2e022e02280988113213427784fb0f8e047c42940839a3a193470b80830562039c0128d4309c9020e273900f0b563dd2040c9431c5901e6201891280ef3bec1784075808a43ba039c5f705cd01c646490dd1009004e19a801280d7060462540698cfa2a32033c467155d0196345884a80c7178c45a405d801a196c430844310f5016e3b5871103ed015633089f1014d013e16780a68097443443040478d12215a021c8510b822164023804310a5011e4268315066a28da021c7c10692215c01ec68910bd00de01b885110b61b8c429803d1092191c247821110be1a2c19a884b1b223dec0d8403d9a920cc401dc2ff109500de42886e310a6084419a8a3700671714426402f81e225d2016c67d147d00767198112802720ec42c81b5103d003e81e826904ba07240758cc1197900160c180038ce6094c33b4001800203b400083ed016230c46538003195600146568421003a32bc25a83d9001e2c54574843a801f007405884cc800b0014000c01318fe32a401580011b6e0ff401e40018002004c63f8133001e05345ef40018056004c63f8d23006632b4016801318fe00ac0b48ca9000632ac0588c310002153403b8bdf001e02dc2118d1302720f44637802f007900ce015801318fe00dc2ad8cb10066004c63f8169000632ac0588c310002063408a8e331cd238c463783130a560362019c01318fe00dc2ad802b0066004c63f8037000200ac0b4818d1df602c4189855b1e3e30c473482ba806f004c63f802b02d200040c7403381b602c42638caf002631fc0b48003186200040c6811519260c2c6a7831318de14e42f187f520ba046c4df402d899e004c63f8dd9005732a462c8033005602c46188c5901aa000c6558ca906ee1134027801318fe018c01b90c100761adc39d869d0932101c29485d3196214ac6378043026605145ef802d00e602d403c8691194608440ca81f91fce3282021c01318fe059c1e8914b025900ee6548c59016230c406a817a806f02c461880d5033e1cba019c4d9196100ae62c8003195632a420f802b195a00cc653842517be02c461880d5000632ac226801318fe00dc71d84091a4e04cc6378caf02b60f5426a87bb01ca1aba019cc590056) (ReplayFast.packedGroup 6 0xc4c68d8d4f01e202040ea82d50002092c67b824f1eee07947bc801900460dbc15183150f46200403987e8819303c43fb40c181823aec13340c18cfa01a4016848f0962346c75d8d4f01820cac04081d505aa0004125824f19c903062e380811e422412034c313002100b60608d4f019600b403480f10a9101a606480c11a9e01a2065d0390182353c14440c98cd218c40778d4f07760a24060402d9a9e0c4c01680c19a3a353c43e40bd811a190c3d68d51052a443205dc1b51449023682184f915ae023405d8a7c811b26f403f84ef0116115c04640bb8d0619ec48c824d1df640f205ccda5110d00fe1c2803e816b23cc057c68b113501fe4b280af0cce02d44b280af05da0ba403f830d053902d605789650cce01fc6f58206815f08f403fc965015e199c057807f016a34ec0bc40b5815e02d43c740b7862a20ea05ac0af016a18dc6b48d3b0b2902d64b285c7015e02d428f80b712ca19342c981c3038a163c31d84a1094634ac56a82f8816b25942e380b5016f3bfc14d40b58b1e3b3445c407f815e2594174807f0b8e02d203fc96505d202bc03f85c5016b34ec059ceff1ccd01fe1748eeb00fd02c60ea8667000102be4b28d1d05da203200fc2730599005600f8015038d02561c4808e808f00ec292402b816a02c4040802b015e2242015c02b11120c4c0088095016606e4441888b0b8a023c51b8885111a020c02340b38056222400881b91d061e0c38389551df62192015c88d0166223c345867d0d1221fc44888870b8e020c0478313110a004404a888309e6170477d85c7011e221444583b7149e02043268865149a072c05581d50056199c65c4095812a02d644780b38d06223204ac095110e1a244464095815e22443e18094816321fc345888c815f19f444640ab85aa020204cc0990999027604e830f010206e40578315063a0b2c058868b015502c616580810d16000c0dc887f0fe2226c13a811b1e4a364c3dc88a0815f0c5482940ab90fe16ec451409d813a20f4040884101563e9c41f867d22062112055c09d107a0204145833510821e0c55c80ab0e0e3684417868b202a20c204ec581013902ae00682d510590296078809183720a540ec83250e09023e0478869010222ec3d8883321c619f434588bf11260594189801100fa170445b408f917619f434588bf1df6224a045c0a5014d022634488ce8103070404083151011020652c88270fe620a432680811ca6203a040ca59104e1fcc41483171156022400882750102207c0dd87e70f7e000c1a4881b1032124c39881291042440c411408983520c4c4084081904a282c2e38089104222ac3f98829011e2054412808b103219343df881308d20edc50b8081102d023e04785c11041023e412808f06260902047c8ab0fe620a400187bf0116171c4098597057a025440c8825076e1934120881b062e0c2c83e87e7225a203c097811b1811022e4128a0b0b8e22ac412867d0d1620a404188108113209434185c1104d020628c85f880ff0ba406f407d85aa0bca03bc0ab015a2542029c0f1023642c46a6404d8c8a233a025c3371f85011e3448886803b2ba402c8ccb06a9003e12d81b503ea3f5a002c38b03723cc44aa400380063c1402686330096001400e903c800b00140018f05009a18cc7614005801e000c4af84a5011200142918081061e12b425280030caa0074765847d00fa15841368f5f00fd0016044804d000a003c4b280031e0a182c124801d1d96014c09380af008e064403b4053809a003c4b280528113003c4b2801d05e90206001824922060bec1078655009a285400e816f0606082a026c005001e000c782860b2206083c4af8655003a3b2c09187d30622013431c85330a6a42142188121162611ec73982b916fa3ce4291404d800a000c32a8ecb06221f4c00e808101120d2c219804c8113020400187d3220619540f840818006257c7188e5b001e1f4c782860b1d96083c29b816f08f6148a002c00f12ca000c78280050c6603f4025c49f1d850016040804b001e000c881895f0caa007414387d3000a18e424f903303e1020602590f3001e25940018655003a396c29b80fd024a0482002c00f12ca000c782860b2206083c32a801d1d9614d40b7820b16263974002407f83a20f02025c00322063c1430581771d962e440258b130492052417d404b801e259400185610fa6050c7b280fc801f000c782860b04923b2c00780af018e012a029c01d063d012e0018f05001e3b2c30585610492014a023c0cd01a21582007c00312be09ec1404003808e000c2af851d214a15847658eef001e0be40258053819602ba025c16f0e36437a023c0030ac2157c1fc85ce801f116422e8186800b3f4c5cc40039b5e3b2c007843f0cb22e440258047000a18cc00184c10a46127c2a987dd04be0424062857e8007003c5c881771d96196402380050c662e3c0018e490f42012c4b2801d00a638e46ea802300fd014e7658741172205dc393863312ca2e3c7138659003a14d411784ad0df60bd403f908705920694029407f85ea287a023c00f0096259471385ed087e156c5c88659001a007423080470c0a08ec71885370a66048c2918119028a18e41f7843b05ea172c1648789063a029c0e6404b801e1964001843f171e389c5c88177003a3b2c1a4804b0bba181400287a11c92)))) (q (q (ReplayFast.packedGroup 6 0x19c38f4023805a0bb40088d4f001202040058013004200e40118d4f005a0bb400480810016004c0108b95006100e66a7802d05da0024040800b002600842ec8031802223ec47c8023899e3e2c3c1870712aa0aaa010c317005a0bb46e084cd0072026200fc5b1003d00161d580fd0022023c0108023000a21b2011c4f318a226dc38e400591820014468402180221b2488c81b9146e0014460401f83ce02b480c400b805a0bb40058010803b171c00e400b805a3cdc00540139e6e00b2005c02d05da0c54030800b0b8e0722005c0610b8a0c5418b80310016171c0108d4f005a3de41b182ed0012020400984cf05a236e408a801f185a326c6418c57054a4462010c0610b8e171418a83170062002c6a7802d05da0024040801305a2008c00fc01f2232008200fc01f13d613c438188d1106a3f3446940238102002401682ed05a201440da87e90b8e0c2c0114061862a0c5c018800b01020024267802d05da353c19581071da601840418c2d2232025c13183b703aa32740668c82810706d43f48c4303d6264c61c40618b82004c028cc2d19221fa412d852c8063002c83e4023836a06e47dd8987216a2872005c0d5062e00b4176800b0739008643a82d910ed007e47d88ff00fa20e2007c053110d00260408051003e002400785c10b8a2414344867d11f2020c484400f9a9e00b4004864f003e171418b82ed05a20084011803104c64464139800f00c20e3404e808880c30c5c004801f0062193c6a7802d05da008c168911904e606e48274031805a0bb418b80090c9e171400f802301fa06e4665810702a2033c0474021805a193c2e085c505da0084011c49d1cd20ec43e685a521d5008601682d111760bb429688d7150e024200fc0090b8a00b41688d4f05be014400f8021037221bc139828f0e061dfc2c58387071a1334465402180121704470401f82a60022005c0fd007205d2004c01f0b8e00b4004801f05da0b446a783d1002221bc47188e10016239a004c01f0ca200241d883e11fa90026010801f0b8e194418b802d05da353c07e8061012638cc6b880312192002401187fe8127018401682ed062e03f4010801f0b8e353c6b88dc107fa0fb455180310392008c3078c25184e30ac60080dd17fd01861b5802c8047072400986dc801300240e48023183a1b740f140238c1e27f40ea8bca8043007c2e383d1062e00b417682d11a9e03bc0108e6d012e446429686c900160142010c01f0b8e0f4418b802d05da0b446a783870046025c88c852d0d92002c2b4858301261de42f680210e121dd471b83bf0662018449e4023803e0f8473c401f862e007c0118031005a03bc1768d4f1cd2025c3f48011222e01f42964023803e353c06381e503ce008c01380a9015a043c1e484e6818f007c3288317005a0bb46a780d301ae03646658ae900b2027c06384e5094a33f404782c703c5034e66580d701a503661d880fc81a73b4c5748eff020e0544617800901a6086460e40d780b2015c051912e803f353c01682d110de238c32482ed0022075406c801f01be0b7c6658eff02a2035a06fc86f039623ac19480db861600aa06cc02d062e1fdc176801105be03bc07888cb19962ba402c810d02a2132404f80c70dde094206bcc3718720f6461940d599963bfc26640bb837202ea069cc37001230d43048c328017075413986490ad206e47c087790f061c243ba86e9054e0aa42ce859f03e6058411f85f304c2002a060c68910e5014601682ed002100b61898011005a20940608d1b1a9e0144065887880a307940f3801900a1033e6128c2d07b230aa065c1d505aa0002016cdc1005a34746a78a46805b030401686690c5e346c68e8d4f0196171c05580cf04e6075403e8001049633dc18a82991e4a179c51840cf84e619f44f383e5062a2652065cd4f1a3619a431780c101960202066c3cb079a009c20740cb83aa0b542e680011eee1652060cd1b1a3a243c68d867d121500b6060802d0626346c68e809720721dc2060c0ef0cd218c40168d1b1a3a0eec0608b890d122e5a060c0ef0cd218c40168d1b077619f433f8b8680e717a45aa402d80e603040168816818303bc060802d819e00b2060c6690c620eec68e8cbe805b19a40778631098e03040998073005a0c4c68d8d1d1a9e032c4e981d50002092c67b824f1eee07947bc830b0032008c1b7831504461e8c1518a2317c607ec5b240cb818204cc039802d1a36353c0658313049633dc1278f7703ca3de4185801900460dbc18a87a3054603342fb8cd505ce0ca450040cd90ba290c49c832917d50306039802d0cd203bc18986311a36353c060831701a6092c67b824f03ca3de400c802306de0c543d182a3098e24cc4b480cd0bee0d3a069c0c1062e01cc016866901de18c468d8d4f01a600040ea8923077619fc4a440d380e600b433480ef062618c406683bb0e8e033e016831305aa0042066c94105aa248a065c00103aa205a060c0730cd203bc3188d1d098e236a039c3131a3a12c403980cd0182032a066cd1d1d7623aa065c0731a3a032c27889028197032c039802d1a3a20a468d8ebb1a9e075416a800119ee093c0f381e51ef2028405480ad0032008c013836f1a2e0f3c6e58117062a1e8c38c40cb8626347453580730626347425880c1a07244da039c3130022030481c84b1005a) (q (ReplayFast.packedGroup 6 0x83a009c08d0ade004c00680850f5a35440438da1035e16541c3807b063a00ac3ab80930d06289c5104093836a2962043c07b062e14ba03dc02b00260a2c04287ad1aa2003403d80a7035e021a03dc02b0b86004c049807b0d0e0d6c0da8a0f062a0b0a03dc0850f5a004c01580930e1e025c3f08099013a09d434189d1036a288418a8aef0d022da4001824902ee08d403d82d2813b2b144d581b514020c543458aa48133198404b802b16ad025e2b78093035e16541d383870b860b9400980850f5a1d5c0068291012d01ee589807b03b606fa04bc56f096e34fc24687cb2105024e01580130516003404287ad1aa2021e6d082950d061682015c0130ade00f404287ad1aa206bc0068da10055004e88685c30025021681e8683001a19ec042863f011a1992042c683034e2462038d0070b31004e00981070165014607885d50525007600e801106260144038401d85c60072038c95900220076038800d010a0b4404985c1010e090c16a887710f2025c7bf8ee710da21bc1db8a1b003a21aa04bc00d1559024e16a800d10ea0b2c042808702ca021477781b905a2347427782d5001a21e4049886d0a320302049c00d0662219413a838d0d8e0c5c3f6408785a2021468e82d5001a1474556408585aa003443e82d5001a13a2038c2d5063500de03888f700fe001428c8085006e298a042c00511ee01c447785c11df623c440d8871039602ac058407191e61a2c03885fd010a233447b807f01020b1403c838d0b161e0c383801111ee20dc7e58efb10e102162fe88f700fe01c404082c500f22bb45248a05071a40bc04287830e0e0c444aa8aa714f60034113408584fe254a041c519000901c647980af000a1464038407980f223ca00fc6850f5a354400f404f801a0b5c5494039809e00e405386370c5e0d0480e867280f301e4341802480f31a2c458889b000a1474038c68911d901b65f18245042e322a035c52100d5018e53b85ca803f0044834801e80432534010405b9d020a52021c685153900e67d080a680671934012402780fe3bbc02e4025a01200cc4b28043007202640368079013a210c03880250bc603f404280630142028c04380c3083200646208c290412084c61e4025813200e404e8071006601b403c88f511922014489902d114e009c48b80250c4e15b448685c3011e11a421587431a8e33fc08d80da804b245c04e8843006600e4036807911ea026440288c9122640b44538025070e3ee43a1867d0f0a246c2ed8ef501060ad2012c027122e026401c809d00e200cc036807911ea232481688a712ca00441fa88e916f2124c0128dd1011e11a421587450c963bec43d402592ca01b401c80330132009404e8071108601e4021801122022f640da8826804f25940198039013201b4012809d00e201e446480431226241c075856b085a2f64880805a804b106c0138025003612845804039a05a229c18b902d114e036c01c806d800640da01cc965012602744218039070a00444028033122623d408d90f90e2a1b340a0813d00da2d6201cc8050066244c81688a712ca004446c9037000623d408d90f90e221c043ac8da50072352a049c805205a229c019891312ca004407785e3018a241c049802b02520c5442140938066244c07789650bc60314483856b1daa23a401d808f205a229c18780eb122e16143bc87750b36243480a8b7880b70e1c1c586ab1179010e0d7902d114e010c02d87030dfa1bcc38680db205a229c18a896500220bdc0198913205a229c42182b521f2087409c83171009016e0d789650022025c015805d1b41010e0d789650022016c380804280b740b44538315205a229c06d88430de200cc4898917035e086c12d8826806725940088093120e025c0158099006606bc05685e306021bf46a3809d0152016c3c888f4815b00cc0d789650022025c0158275015a1c0402e828e815b024c4838917006602644028097005615c43b5867d12361a24480809d00060f742f288f511d21004286405b8132201404b802b023600cc04989070ae2245c81688a70f9219f4344891b120217940a5840120c623a2019cfed120202744218093120e026c1c38099100a259448b902d114e016c15f83a5011e2324234842f0cfa1d1448d8737220600cc1ee83db121a0edc474405b9fda2404049890701360e1c04c880512ca004404b802b04ea245c46c85e300b623d40018b7880b7046c800875900b502a604c8093120e2594038872b00c5027681685f4813340b418b88a6812f40b418588a6812740d448d910312ca0044049887b04e62434040805d1e49024e81a891b205a229c4b28011001a43fc185890d005609d47928826810740544864067800613bc0c08aa9140639f40058e32807700ec1ce40618d06217c31f85d080a301fc829403989de001402e403180223694015402d81720042011c1bd0d890086147885e803f0a3c008401385d22592005cefb0b8e2c12004cefb140638cc73e4005862e004c2e2802d1a9e002401085c100160204176800480270084009800b01020024267802d1a9e008c2e3832b090a00c4047810310e6007c47d40319a9e00b400480810016004c01080230b8e133c19580310d1222ec24281031216007e26781d5076e32ec00f8cec8063353c01185c710ee002c01080091a9e1a2445d8a8d1516) (ReplayFast.packedGroup 6 0xee00e82da8073007414c4037803a3c92012c467011d0036006802480670acc000402d8a660002015c51d000900a628a80048047007411340218f5200844938560804336dc3d4400d801a410a000c0010169007e1c6808e801f003c729400180420094000801e804323cc010867d006d0086476868911e5007e33d88f68023233c7cc8010802b15f42f140138102004c2c0801502ca007c1c6807f10ba008449488d50121008603f885d014a209200fc38d00fe21743448979014a278200ac00d004a004c581807f10ba001404084ef0a2a36a43de8015003e25e4859896e803f1894382875d0972123c4724015952a269454781b900b5004e7c988ce801f00cc006c0012079002e2d68f7a80132f8c03686cb17cd000e1b08eee80030c5400681a700fe000c004800b062e00040068ecd002a007c0078012803f031403a801e801f0084005800d00be3b3400a8003062e01441e88e0708fe11dc03c8767004e003a010c0090016003402f8ecd002a000c000831700fe01440108023093600a41e8807912b2003e03f86610d0a1f145ab800f1fe500a6004800b00be000400180510042008c24d807f001600347668015062e0132010c00b001a0c5c05186e308c20d5a00ac5911c2e0d8423c401380fe0132006c07f0006002400583170002005400f805f0042004c7d0808d12b2190c3d68d5121c21a0c42f8825129a3f5c0064021801215bc03f800300160c5c0008015003e198403180390b9d007e01e80f7074a00fa00ac0010012002c18b807f1c8a00546fb80c4802b017c004805100063bec2c7802a80033bec0288e53001200048818054801b2884322893a8003440c2bd807f12b2014433b83210016002489180010006003412c814b00fe440c0d78ff300fe1a0c4128021129a1c1c37f87b30c861f9404984fe801b002400085712206002c0288019062e01fc33085cf21d600ea000c00b0012440c8918661001a00041d28cf9008a01042e784cd07f23222000c0090ae20144001802b001215c4005831700fe014407f800d220607a40d781dd000604bc891814b095200a402080150cc20bc402e80010e2622ac63981e2802b198403f84ef00ba007a006c0090ae2014403f8e470c75002e0288009000601fc053805f1df6002c2b885e50f1a1ed40d1820d115d002e005800d07ba0234004805f1df6029c0d782ad00c90036005805f1df60144006867700ee0bf2006c05f1df6002405381af000600544a783170019005600a80090016017c77d8ecd014e06bc03f85fb09de25640324015801215bc02f8efb014e0144001802a801b01fc38b804e8017000c006805f0012029c228807f1aba22bc0d7800b005a01841e880790b86010c2488685119d003602f8009014e01fc0d780510016025c03f8e45002a13bc046849d0346021c0e784c880170024053805f035e0034023800b05b900ae03f8e450055018653a80468087029c0d786611fe629fc88e866d008500ae12c802b20e5017e7298051862e017a027c08d0d06217c4a6806100de013c16b80511519018642f808d00c2161c2d0405f8012017c05381af0cae18c403f80670b26132c07782ad0179019e004805f0cae198403f805d014e06bc03f808d0afa018202fc00900ce19543178661062e01ac02f86610b2a06ac0cb85ce80d7196403380091d9a0c5c32a862f0cc201fc03580710b2a173c0cb82f103bd01c632a8009073e1b0a037c85f05ae252a035c33906762682033c07f0012195403380550cb201ac001830b08a242dc4338d5d115e19c4330806f05e20dbc06880c30b261102037c06b062e43f2035c0090caa019c02a8de100ce0024185865500aa114485b8db900fe19c432c86610f5d019e32c807f133601fc00186570caa1964046863d0cca1eac33086850d063fcc53f911d00860e043168b7a80130c5c2ef806f208e01fc1078337037a0024038808d00ce129c199806a80e30f0c28884e71c3614444ab40098012083a037d0150bbd01ae341897d10be0a445ae406780fe02343ef806f035e019603f86430f5a1a0c6a88020804701fc3da841c80130cdc01140039df606f400480030d890086010885e80c7023403f82ad0c861eb43e287570cc20e045ab895b1fe5013688e86850d063fcc3e282d7009a22ea023c07f0e2e01ea016c07f1335002618b8063008e000c33080090a42149c25290071df6195c03f858f03420fa2004c07f008e03f40018661001201944ac8c4b05e202145c8802c80cb011c00180648013000c33080090301019603f86851fe63e644674063814e0c5c02380030cc2022c1cf852700e21634033863100c601941b0867680c7029c009c6610026018a032c047014e198403f831701fa022c1cf80030a4e01c40338631013201941ae806b00fe15f204cc35f0ced019e33080a70116163404c806680cb198403240998caa018a033c0a7062e011c001866101160e7c293807f01fa019c31d867706c20c1429c8435113d022e05385950c6a18bc84c808b0ced01ae150806a81171d9c05f8354808f000c3308099014e022c18b83b506160b8402340999f9e0c5403f8593062e43bc73940979336007e03f801f0c8500b63d68d510d0a00b2040c01d0101024e00e87a6810f011403f8fae80f700442c38a988057357472284ae8027004c1858e99067e))) (q (q (ReplayFast.packedGroup 5 0xe344800d062e01a4007830b0b8a000c00880010102001c00f80131e660c5448e4007801e000c0088315001a0c4c0408317001203f42e080690392001c6114013801a01a400284ef003e042c33e89ae8023003400785c100020a32007c00d0b82000418b83130012003c00880350cfe00540348009005e233a008c00d0012003c00a830b0b8a000418b8069062619f411180130111003e006800f003a17041898663062e0c4c004892c801f00342e08069036a06e405b400b862e0c4c00480150021000e00a831700d2002485e88ce8003008c00b800d0046000c00083170626002400280fd0a5a36dc6244003801a0ffc00240018046119400080250006009c005800911ad002e006802300d20064007800509de03c4311802d0c5218ac1388275129a12e47bd804b0eb617b40e9800b0f161674568402d801a01a400c8315062e00142778921070e362422040038046005c00680690032008c0048b4501e2000c0008317062603f46094027803a008c41240198032008e344800080330c5c4014001801a008418b80010ff5004e00f802280030034013801d00d20084004800f110e09d4467800509de03c484f87050eba12e424780010052171400c803711c5000600680090042233c03480f1000a13bc013801d001e221c84f87050eba12e4246810b070e19340298013000202542e0809b1df615c4016819d1512032c5a44019801a008401485c716e5000600680210012233c3268069000a13bc029810b070e007c04a8b470086000401f8018804f003400980210012003c4438069062e233c326800509de2494078808100a6042c84f87050eba12e424789d7005200cc04a89cc80270c5400680210012003c4438069062e233c009803d0b82009c49a8a2f145a263c51580f100723bec4fd4027801a0c5c010800f110e01a4009803d0b82193439a802717162e144f0807d1df62a52013c00d00420024007888700d20c5c467831303f6009c4bd882501e200740da8c3b06123212013c00d03f609d4010803b13be24942f7856d01e207841778321004d00f60348b8114522dfc01d89dc80270034034827500120084009803d131e07ec0dd81290db21e6c30d897a80231a240084009801a0014004851b1995002600680050a360c4c004800d000a34ec28d86ec80333fa42424017803a2092004c0050cce020404181511ae20c547c68eff00b23d5c083805706de027c00c8017062e0c2c0a78d4511be002449a860f0df1010e0008438802b010c1898317002a0084206404381060032016c001005900fe302803f1af901061e9808e80031044000403f8826000201ec01d03ad) (ReplayFast.packedGroup 3 0xc2c0184001801a0c4c0408317001203f40018005000200ac0074001801200045794007801200040038073001a00a400883130012000418b801503d9001e006831700d2004c01480c9001a004c2e38315001a004c01480070626020418b800901fa01a40e480bb1845004e000801304ce23aa009c00d062600240008317000a144c0f68011801a0c5c189800901fa02040028003001f332c6db805900ae311462480a3003601041e48c46800f20940068001000a001c2898cbe800f00041324003801a000c2e08905001a001c1898009062e000c29680fd104a00742e085c500d206e400f8c2300923112003c00911ae)) (q (ReplayFast.packedGroup 1 0x84006400180020b02002c0011149000e8298001801a0014333831706260024000800b0a59000600680070002123c1898081000a13bc25c875f0e0e) (ReplayFast.packedGroup 0 0x18007000223fc3468004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23222 : (runProg 6 (evenMask 217) (s23222,get4 s23222 0) p23222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h84 h94 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s23222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4747 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1049,Z5225,Z1049,Z1049⟩,⟨Z1871,Z7054,Z1871,Z1871⟩,Z2862⟩,⟨⟨Z295,(R (R Z4814 u12 12) u76 76),Z295,Z295⟩,⟨(R u121 Z1276 121),Z5445,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,Z7491,Z2071,Z2071⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R Z492 u76 76),(R (R Z4887 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u94 Z1475 94),Z5631,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2256,Z3566⟩,⟨⟨(R Z783 u12 12),(R Z5048 u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5840 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2560,Z3782⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1107 94),(R Z5274 u120 120),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1925,Z7084,Z1925,Z1925⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4833 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1347,(R Z5507 u120 120),Z1347,Z1347⟩,⟨(R u121 Z2117 121),Z7568,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨Z629,(R Z4908 u84 84),Z629,Z629⟩,⟨Z1553,Z5675,Z1553,Z1553⟩,(R Z2291 u76 76),Z3620⟩,⟨⟨(R u65 Z845 65),(R Z5087 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,Z6887,Z1751,Z1751⟩,(R Z2638 u52 52),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),Z5327,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7122,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4849 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,Z5531,Z1386,Z1386⟩,⟨Z2166,Z7648,Z2166,Z2166⟩,Z3443⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4942,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1595,(R Z5705 u120 120),Z1595,Z1595⟩,Z2407,Z3670⟩,⟨⟨Z897,(R Z5126 u84 84),Z897,Z897⟩,⟨Z1796,Z6924,Z1796,Z1796⟩,(R u116 Z2694 116),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4797 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1201,(R Z5387 u120 120),Z1201,Z1201⟩,⟨(R u71 Z2019 71),Z7289,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R u65 Z422 65),(R (R Z4870 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1407,Z5594,Z1407,Z1407⟩,⟨Z2230,Z7759,Z2230,Z2230⟩,Z3503⟩,⟨⟨(R u7 Z722 7),Z4996,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1635 94),(R Z5780 u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R (R (R Z2504 u110 110) u111 111) u128 128),Z3725⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5174 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u116 Z1847 116),Z6965,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2761,(R Z4580 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1072,(R Z5244 u120 120),Z1072,Z1072⟩,⟨Z1895,Z7061,Z1895,Z1895⟩,Z2868⟩,⟨⟨(R u7 Z302 7),(R (R Z4820 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1282,Z5457,Z1282,Z1282⟩,⟨(R Z2081 u120 120),Z7508,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R Z518 u12 12),(R (R Z4893 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1499 u125 125),Z5637,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2268 u12 12),Z3572⟩,⟨⟨Z800,(R Z5060 u84 84),Z800,Z800⟩,⟨Z1723,Z5846,Z1723,Z1723⟩,(R (R Z2585 u54 54) u58 58),Z3787⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4767 u12 12) u76 76) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1125 u118 118),Z5292,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7089,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4837 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1365,Z5514,Z1365,Z1365⟩,⟨(R u121 Z2125 121),Z7590,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386⟩,⟨⟨Z644,(R Z4917 u84 84),Z644,Z644⟩,⟨Z1566,(R Z5684 u120 120),Z1566,Z1566⟩,Z2295,Z3642⟩,⟨⟨(R u65 Z853 65),(R Z5102 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z6891,Z1758,Z1758⟩,(R u116 Z2644 116),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4785 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z5344,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z7132,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4857 u12 12) u76 76),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1390,(R Z5569 u120 120),Z1390,Z1390⟩,⟨(R Z2186 u122 122),Z7684,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3451⟩,⟨⟨(R u94 Z684 94),Z4959,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1601,Z5733,Z1601,Z1601⟩,Z2426,Z3677⟩,⟨⟨(R Z912 u84 84),(R (R Z5135 u84 84) u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1814 u67 67),Z6932,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R u116 Z2713 116) u120 120),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4801 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5400 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2042,Z7300,Z2042,Z2042⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z4874 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1424,(R Z5605 u120 120),Z1424,Z1424⟩,⟨(R Z2238 u111 111),Z7783,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3515⟩,⟨⟨(R u71 Z736 71),Z5017,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1643 94),(R Z5787 u120 120),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u57 Z2509 57),Z3733⟩,⟨⟨(R Z969 u67 67),(R (R Z5190 u84 84) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u116 Z1852 116),Z6988,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z5249,Z1076,Z1076⟩,⟨Z1905,Z7069,Z1905,Z1905⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z309 7),(R (R Z4825 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5478 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z7518,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z4898 u12 12) u76 76) u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5651 u120 120),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2273,Z3593⟩,⟨⟨(R Z807 u76 76),(R (R Z5070 u84 84) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1734,Z5852,Z1734,Z1734⟩,Z2596,Z3805⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4771 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z5299,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1951,Z7097,Z1951,Z1951⟩,(R u121 Z2956 121)⟩,⟨⟨Z334,(R (R Z4841 u12 12) u76 76),Z334,Z334⟩,⟨Z1373,Z5522,Z1373,Z1373⟩,⟨Z2136,(R Z7594 u111 111),Z2136,Z2136⟩,Z3413⟩,⟨⟨Z651,Z4926,Z651,Z651⟩,⟨Z1583,(R Z5690 u120 120),Z1583,Z1583⟩,Z2339,Z3649⟩,⟨⟨Z871,(R Z5115 u84 84),Z871,Z871⟩,⟨Z1762,Z6895,Z1762,Z1762⟩,(R u116 Z2649 116),Z3862⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4789 u12 12) u76 76),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1174 71),Z5351,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z7148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4862 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1394,(R Z5578 u120 120),Z1394,Z1394⟩,⟨Z2194,Z7714,Z2194,Z2194⟩,Z3469⟩,⟨⟨Z705,Z4978,Z705,Z705⟩,⟨Z1605,Z5748,Z1605,Z1605⟩,Z2461,Z3692⟩,⟨⟨(R Z916 u84 84),(R (R Z5154 u84 84) u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1818,Z6941,Z1818,Z1818⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z4303 u120 120)⟩⟩,⟨⟨⟨Z268,(R (R Z4805 u12 12) u76 76),Z268,Z268⟩,⟨Z1235,(R Z5415 u120 120),Z1235,Z1235⟩,⟨Z2053,Z7328,Z2053,Z2053⟩,Z3255⟩,⟨⟨Z459,(R (R Z4878 u12 12) u76 76),Z459,Z459⟩,⟨(R (R Z1444 u76 76) u84 84),Z5615,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2243,Z7839,Z2243,Z2243⟩,Z3530⟩,⟨⟨(R u71 Z748 71),(R Z5026 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5795,Z1659,Z1659⟩,(R u121 Z2538 121),Z3754⟩,⟨⟨Z981,Z5195,Z981,Z981⟩,⟨(R u68 Z1857 68),Z6996,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2830,(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨Z1921,Z7077,Z1921,Z1921⟩,(R u64 Z2886 64)⟩,⟨⟨(R u7 Z316 7),(R (R Z4829 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1326 94),Z5493,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 Z2100 57),Z7530,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3328⟩,⟨⟨Z599,(R (R (R Z4902 u12 12) u76 76) u120 120),Z599,Z599⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5661,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2280,Z3609⟩,⟨⟨(R u1 Z817 1),(R Z5075 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R Z5872 u120 120),Z1744,Z1744⟩,Z2632,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4777 u12 12) u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1145 7),(R Z5311 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7103,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z4845 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z5527,Z1379,Z1379⟩,⟨(R (R Z2159 u46 46) u58 58),Z7614,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3425⟩,⟨⟨Z657,Z4933,Z657,Z657⟩,⟨Z1588,(R Z5699 u120 120),Z1588,Z1588⟩,(R (R Z2346 u110 110) u125 125),Z3661⟩,⟨⟨Z879,(R Z5121 u84 84),Z879,Z879⟩,⟨Z1787,Z6900,Z1787,Z1787⟩,Z2656,Z3875⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z4793 u12 12) u76 76),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1193,Z5362,Z1193,Z1193⟩,⟨(R u71 Z2007 71),Z7217,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4866 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1399,Z5589,Z1399,Z1399⟩,⟨Z2207,Z7743,Z2207,Z2207⟩,Z3473⟩,⟨⟨(R u7 Z714 7),Z4990,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z5772,Z1614,Z1614⟩,Z2472,Z3710⟩,⟨⟨Z940,(R Z5164 u84 84),Z940,Z940⟩,⟨Z1829,Z6953,Z1829,Z1829⟩,(R (R Z2741 u54 54) u61 61),Z4477⟩⟩,⟨⟨⟨Z272,(R (R (R Z4810 u12 12) u76 76) u120 120),Z272,Z272⟩,⟨(R u57 Z1248 57),(R Z5428 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,Z7394,Z2058,Z2058⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R Z487 u76 76),(R (R Z4883 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1461,(R Z5622 u120 120),Z1461,Z1461⟩,Z2248,Z3547⟩,⟨⟨Z774,Z5038,Z774,Z774⟩,⟨(R u65 Z1689 65),(R Z5815 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2547 121),Z3775⟩,⟨⟨Z1030,Z5207,Z1030,Z1030⟩,⟨(R u116 Z1861 116),Z7017,(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2838,(R (R Z4743 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1053,Z5229,Z1053,Z1053⟩,⟨Z1879,Z7055,Z1879,Z1879⟩,Z2863⟩,⟨⟨Z296,(R (R Z4816 u12 12) u76 76),Z296,Z296⟩,⟨(R u121 Z1277 121),Z5447,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,Z7497,Z2074,Z2074⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R Z514 u12 12),(R (R Z4888 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u94 Z1476 94),Z5634,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2259,Z3568⟩,⟨⟨Z788,(R Z5055 u120 120),Z788,Z788⟩,⟨(R u65 Z1703 65),Z5842,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1110 94),Z5276,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1928,Z7085,Z1928,Z1928⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4834 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1349,Z5509,Z1349,Z1349⟩,⟨(R u121 Z2119 121),Z7578,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨Z632,(R Z4911 u84 84),Z632,Z632⟩,⟨Z1554,(R Z5677 u120 120),Z1554,Z1554⟩,(R Z2292 u76 76),Z3632⟩,⟨⟨(R u65 Z847 65),(R Z5096 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z6888,Z1752,Z1752⟩,(R u116 Z2640 116),Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4782 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),Z5336,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z7124,Z1977,Z1977⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4852 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,Z5540,Z1387,Z1387⟩,⟨Z2177,Z7651,Z2177,Z2177⟩,Z3445⟩,⟨⟨Z679,Z4946,Z679,Z679⟩,⟨Z1597,(R Z5706 u120 120),Z1597,Z1597⟩,Z2413,Z3671⟩,⟨⟨Z899,(R Z5128 u84 84),Z899,Z899⟩,⟨Z1799,Z6925,Z1799,Z1799⟩,(R u116 Z2695 116),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4798 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,Z5391,Z1203,Z1203⟩,⟨(R u71 Z2022 71),Z7293,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4871 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,(R Z5595 u120 120),Z1409,Z1409⟩,⟨Z2235,(R Z7763 u111 111),Z2235,Z2235⟩,Z3505⟩,⟨⟨(R u7 Z723 7),Z5001,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z5783 u120 120),Z1637,Z1637⟩,(R (R Z2505 u111 111) u128 128),Z3726⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5175 u84 84) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1848 68),Z6972,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2764,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1073,Z5245,Z1073,Z1073⟩,⟨Z1897,Z7063,Z1897,Z1897⟩,Z2869⟩,⟨⟨(R u7 Z303 7),(R (R Z4821 u12 12) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1288,(R Z5461 u120 120),Z1288,Z1288⟩,⟨(R Z2082 u120 120),Z7512,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z519,(R (R (R Z4895 u12 12) u76 76) u120 120),Z519,Z519⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5644 u120 120),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,Z2269,Z3574⟩,⟨⟨Z804,(R Z5063 u84 84),Z804,Z804⟩,⟨Z1724,(R Z5847 u120 120),Z1724,Z1724⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3789⟩⟩,⟨⟨⟨Z35,(R (R Z4768 u12 12) u76 76),Z35,Z35⟩,⟨Z1129,Z5293,Z1129,Z1129⟩,⟨(R (R Z1948 u46 46) u54 54),Z7090,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4838 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R Z5518 u120 120),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z7591,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨Z646,(R (R Z4918 u84 84) u120 120),Z646,Z646⟩,⟨Z1574,Z5687,Z1574,Z1574⟩,Z2310,Z3644⟩,⟨⟨(R u65 Z854 65),(R Z5105 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,Z6892,Z1759,Z1759⟩,(R u116 Z2645 116),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4786 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),Z5345,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z7133,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4859 u12 12) u76 76),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1391,Z5571,Z1391,Z1391⟩,⟨(R (R Z2187 u110 110) u122 122),Z7688,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3454⟩,⟨⟨Z689,(R Z4963 u120 120),Z689,Z689⟩,⟨Z1602,(R Z5735 u120 120),Z1602,Z1602⟩,Z2427,Z3689⟩,⟨⟨(R Z913 u84 84),(R Z5137 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u67 67),Z6936,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z4088⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4802 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5402,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2044,Z7302,Z2044,Z2044⟩,Z3211⟩,⟨⟨(R u65 Z431 65),(R (R Z4875 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5608,Z1427,Z1427⟩,⟨(R Z2240 u111 111),Z7808,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3517⟩,⟨⟨(R u71 Z739 71),(R Z5018 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1644 94),Z5788,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u57 Z2512 57),Z3737⟩,⟨⟨Z971,(R Z5192 u84 84),Z971,Z971⟩,⟨(R u68 Z1853 68),Z6992,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z5251,Z1077,Z1077⟩,⟨Z1911,Z7072,Z1911,Z1911⟩,(R Z2875 u120 120)⟩,⟨⟨(R u7 Z312 7),(R (R Z4826 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5485 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z7522,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4899 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5652,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2274,Z3594⟩,⟨⟨(R Z810 u76 76),(R Z5071 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1735,(R Z5857 u120 120),Z1735,Z1735⟩,(R u116 Z2602 116),Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4772 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z5300 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,Z7099,Z1954,Z1954⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4842 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,Z5523,Z1375,Z1375⟩,⟨Z2145,Z7596,Z2145,Z2145⟩,Z3415⟩,⟨⟨Z652,Z4927,Z652,Z652⟩,⟨Z1584,Z5691,Z1584,Z1584⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3651⟩,⟨⟨Z873,(R Z5117 u84 84),Z873,Z873⟩,⟨Z1764,Z6896,Z1764,Z1764⟩,Z2651,Z3864⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4790 u12 12) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1175 71),Z5354,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z7167 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z387,(R (R Z4863 u12 12) u76 76),Z387,Z387⟩,⟨Z1395,(R Z5585 u120 120),Z1395,Z1395⟩,⟨Z2196,Z7737,Z2196,Z2196⟩,Z3470⟩,⟨⟨(R u7 Z707 7),Z4983,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5758 u120 120),Z1606,Z1606⟩,(R u64 Z2462 64),Z3696⟩,⟨⟨Z917,(R Z5156 u84 84),Z917,Z917⟩,⟨Z1819,Z6942,Z1819,Z1819⟩,Z2719,(R Z4360 u120 120)⟩⟩,⟨⟨⟨Z269,(R (R Z4806 u12 12) u76 76),Z269,Z269⟩,⟨(R u57 Z1239 57),(R Z5416 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2054,Z7358,Z2054,Z2054⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4880 u12 12) u76 76) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5616,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2244,(R Z7850 u111 111),Z2244,Z2244⟩,Z3531⟩,⟨⟨Z758,Z5034,Z758,Z758⟩,⟨(R u1 Z1663 1),Z5796,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),Z3756⟩,⟨⟨(R Z992 u52 52),Z5200,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u116 Z1858 116),Z6997,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2831,(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5268,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1922,Z7078,Z1922,Z1922⟩,(R u64 Z2887 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z4830 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1338 u122 122),(R Z5496 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2102 57),Z7535,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3372⟩,⟨⟨Z609,(R (R Z4903 u12 12) u76 76),Z609,Z609⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5665,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2282,Z3610⟩,⟨⟨(R u1 Z823 1),(R Z5080 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z6884,Z1746,Z1746⟩,(R Z2634 u52 52),Z3824⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4778 u12 12) u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1146 7),Z5318,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1973 u118 118),Z7108,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4846 u12 12) u76 76) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z5528,Z1381,Z1381⟩,⟨(R (R Z2161 u46 46) u58 58),Z7623,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3427⟩,⟨⟨Z663,(R Z4934 u120 120),Z663,Z663⟩,⟨Z1589,Z5700,Z1589,Z1589⟩,(R (R Z2347 u111 111) u125 125),Z3663⟩,⟨⟨Z882,(R Z5123 u84 84),Z882,Z882⟩,⟨Z1788,Z6918,Z1788,Z1788⟩,Z2657,Z3881⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z4794 u12 12) u76 76),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1195,(R Z5370 u120 120),Z1195,Z1195⟩,⟨(R u71 Z2010 71),Z7223,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4867 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1401,Z5591,Z1401,Z1401⟩,⟨Z2219,Z7744,Z2219,Z2219⟩,Z3475⟩,⟨⟨(R u7 Z716 7),Z4991,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1623,Z5773,Z1623,Z1623⟩,Z2498,Z3712⟩,⟨⟨Z942,(R Z5168 u84 84),Z942,Z942⟩,⟨(R Z1839 u52 52),Z6954,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R Z2744 u54 54) u61 61),Z4485⟩⟩,⟨⟨⟨Z289,(R (R Z4811 u12 12) u76 76),Z289,Z289⟩,⟨(R u121 Z1265 121),Z5435,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2061,Z7400,Z2061,Z2061⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R Z488 u76 76),(R (R Z4884 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5624,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2250,Z3550⟩,⟨⟨(R Z779 u12 12),(R Z5039 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5820 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2550 121),Z3776⟩,⟨⟨Z1032,Z5215,Z1032,Z1032⟩,⟨(R u68 Z1862 68),(R Z7031 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2848,(R (R Z4744 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4749 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1056,Z5239,Z1056,Z1056⟩,⟨Z1893,Z7058,Z1893,Z1893⟩,Z2865⟩,⟨⟨Z297,(R (R Z4817 u12 12) u76 76),Z297,Z297⟩,⟨(R u121 Z1279 121),(R Z5451 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u120 120),Z7502,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4891 u12 12) u76 76) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1485,(R Z5635 u120 120),Z1485,Z1485⟩,(R Z2264 u12 12),Z3569⟩,⟨⟨Z794,Z5056,Z794,Z794⟩,⟨(R u65 Z1704 65),Z5843,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5279,Z1114,Z1114⟩,⟨Z1931,Z7087,Z1931,Z1931⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,Z5511,Z1358,Z1358⟩,⟨(R u121 Z2121 121),Z7588,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3384⟩,⟨⟨Z635,(R Z4914 u84 84),Z635,Z635⟩,⟨Z1557,Z5678,Z1557,Z1557⟩,(R Z2293 u76 76),Z3635⟩,⟨⟨(R u65 Z849 65),(R Z5098 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z6889,Z1755,Z1755⟩,(R u116 Z2642 116),Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4783 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z5337 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z7129,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4853 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,(R Z5548 u120 120),Z1388,Z1388⟩,⟨(R (R Z2183 u110 110) u122 122),Z7656,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3446⟩,⟨⟨Z680,(R Z4949 u120 120),Z680,Z680⟩,⟨Z1598,(R Z5714 u120 120),Z1598,Z1598⟩,Z2423,Z3674⟩,⟨⟨Z910,(R Z5129 u84 84),Z910,Z910⟩,⟨Z1805,Z6927,Z1805,Z1805⟩,(R u116 Z2700 116),(R (R Z4021 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4799 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1205,(R Z5394 u120 120),Z1205,Z1205⟩,⟨Z2030,Z7297,Z2030,Z2030⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u65 Z427 65),(R (R Z4872 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1412,Z5596,Z1412,Z1412⟩,⟨(R Z2236 u111 111),Z7765,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3506⟩,⟨⟨(R u7 Z725 7),Z5005,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z5785,Z1638,Z1638⟩,(R (R Z2506 u110 110) u128 128),Z3727⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5180 u84 84) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u116 Z1850 116),Z6978,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R Z2766 u118 118) u125 125),Z4619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1074,Z5246,Z1074,Z1074⟩,⟨Z1899,Z7064,Z1899,Z1899⟩,(R Z2872 u120 120)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1290,(R Z5470 u120 120),Z1290,Z1290⟩,⟨Z2083,Z7514,Z2083,Z2083⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z535,(R (R Z4896 u12 12) u76 76),Z535,Z535⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5647 u120 120),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2270,Z3589⟩,⟨⟨(R Z805 u76 76),(R Z5065 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1726,(R Z5850 u120 120),Z1726,Z1726⟩,(R u116 Z2589 116),Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4769 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7091,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z332 71),(R (R Z4839 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,Z5519,Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z7592,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨Z647,Z4921,Z647,Z647⟩,⟨Z1578,Z5688,Z1578,Z1578⟩,(R (R Z2318 u46 46) u61 61),Z3645⟩,⟨⟨(R u65 Z856 65),(R (R Z5112 u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z6893,Z1760,Z1760⟩,(R u116 Z2646 116),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4787 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5349 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z7134 u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4860 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1392,(R Z5574 u120 120),Z1392,Z1392⟩,⟨(R (R Z2188 u110 110) u122 122),Z7693,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3456⟩,⟨⟨(R u94 Z692 94),(R Z4976 u120 120),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1603,(R Z5740 u120 120),Z1603,Z1603⟩,Z2454,Z3690⟩,⟨⟨(R Z914 u84 84),(R Z5141 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1816 u67 67),Z6938,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z4143 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4803 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5405 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2047,Z7303,Z2047,Z2047⟩,(R u64 Z3221 64)⟩,⟨⟨Z436,(R (R Z4876 u12 12) u76 76),Z436,Z436⟩,⟨Z1433,Z5609,Z1433,Z1433⟩,⟨(R Z2241 u111 111),Z7823,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3519⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,Z5792,Z1649,Z1649⟩,(R u57 Z2518 57),Z3750⟩,⟨⟨Z972,Z5193,Z972,Z972⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6993,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,Z2825,(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R Z5255 u120 120),Z1079,Z1079⟩,⟨Z1919,Z7074,Z1919,Z1919⟩,(R Z2876 u120 120)⟩,⟨⟨(R u7 Z314 7),(R (R Z4827 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5490,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z7526,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3323⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4900 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5653,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2276,Z3595⟩,⟨⟨Z811,(R Z5072 u84 84),Z811,Z811⟩,⟨Z1738,(R Z5861 u120 120),Z1738,Z1738⟩,(R (R Z2611 u118 118) u122 122),Z3809⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4774 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5307 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z7100,Z1957,Z1957⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4843 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,Z5525,Z1376,Z1376⟩,⟨Z2151,Z7601,Z2151,Z2151⟩,Z3422⟩,⟨⟨Z653,Z4930,Z653,Z653⟩,⟨Z1585,(R Z5695 u120 120),Z1585,Z1585⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3653⟩,⟨⟨Z875,(R Z5118 u84 84),Z875,Z875⟩,⟨Z1765,Z6897,Z1765,Z1765⟩,Z2652,Z3866⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4791 u12 12) u76 76),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1182,Z5356,Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z7169,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4864 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1396,Z5587,Z1396,Z1396⟩,⟨Z2198,Z7740,Z2198,Z2198⟩,Z3471⟩,⟨⟨(R u7 Z710 7),(R Z4988 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1611,Z5760,Z1611,Z1611⟩,Z2463,Z3707⟩,⟨⟨Z926,(R Z5157 u84 84),Z926,Z926⟩,⟨Z1820,Z6946,Z1820,Z1820⟩,Z2735,Z4376⟩⟩,⟨⟨⟨Z270,(R (R Z4807 u12 12) u76 76),Z270,Z270⟩,⟨(R u57 Z1242 57),Z5417,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,Z7366,Z2055,Z2055⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z462 u12 12),(R (R Z4881 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5617,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,Z2245,Z3534⟩,⟨⟨Z761,Z5036,Z761,Z761⟩,⟨(R u1 Z1666 1),(R Z5799 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2542 121),Z3757⟩,⟨⟨(R (R Z996 u4 4) u52 52),Z5201,(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨(R u68 Z1859 68),Z7000,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2834,(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5271,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z7082,Z1923,Z1923⟩,Z2888⟩,⟨⟨(R u71 Z318 71),(R (R Z4831 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5500 u120 120),Z1341,Z1341⟩,⟨(R u121 Z2112 121),Z7548,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3373⟩,⟨⟨Z621,(R Z4904 u84 84),Z621,Z621⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5669 u120 120),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2285,Z3611⟩,⟨⟨(R u65 Z840 65),(R Z5081 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,Z6885,Z1749,Z1749⟩,(R Z2635 u52 52),Z3825⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4779 u12 12) u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1148 7),Z5321,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7112,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3018⟩,⟨⟨(R u7 Z344 7),(R (R Z4847 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R Z5529 u120 120),Z1384,Z1384⟩,⟨(R (R Z2162 u46 46) u58 58),Z7633,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3430⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4938,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1590,(R Z5702 u120 120),Z1590,Z1590⟩,Z2402,Z3665⟩,⟨⟨Z883,(R (R Z5124 u84 84) u120 120),Z883,Z883⟩,⟨Z1790,Z6919,Z1790,Z1790⟩,Z2658,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4795 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,Z5371,Z1197,Z1197⟩,⟨(R u71 Z2013 71),Z7253,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4868 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1403,Z5592,Z1403,Z1403⟩,⟨Z2224,Z7750,Z2224,Z2224⟩,Z3489⟩,⟨⟨(R u7 Z719 7),Z4992,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1633 94),(R Z5776 u120 120),(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),Z3713⟩,⟨⟨Z943,(R Z5172 u84 84),Z943,Z943⟩,⟨Z1845,Z6955,Z1845,Z1845⟩,Z2757,(R Z4504 u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z4812 u12 12) u76 76),Z292,Z292⟩,⟨(R u121 Z1268 121),Z5436,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2067,Z7401,Z2067,Z2067⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R Z489 u76 76),(R (R Z4885 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5629 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2253,Z3563⟩,⟨⟨(R Z780 u12 12),(R Z5044 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),Z5837,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2551 121),Z3778⟩,⟨⟨Z1044,Z5216,Z1044,Z1044⟩,⟨(R u116 (R u68 Z1863 68) 116),Z7033,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,Z2850,(R (R Z4745 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4750 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,Z5243,Z1070,Z1070⟩,⟨Z1894,Z7060,Z1894,Z1894⟩,Z2866⟩,⟨⟨Z298,(R (R Z4819 u12 12) u76 76),Z298,Z298⟩,⟨(R u121 Z1280 121),Z5452,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),Z7507,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z517 u12 12),(R (R Z4892 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1487,Z5636,Z1487,Z1487⟩,(R Z2267 u12 12),Z3570⟩,⟨⟨Z799,(R Z5059 u84 84),Z799,Z799⟩,⟨Z1712,(R Z5844 u120 120),Z1712,Z1712⟩,(R (R Z2584 u52 52) u58 58),Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1119 94),(R Z5282 u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1937,Z7088,Z1937,Z1937⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4836 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1363,Z5513,Z1363,Z1363⟩,⟨(R u121 Z2123 121),Z7589,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385⟩,⟨⟨Z641,(R Z4915 u84 84),Z641,Z641⟩,⟨Z1560,Z5679,Z1560,Z1560⟩,(R Z2294 u76 76),Z3641⟩,⟨⟨(R u65 Z851 65),(R (R Z5099 u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z6890,Z1757,Z1757⟩,(R u116 Z2643 116),Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4784 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),Z5339,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z7130,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1389,Z5550,Z1389,Z1389⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7682 u111 111),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3449⟩,⟨⟨(R u94 Z681 94),Z4950,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1600,Z5732,Z1600,Z1600⟩,Z2425,Z3675⟩,⟨⟨(R Z911 u84 84),(R Z5131 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1813 u67 67),Z6928,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u116 Z2706 116),(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4800 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,Z5397,Z1207,Z1207⟩,⟨Z2041,Z7299,Z2041,Z2041⟩,(R u116 Z3117 116)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1421,Z5597,Z1421,Z1421⟩,⟨(R Z2237 u111 111),Z7772,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3512⟩,⟨⟨(R u71 Z733 71),Z5014,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5786 u120 120),Z1640,Z1640⟩,Z2507,Z3732⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5182 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u68 Z1851 68),Z6982,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1075,Z5248,Z1075,Z1075⟩,⟨Z1903,Z7068,Z1903,Z1903⟩,(R Z2873 u120 120)⟩,⟨⟨(R u7 Z306 7),(R (R Z4824 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5477,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z7517,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4897 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5650 u120 120),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2271,Z3591⟩,⟨⟨(R Z806 u76 76),(R Z5066 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1729,(R Z5851 u120 120),Z1729,Z1729⟩,(R u116 Z2590 116),Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4770 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5295 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7096,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4840 u12 12) u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1372,Z5521,Z1372,Z1372⟩,⟨Z2131,Z7593,Z2131,Z2131⟩,Z3412⟩,⟨⟨Z649,Z4925,Z649,Z649⟩,⟨Z1580,Z5689,Z1580,Z1580⟩,(R (R Z2320 u46 46) u61 61),Z3647⟩,⟨⟨Z864,(R Z5114 u84 84),Z864,Z864⟩,⟨Z1761,Z6894,Z1761,Z1761⟩,(R u116 Z2647 116),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4788 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5350,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z7141,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4861 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,Z5576,Z1393,Z1393⟩,⟨Z2189,Z7696,Z2189,Z2189⟩,Z3458⟩,⟨⟨(R Z700 u110 110),Z4977,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1604,Z5745,Z1604,Z1604⟩,Z2459,Z3691⟩,⟨⟨Z915,(R Z5148 u84 84),Z915,Z915⟩,⟨(R Z1817 u67 67),Z6939,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z4301 u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z4804 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1234 u84 84) u120 120),Z5407,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2052,Z7322,Z2052,Z2052⟩,Z3231⟩,⟨⟨Z440,(R (R Z4877 u12 12) u76 76),Z440,Z440⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5614 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2242,(R Z7837 u111 111),Z2242,Z2242⟩,Z3522⟩,⟨⟨(R u71 Z745 71),Z5025,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u128 128),(R Z5793 u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2535 121),Z3752⟩,⟨⟨Z975,Z5194,Z975,Z975⟩,⟨(R u116 Z1856 116),Z6995,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2826,(R (R Z4737 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨Z1920,Z7075,Z1920,Z1920⟩,Z2877⟩,⟨⟨(R u7 Z315 7),(R (R Z4828 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1325 94),(R Z5491 u120 120),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u57 Z2099 57),(R Z7528 u111 111),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326⟩,⟨⟨(R Z545 u67 67),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5660 u120 120),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2279,Z3596⟩,⟨⟨(R u1 Z814 1),(R Z5073 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5867 u120 120),Z1743,Z1743⟩,Z2613,Z3822⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4776 u12 12) u76 76),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1143 7),(R Z5310 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,Z7102,Z1963,Z1963⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4844 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,Z5526,Z1378,Z1378⟩,⟨(R (R Z2157 u46 46) u58 58),Z7613,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3424⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨Z1586,Z5696,Z1586,Z1586⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3654⟩,⟨⟨Z877,(R Z5119 u84 84),Z877,Z877⟩,⟨Z1773,(R Z6898 u111 111),Z1773,Z1773⟩,Z2655,Z3868⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z4792 u12 12) u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1184,(R Z5360 u120 120),Z1184,Z1184⟩,⟨(R u7 Z1997 7),Z7211,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,Z5588,Z1398,Z1398⟩,⟨Z2204,Z7742,Z2204,Z2204⟩,Z3472⟩,⟨⟨(R u7 Z713 7),Z4989,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1612,(R Z5771 u120 120),Z1612,Z1612⟩,(R u64 Z2464 64),Z3708⟩,⟨⟨Z938,(R Z5158 u84 84),Z938,Z938⟩,⟨Z1823,Z6949,Z1823,Z1823⟩,(R (R Z2740 u54 54) u61 61),(R Z4460 u120 120)⟩⟩,⟨⟨⟨Z271,(R (R Z4808 u12 12) u76 76),Z271,Z271⟩,⟨(R u57 Z1244 57),Z5424,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2057,(R Z7392 u111 111),Z2057,Z2057⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z476,(R (R Z4882 u12 12) u76 76),Z476,Z476⟩,⟨Z1447,Z5621,Z1447,Z1447⟩,Z2247,Z3545⟩,⟨⟨Z773,Z5037,Z773,Z773⟩,⟨(R u1 Z1672 1),(R Z5811 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2544 121),Z3763⟩,⟨⟨Z1023,(R Z5205 u120 120),Z1023,Z1023⟩,⟨(R u116 (R u68 Z1860 68) 116),Z7005,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,Z2836,(R (R Z4742 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5273,Z1105,Z1105⟩,⟨Z1924,Z7083,Z1924,Z1924⟩,(R (R Z2901 u52 52) u54 54)⟩,⟨⟨(R u71 Z320 71),(R (R Z4832 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1346,(R Z5503 u120 120),Z1346,Z1346⟩,⟨(R u121 Z2115 121),(R Z7558 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3375⟩,⟨⟨Z625,(R Z4905 u84 84),Z625,Z625⟩,⟨(R u94 Z1547 94),Z5670,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R Z2290 u76 76),Z3613⟩,⟨⟨(R u65 Z843 65),(R (R Z5085 u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z6886,Z1750,Z1750⟩,(R Z2637 u52 52),Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4780 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5324 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7118,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4848 u12 12) u76 76),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1385,Z5530,Z1385,Z1385⟩,⟨Z2164,Z7639,Z2164,Z2164⟩,Z3441⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4939,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1592,Z5703,Z1592,Z1592⟩,Z2404,Z3666⟩,⟨⟨Z885,(R Z5125 u84 84),Z885,Z885⟩,⟨Z1791,Z6922,Z1791,Z1791⟩,Z2665,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R Z5379 u120 120),Z1200,Z1200⟩,⟨(R u71 Z2016 71),Z7261,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4869 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1405,Z5593,Z1405,Z1405⟩,⟨Z2225,Z7754,Z2225,Z2225⟩,Z3501⟩,⟨⟨(R u7 Z720 7),Z4995,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1634 94),Z5778,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),Z3715⟩,⟨⟨Z958,(R Z5173 u84 84),Z958,Z958⟩,⟨Z1846,Z6961,Z1846,Z1846⟩,Z2758,Z4508⟩⟩,⟨⟨⟨Z294,(R (R Z4813 u12 12) u76 76),Z294,Z294⟩,⟨(R u121 Z1274 121),(R Z5440 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2069,Z7413,Z2069,Z2069⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z491,(R (R (R Z4886 u12 12) u76 76) u120 120),Z491,Z491⟩,⟨(R (R Z1472 u30 30) u61 61),Z5630,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2254,Z3564⟩,⟨⟨Z782,Z5046,Z782,Z782⟩,⟨(R u65 Z1700 65),Z5839,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2556,Z3780⟩,⟨⟨Z1046,(R Z5219 u120 120),Z1046,Z1046⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7039,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,Z2851,(R (R Z4746 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23222 ok23222)
