import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s36180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469212171) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1080981565829988392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192777) (lf 131956025983066) (lf 62128917192777) (lf 62128917192777)) (node (lf 139654084813030) (lf 936849887495585812) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 112710479093893) (lf 9150359763266782461976) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695688745) (lf 8855419034664868462636) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967255) (lf 8855401037858544992332) (lf 8120967255) (lf 8120967255)) (node (lf 1720444884563640414) (lf 936849888300892192) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777044238889312262) (lf 9150611964845915668504) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 483373) (lf 1117010363385823284) (lf 483373) (lf 483373)) (node (lf 1859683) (lf 9150621011627589025888) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 101166881472560) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 900814488306286632) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436416069) (lf 117660227125306) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 936823494653018120) (lf 62129454243881) (lf 62129454243881)) (lf 3227993))) (node (node (node (lf 1335443) (lf 14630469639) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 1144042956669141032) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 136354877866086) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 828747003898052630) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473609) (lf 109961363914776) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 12482723892) (lf 12282388643) (lf 12282388643)) (node (lf 12691900401952093700120) (lf 9150548947436481200212) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 8486276978811053899804) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 1117018059967332404) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 9371999958209550696550) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326251) (lf 108863999754308) (lf 3326251) (lf 3326251))) (node (node (lf 999903581619568790) (lf 136347495333928) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1044949476249747592) (lf 8855401027962940342330) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 108807751456828358694338600) (lf 6124985642184786214924) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 1144031961552699403) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575394) (lf 8486340038001930223660) (lf 128654404575394) (lf 128654404575394)) (node (lf 46734814781461) (lf 8855392028460266979400) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 8412616101106624823320) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 16643981364) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 9150666041026793046100) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195149) (lf 1044925280483311652) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349897) (lf 8633913981795782049820) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681115943860034904130) (lf 119858981978166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 61029808136231) (lf 693629113969360904) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 1071971072872398928) (lf 3309887) (lf 3309887))) (node (node (lf 3422904355) (lf 14362001448) (lf 3422904355) (lf 3422904355)) (node (lf 1053962173263995074) (lf 139651399532616) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1117024664621465800) (lf 7674539165976971395084) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162479))) (node (node (node (lf 110511187370117) (lf 83566373699608) (lf 110511187370117) (lf 110511187370117)) (node (lf 792728653582860428) (lf 8633977040986658373676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976631447) (lf 8855464086054305038408) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130791) (lf 999900282681540634) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 8265105198911463276568) (lf 117108525670547) (lf 117108525670547)) (node (lf 136351858475160) (lf 1117004865827602484) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321431) (lf 9150621006130030886998) (lf 15101321431) (lf 15101321431)) (node (lf 3326229) (lf 1071957877524906022) (lf 3326229) (lf 3326229))) (node (node (lf 120409073885339) (lf 8265096193911231774748) (lf 120409073885339) (lf 120409073885339)) (node (lf 127008023044291) (lf 9150548930943806783542) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 828759097586614280) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 999913472794427460) (lf 3195211) (lf 3195211))) (node (node (lf 55528357437477) (lf 981896874993221672) (lf 55528357437477) (lf 55528357437477)) (node (lf 13960323212) (lf 128657088397396) (lf 13960323212) (lf 13960323212)) (node (lf 1957999) (lf 828744804740546580) (lf 1957999) (lf 1957999)) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 11543085067) (lf 548869) (lf 548869)) (node (lf 12215181474) (lf 1035951066443415592) (lf 12215181474) (lf 12215181474)) (node (lf 101553901350691461298487312) (lf 126458870415456) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856913457) (lf 855765297624760340) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112160656171140) (lf 954846689523826712) (lf 112160656171140) (lf 112160656171140)) (node (lf 11215841098488869093392) (lf 9371954890327439704108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120885273) (lf 8855446073854818779212) (lf 8120885273) (lf 8120885273)) (node (lf 17114718431) (lf 7674701306558673305632) (lf 17114718431) (lf 17114718431))) (node (node (lf 118207768879251) (lf 85765396955164) (lf 118207768879251) (lf 118207768879251)) (node (lf 368669) (lf 1053962166686400564) (lf 368669) (lf 368669)) (node (lf 7181492323) (lf 9372026976508780085344) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 1044936280431722544) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 1026915279751708712) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899512329) (lf 126456320278586) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642341) (lf 8560181037701221892104) (lf 66528037642341) (lf 66528037642341)) (lf 3359067))) (node (node (node (lf 1089541) (lf 15301640203) (lf 1089541) (lf 1089541)) (node (lf 10920940888539839889416) (lf 954857684640104492) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14430150867) (lf 139653681234026) (lf 14430150867) (lf 14430150867)) (node (lf 132506789224625) (lf 6493992586751244533782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 119856968712216) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 1035930175722176564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909905995) (lf 9150593983432754987092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 2214797333) (lf 963856087936040988) (lf 2214797333) (lf 2214797333)) (node (lf 14161600707) (lf 1117019159478976564) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 9150666053121420951658) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244337) (lf 127555697705028) (lf 3244337) (lf 3244337))) (node (node (lf 1297054836503805968) (lf 963870381587218472) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 7010429357724455305228) (lf 128108608659657) (lf 128108608659657)) (lf 3359079))) (node (node (node (lf 738671712145571973) (lf 1144046255204073483) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26941055131685) (lf 117659287601196) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295908500) (lf 8265105225299742343240) (lf 14295908500) (lf 14295908500)) (node (lf 135255098540210) (lf 1044917583901917206) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1220629) (lf 8265060162915189489688) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 963880277192015924) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 8855419057754612645974) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8781695104366632828964) (lf 3162383) (lf 3162383))) (node (node (lf 828750302635278472) (lf 117658213859356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97926681115943859833552900) (lf 128655075131446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108203214782563847118569510) (lf 828750301493461000) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195205) (lf 909831583300091966) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 15435874344) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 123158993305676) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098570) (lf 828753600296828940) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342703))) (node (node (node (lf 109961364447364) (lf 963853888912687128) (lf 109961364447364) (lf 109961364447364)) (node (lf 96768634421388) (lf 7896161321232462676012) (lf 96768634421388) (lf 96768634421388)) (node (lf 135804116066455) (lf 9150620998433449492552) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 8191291202118238208026) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670533) (lf 9150548914451132366872) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341803) (lf 1008922871206674484) (lf 4228341803) (lf 4228341803)) (node (lf 17114587351) (lf 9372026971011221946454) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 8191246172719034187814) (lf 3277079) (lf 3277079))) (node (node (lf 981886983818403986) (lf 8855392004271011168284) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 126458200129735) (lf 8855464076158700388406) (lf 126458200129735) (lf 126458200129735)) (node (lf 9076870068535266394278) (lf 8560081958509419560968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 8560226107782356140102) (lf 3457357) (lf 3457357))) (node (node (lf 88255274378863047984037892) (lf 963886874261880872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 119861129461846) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897103) (lf 828750302298767380) (lf 62129856897103) (lf 62129856897103)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 12482723847) (lf 548875) (lf 548875)) (node (lf 126456052375714) (lf 1080989262411497512) (lf 126456052375714) (lf 126456052375714)) (node (lf 132505178579145) (lf 139653010145376) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662138928) (lf 1044916484390289428) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 385035) (lf 1080947480969248792) (lf 385035) (lf 385035)) (node (lf 16107577516) (lf 8855473077860397006892) (lf 16107577516) (lf 16107577516)) (node (lf 8120868937) (lf 8855491109851092566092) (lf 8120868937) (lf 8120868937)) (node (lf 2089185) (lf 999887084515262496) (lf 2089185) (lf 2089185))) (node (node (lf 14429642899) (lf 1008892084880736284) (lf 14429642899) (lf 14429642899)) (node (lf 1432179320012849198) (lf 1026943867054456884) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3408169) (lf 936845484885573680) (lf 3408169) (lf 3408169))) (node (node (lf 1564833) (lf 426024) (lf 1564833) (lf 1564833)) (node (lf 57729796874249) (lf 139650460008506) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738601) (lf 8560226073697495678984) (lf 66527500738601) (lf 66527500738601)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 16643981323) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1035922479140732972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 7822338331533634011208) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 828759098526138390) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 14227767348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 8855464092651374805076) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3482023) (lf 101166076166180) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 1144000075715215388) (lf 84122774184073) (lf 84122774184073)) (node (lf 1017928978064261315) (lf 1117024657037197364) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 127558718603428) (lf 5534689829625983565832) (lf 127558718603428) (lf 127558718603428)) (node (lf 3473717) (lf 1044943977549987910) (lf 3473717) (lf 3473717))) (node (node (lf 15100813469) (lf 12482723880) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 117661166649416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 7674512144379207122956) (lf 136905372803301) (lf 136905372803301)) (lf 3228009))) (node (node (node (lf 581639) (lf 7895909108658213191704) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 126455380754476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 8855419050058031251528) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 8043735262827291246616) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 1080973869248479284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 8634085150467459645526) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 8560081975002093977638) (lf 3293455) (lf 3293455))) (node (node (lf 10404368996933625331722) (lf 126454307012636) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98530627489893313900199942) (lf 8265042165009354391606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 828752500516749320) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 8191291221909447508030) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 17046683688) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 131955086458956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13355938164155175485482) (lf 936849886958714892) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457393))) (node (node (node (lf 352267) (lf 774702702281457688) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 1108003719927611542) (lf 9371999941716876279880) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 828753601639006240) (lf 16577650871) (lf 16577650871))) (node (node (lf 954846693886673028) (lf 9371927857734559154200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 1117009263874179124) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338081) (lf 9150593986731289870426) (lf 6510338081) (lf 6510338081)) (node (lf 3195163) (lf 8781695105466144456742) (lf 3195163) (lf 3195163))) (node (node (lf 2214830107) (lf 9150548916650155622428) (lf 2214830107) (lf 2214830107)) (node (lf 4899528773) (lf 8855491097756464660534) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 936849886690279432) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 8560226109981379395658) (lf 3244369) (lf 3244369))) (node (node (lf 125355869642914) (lf 1035944469373550632) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 128657222615126) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 828752501322055700) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1080990361923141672) (lf 26940786663433) (lf 26940786663433)) (node (lf 123159329734856) (lf 136354743648356) (lf 123159329734856) (lf 123159329734856)) (node (lf 16175194345) (lf 8191291198819703324692) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214731789) (lf 8412535036313332006936) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1026920777309929524) (lf 1466419) (lf 1466419)) (node (lf 6510157849) (lf 8265105231896812109908) (lf 6510157849) (lf 6510157849)) (node (lf 139654621692128) (lf 8781587015776552484896) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 1253401) (lf 1144000075715117084) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 1117015860944044084) (lf 17114325179) (lf 17114325179)) (node (lf 15772442819) (lf 9150666049822886068324) (lf 15772442819) (lf 15772442819)) (node (lf 3195179) (lf 936853188446388286) (lf 3195179) (lf 3195179))) (node (node (lf 1826971) (lf 123151745187880) (lf 1826971) (lf 1826971)) (node (lf 128106595147913) (lf 8265096210403906191418) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 5534689831825006821388) (lf 62129453998121) (lf 62129453998121)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 981896874993221643) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 100067101294636) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 7896161336625625464904) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 936849887629803542) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 7527172385566955733016) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 15301640244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 9150621005030519259220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 1044936279626416164) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 9150404801462079504412) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412161093) (lf 109963377180726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 1044946176573243466) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 1116994970222805032) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 126457259802696) (lf 129207314768067) (lf 129207314768067)) (node (lf 9150666052579048063176) (lf 828744804203675660) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391851))) (node (node (node (lf 79791760533807327459983364) (lf 8633778871607937433624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 139649520484396) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839052823) (lf 8634085142770878251080) (lf 5839052823) (lf 5839052823)) (node (lf 7986798679) (lf 8191120065332397817882) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980732527781374738436) (lf 8855392002071987912728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 963882476215304244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357932669026382) (lf 8486529212276024311894) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3195157) (lf 909828290939273254) (lf 3195157) (lf 3195157))) (node (node (lf 12550643867) (lf 139648446742556) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 9371900852629469298742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 936857579513495620) (lf 3260743) (lf 3260743))) (node (node (lf 29139809902627) (lf 1035937872303685672) (lf 29139809902627) (lf 29139809902627)) (node (lf 13960323274) (lf 119860995244116) (lf 13960323274) (lf 13960323274)) (node (lf 130857656139978) (lf 999876089398984716) (lf 130857656139978) (lf 130857656139978)) (lf 3391859))) (node (node (node (lf 80999653353768227677749252) (lf 7895981166252251250712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8855401020266358947884) (lf 4228243495) (lf 4228243495)) (node (lf 5839167561) (lf 8412670172889455689804) (lf 5839167561) (lf 5839167561)) (node (lf 16712016057) (lf 7674638256163890004000) (lf 16712016057) (lf 16712016057))) (node (node (lf 47832447000599) (lf 9150593950447406153752) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155389082) (lf 1026938369496236084) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025113761) (lf 9372063002007264231514) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 936849888971980842) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 9150611967044938924060) (lf 1946329101) (lf 1946329101)) (node (lf 44535120453641) (lf 9372062982216054931510) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 7674701293364533772296) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 8781650092559614853200) (lf 3424597) (lf 3424597))) (node (node (lf 56628003282983) (lf 1144030862041055272) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750395977) (lf 123159932829786) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485287) (lf 7674593213570546450452) (lf 140203773485287) (lf 140203773485287)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 327687) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 1117010363385823272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 101553901350691461298487368) (lf 136354072559706) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139654017663206) (lf 999900282278887444) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112711552835717) (lf 9371720692151699734552) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 8412724198492798189612) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510272537) (lf 8855419052257054507084) (lf 6510272537) (lf 6510272537)) (node (lf 1720444884563640382) (lf 999900283084193824) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777044238822162438) (lf 9371972893730832941080) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 483357) (lf 1144031961552699444) (lf 483357) (lf 483357)) (node (lf 6913040483) (lf 9371981940512506298464) (lf 6913040483) (lf 6913040483)) (node (lf 3260709) (lf 891813893100847152) (lf 3260709) (lf 3260709))) (node (node (lf 720662262378037388) (lf 954857684640038952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729796874309) (lf 119859250413626) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 999873890375729160) (lf 66527500755017) (lf 66527500755017)) (lf 3277145))) (node (node (node (lf 1597587) (lf 14630469643) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 1117024657037197352) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 139653412798566) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 6051252714582900473878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 954865381221548084) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449786056728) (lf 8412724220483030745172) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3252619) (lf 8560036937906308562980) (lf 3252619) (lf 3252619))) (node (node (lf 2214797335) (lf 9150359765465805717532) (lf 2214797335) (lf 2214797335)) (node (lf 5033730115) (lf 1144039658134208564) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 9150666050922397696102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 111063023042628) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 139646432870440) (lf 1318945) (lf 1318945)) (node (lf 127556839325832) (lf 8855419042361449857082) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807751488355205353373736) (lf 6272559594774731063308) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 1053962166686400523) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578930204834) (lf 109962706092076) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704818709) (lf 9150539933640156676168) (lf 5704818709) (lf 5704818709)) (node (lf 1859795) (lf 7674701301061115166742) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 8633977029991542095896) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 17046683700) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489179290) (lf 9372026969911710318676) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244301) (lf 8560199067492894195748) (lf 3244301) (lf 3244301))) (node (node (lf 720660063086346376) (lf 109961632350236) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926090784102505085681668) (lf 123157516910646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 7674539163777948139528) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3350935) (lf 1044957171689521246) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 14630469672) (lf 11208532131) (lf 11208532131)) (node (lf 128657491845314) (lf 116561923440716) (lf 128657491845314) (lf 128657491845314)) (node (lf 1117024664621449416) (lf 828750301761896460) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260783))) (node (node (node (lf 10201669764) (lf 837753097467265048) (lf 10201669764) (lf 10201669764)) (node (lf 96768634470564) (lf 8855337969871575646252) (lf 96768634470564) (lf 96768634470564)) (node (lf 118211661586583) (lf 9150611991234194735176) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 1044936278955327514) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657349) (lf 8412679151501408124952) (lf 86321931657349) (lf 86321931657349)) (node (lf 136351858475160) (lf 1144026463994478644) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202699612375) (lf 9371981935014948159574) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162391) (lf 7674701309857208188966) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 8412670146501176623132) (lf 12550627475) (lf 12550627475)) (node (lf 117661167575234) (lf 8412724203990356328502) (lf 117661167575234) (lf 117661167575234)) (node (lf 131407143297191) (lf 7010555456314998652936) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 1044949469739221060) (lf 3293515) (lf 3293515))) (node (node (lf 55528894308389) (lf 1008918473160097832) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465227) (lf 131955623329876) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 7674521155976508391444) (lf 62129856929895) (lf 62129856929895)) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 425995) (lf 155655) (lf 155655)) (node (lf 15436406946) (lf 1117015860944044072) (lf 15436406946) (lf 15436406946)) (node (lf 101553901350691461298454544) (lf 128657893703776) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 7674701299961603538964) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112161729912964) (lf 963853888912785432) (lf 112161729912964) (lf 112161729912964)) (node (lf 91882494582086001678942224) (lf 8855464070661142249516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510256201) (lf 9150593979034708475980) (lf 6510256201) (lf 6510256201)) (node (lf 1148553160883421374) (lf 8191210140623480274976) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12282175639) (lf 837755296490520604) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 1080983764853276724) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 9372063005305799114848) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 1071957878195994672) (lf 3260711) (lf 3260711))) (node (node (lf 87971467526284) (lf 1035922479140667432) (lf 87971467526284) (lf 87971467526284)) (node (lf 57729259970569) (lf 128655343566906) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 7674755336560062316552) (lf 62129454227529) (lf 62129454227529)) (lf 3391835))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331913224) (lf 963864884029063212) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698586323) (lf 136355548954736) (lf 14698586323) (lf 14698586323)) (node (lf 16174948529) (lf 828752501456273430) (lf 16174948529) (lf 16174948529))) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 1053944574500094004) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 9371954912317672259668) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 8191147092427720228900) (lf 3326211) (lf 3326211))) (node (node (lf 1677893641) (lf 1026906483658752028) (lf 1677893641) (lf 1677893641)) (node (lf 15235342531) (lf 1144040757645852724) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 9372063010803357253738) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309873) (lf 130854232637508) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164750401552) (lf 1008906378532012072) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 50033081294923) (lf 9372026955618059157562) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 666609715228344332) (lf 136905372803303) (lf 136905372803303)) (lf 3408231))) (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (node (lf 3288703019) (lf 119858310889516) (lf 3288703019) (lf 3288703019)) (node (lf 14295908500) (lf 9150548940839411433544) (lf 14295908500) (lf 14295908500)) (node (lf 8523817079) (lf 8560289131788860375062) (lf 8523817079) (lf 8523817079))) (node (node (lf 29138736029715) (lf 8412634115505134338072) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015642742935) (lf 1008916274136809524) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 9150566962934502342742) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635262088) (lf 119857237147676) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97926681115943860034904068) (lf 131953610063926) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608643271) (lf 7674566185375712411656) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 936853181466968126) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 15704342568) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 125358016593996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098538) (lf 855785093665898508) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375473))) (node (node (node (lf 13423018121) (lf 1008889885857480728) (lf 13423018121) (lf 13423018121)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553951430) (lf 9371981927318366765128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783927) (lf 8560226083593100328986) (lf 17114783927) (lf 17114783927))) (node (node (lf 702645114753925252) (lf 9371909843336049639448) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638576115755) (lf 1026937269984591924) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144037465621479638) (lf 9372062999808240975958) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293463) (lf 8560226090190170095654) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 126458200121538) (lf 9371972910223507357750) (lf 126458200121538) (lf 126458200121538)) (node (lf 8781695141208057757862) (lf 855785093397463048) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 8560289158177139441734) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565667) (lf 981901273039798312) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 123159664394326) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574799) (lf 7674566191972782178324) (lf 69826572574799) (lf 69826572574799)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 12482723851) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 1117018059967332392) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353741) (lf 126459138850916) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 1071938082557165588) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647215) (lf 1116976278525083672) (lf 647215) (lf 647215)) (node (lf 16107577516) (lf 8855491092258906521644) (lf 16107577516) (lf 16107577516)) (node (lf 5704851481) (lf 9150666036628746534988) (lf 5704851481) (lf 5704851481)) (node (lf 2040049) (lf 1044923081460056096) (lf 2040049) (lf 2040049))) (node (node (lf 118209782145171) (lf 1026906483658653724) (lf 118209782145171) (lf 118209782145171)) (node (lf 1432213954964668462) (lf 1035951066443415604) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15772475619) (lf 9371981942711529554020) (lf 15772475619) (lf 15772475619)) (node (lf 3457321) (lf 104465953226814) (lf 3457321) (lf 3457321))) (node (node (lf 1826977) (lf 116553870114856) (lf 1826977) (lf 1826977)) (node (lf 7047028745) (lf 8486403096093294919738) (lf 7047028745) (lf 7047028745)) (node (lf 57731139051561) (lf 8781587002582412951560) (lf 57731139051561) (lf 57731139051561)) (lf 3211615))) (node (node (node (lf 1409392645) (lf 17046683659) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1053936877918650412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134467) (lf 8043699260418551283784) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 855785094336987158) (lf 974899) (lf 974899))) (node (node (lf 82814444134824463330082835) (lf 131951596797976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 14362001460) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 9150611997831264501844) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 891813892295540772) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 100066027552796) (lf 101715094462613) (lf 101715094462613)) (node (lf 55530236715075) (lf 1144046255204073524) (lf 55530236715075) (lf 55530236715075)) (node (lf 127558718603428) (lf 5903624711100845686792) (lf 127558718603428) (lf 127558718603428)) (node (lf 3506485) (lf 1071965575314260038) (lf 3506485) (lf 3506485))) (node (node (lf 15100813465) (lf 963872580610506792) (lf 15100813465) (lf 15100813465)) (node (lf 120410282221763) (lf 119860189937736) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789388489) (lf 8191020978444014092300) (lf 132506789388489) (lf 132506789388489)) (lf 3309929))) (node (node (node (lf 1122313) (lf 8043483061248158040088) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 128654404042796) (lf 3288703013) (lf 3288703013)) (node (lf 5839151175) (lf 9371927884122838220872) (lf 5839151175) (lf 5839151175)) (node (lf 8523800679) (lf 828752501724708890) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190509573) (lf 8265096191712208519192) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 1117002666804314164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 8855446079352376918102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 855785095410728998) (lf 3326223) (lf 3326223))) (node (node (lf 10404369013426366930954) (lf 128653330300956) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 98531217785703672605851654) (lf 9150503894947532996662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 7674584199774221926408) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 8560226103384309628990) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 918844280247222312) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 136353133035596) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962059) (lf 999900281742016524) (lf 131407411962059) (lf 131407411962059)) (lf 3482023))) (node (node (node (lf 614411) (lf 94568200896536) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 8043744281021662281772) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553853078) (lf 9150666034429723279432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 7674593220167616217120) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 8412724187497681911832) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 1144030862041055284) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 9371972930014716657754) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 828759099868315690) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 8486511165991677591580) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 9371999931821271629878) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 999900281473581064) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 8781587038866296668234) (lf 3260753) (lf 3260753))) (node (node (lf 125355399856260) (lf 1053958868151468072) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 131955757547606) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 7674584206371291693076) (lf 132507192090855) (lf 132507192090855)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 14227767303) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 1117019159478976552) (lf 57727649128487) (lf 57727649128487)) (node (lf 131955422757064) (lf 139653278580836) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192074449) (lf 8560226080294565445652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473613) (lf 102264782405656) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1080963973643681844) (lf 3691421747) (lf 3691421747)) (node (lf 8120967193) (lf 8412679184486756958292) (lf 8120967193) (lf 8120967193)) (node (lf 3162371) (lf 8560289137286418513952) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 94568469331996) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325175) (lf 1144037459110920244) (lf 17114325175) (lf 17114325175)) (node (lf 15772442787) (lf 9372026978707803340900) (lf 15772442787) (lf 15772442787)) (node (lf 3244331) (lf 999903583229689918) (lf 3244331) (lf 3244331))) (node (node (lf 1564823) (lf 125351036878888) (lf 1564823) (lf 1564823)) (node (lf 128107132035209) (lf 8634031091878768312378) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 5682263784414951669772) (lf 66527500509225) (lf 66527500509225)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1053954470104891403) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 102266124582956) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 8265096218100487585864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1666396739890462770) (lf 999900282413105174) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 7822320290746845429784) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 15435874356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 9371981933915436531796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 1071957877390688292) (lf 3293449) (lf 3293449))) (node (node (lf 88520954912905) (lf 102265050841116) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530505183301) (lf 112162400469046) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 6051207670890045292552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424567) (lf 1071967774337515594) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 13422362664) (lf 2617548835) (lf 2617548835)) (node (lf 119860459299010) (lf 128656283091016) (lf 119860459299010) (lf 119860459299010)) (node (lf 1117024664621465828) (lf 6272586616372495335436) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3441003))) (node (node (node (lf 79791760605864921497911300) (lf 9150287705672744402968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 7822320301741961707564) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 9150593976835685220424) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 855785094605422618) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 9150539907251877609496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614297241) (lf 981896874993221684) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913288357932668993614) (lf 8634103164865969160278) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3227925) (lf 936849888703545382) (lf 3227925) (lf 3227925))) (node (node (lf 14698127515) (lf 7822320292945868685340) (lf 14698127515) (lf 14698127515)) (node (lf 118210990497987) (lf 8265105215404137693238) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143526567) (lf 7010510420318724866056) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 1044943972181000260) (lf 3293511) (lf 3293511))) (node (node (lf 55528088969251) (lf 1080973869248479272) (lf 55528088969251) (lf 55528088969251)) (node (lf 114362968260748) (lf 123159530176596) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857656139946) (lf 1044912086343778316) (lf 130857656139946) (lf 130857656139946)) (lf 3424627))) (node (node (node (lf 81000833945388945089052676) (lf 8043555118842196099096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 8120885333) (lf 9150539935839179931724) (lf 8120885333) (lf 8120885333)) (node (lf 136905708339384) (lf 855785095008075808) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10256632912558071889926) (lf 9371954879332323426328) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 102816283967642) (lf 1035945568885194804) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321377) (lf 8486529217773582450784) (lf 15101321377) (lf 15101321377)) (node (lf 3277089) (lf 999900283755282474) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397525) (lf 9371972895929856196636) (lf 88521223397525) (lf 88521223397525)) (node (lf 7047028807) (lf 109963645616186) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 8560145008904202862600) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490133) (lf 8781695128555888640080) (lf 3490133) (lf 3490133))) (node (node (lf 56628540153895) (lf 1008923970718318632) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843418185) (lf 125358956118106) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 7674638249566820237332) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 139646432772107) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1144031961552699432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553310987325458780586000) (lf 139652607492186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1044936278552674324) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 10200973336) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672337) (lf 8486511174787770613804) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120885321) (lf 8412724216084984234060) (lf 8120885321) (lf 8120885321)) (node (lf 1720444884563509310) (lf 1044936279357980704) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10268893331) (lf 8855473066865280729112) (lf 10268893331) (lf 10268893331)) (node (lf 434221) (lf 1008926169741606964) (lf 434221) (lf 434221)) (node (lf 7181475939) (lf 9150639026026098540640) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 936849889374634032) (lf 3162407) (lf 3162407))) (node (node (lf 87971467575444) (lf 963864884028997672) (lf 87971467575444) (lf 87971467575444)) (node (lf 44535120437257) (lf 123157785346106) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 1044909887320522760) (lf 66527500754985) (lf 66527500754985)) (lf 3293529))) (node (node (node (lf 1597603) (lf 15033171979) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 1144046255204073512) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 131957099724906) (lf 6107603027) (lf 6107603027)) (node (lf 16175145169) (lf 828750302432985110) (lf 16175145169) (lf 16175145169))) (node (node (lf 3288604689) (lf 116558433779736) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 963872580610506804) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449651839000) (lf 8486511196778003169364) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3260675) (lf 828759099465662500) (lf 3260675) (lf 3260675))) (node (node (lf 1677910025) (lf 10469408796) (lf 1677910025) (lf 1677910025)) (node (lf 5033746499) (lf 1053968763756265524) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339076) (lf 9372026979807314968678) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178801) (lf 114361557975108) (lf 3178801) (lf 3178801))) (node (node (lf 18143888220177) (lf 12214255656) (lf 18143888220177) (lf 18143888220177)) (node (lf 1044949476249747592) (lf 8855464078357723643962) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789404901) (lf 6493920523659648335884) (lf 132506789404901) (lf 132506789404901)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 1144034160575987723) (lf 11074117765) (lf 11074117765)) (node (lf 128655344099490) (lf 112161729380396) (lf 128655344099490) (lf 128655344099490)) (node (lf 1531270608053633044) (lf 9371900862525073948744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 8191210135125922136086) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 8855337958876459368472) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 918844280247222324) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410617757850) (lf 9372062998708729348180) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260685) (lf 8560226089090658467876) (lf 3260685) (lf 3260685))) (node (node (lf 828750302635278484) (lf 112160655638556) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926681079912863791333380) (lf 125356540198966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 8559982879317617229832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 15033172008) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 117661435084876) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 7674566187574735667212) (lf 1925227) (lf 1925227)) (lf 3285391))) (node (node (node (lf 109961364447364) (lf 10200875032) (lf 109961364447364) (lf 109961364447364)) (node (lf 96768634470540) (lf 8265060173910305767468) (lf 96768634470540) (lf 96768634470540)) (node (lf 135804653068487) (lf 8634112164368642523208) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130743) (lf 936833390257668122) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525703317) (lf 8486466127796380549144) (lf 117108525703317) (lf 117108525703317)) (node (lf 16644513944) (lf 963886874261880884) (lf 16644513944) (lf 16644513944)) (node (lf 14967070935) (lf 9150639020528540401750) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 8560145025396877279270) (lf 3211543) (lf 3211543))) (node (node (lf 14698373275) (lf 8486457122796149047324) (lf 14698373275) (lf 14698373275)) (node (lf 126457260597442) (lf 8855446061760190873654) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805189808295) (lf 792708305771692040) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 1071971067906097220) (lf 3375437) (lf 3375437))) (node (node (lf 55528894341157) (lf 1026932871938015272) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 136353669906516) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 828747003763834900) (lf 69826572574827) (lf 69826572574827)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 139646432870411) (lf 155659) (lf 155659)) (node (lf 126456052375714) (lf 1144037459110920232) (lf 126456052375714) (lf 126456052375714)) (node (lf 101553901350691461164236816) (lf 131956428636256) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 936830091722784788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385041) (lf 1008889885857579032) (lf 385041) (lf 385041)) (node (lf 11216124826914795094032) (lf 9371972904725949218860) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8120967253) (lf 9150611993433217990732) (lf 8120967253) (lf 8120967253)) (node (lf 2089209) (lf 8560145022098342395936) (lf 2089209) (lf 2089209))) (node (node (lf 14429659287) (lf 10469310492) (lf 14429659287) (lf 14429659287)) (node (lf 69823216705591) (lf 1117012562409111604) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 8634112179761805312100) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 7674701315354766327856) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 1080958476085461032) (lf 1319067) (lf 1319067)) (node (lf 7047094345) (lf 131953878499386) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227497) (lf 8560199052099731406856) (lf 62129454227497) (lf 62129454227497)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 15704342539) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1008900880973856812) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 139654083887216) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367650955440) (lf 8560027923010472411158) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 13422362676) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 8486529211176512684116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935))) (node (node (lf 2214797321) (lf 1035913683047710748) (lf 2214797321) (lf 2214797321)) (node (lf 14161633475) (lf 1080992560946430004) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 9372063014101892137072) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391797) (lf 936857586492899398) (lf 3391797) (lf 3391797))) (node (node (lf 1297089471455625232) (lf 1026920777309929512) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 58829979623499) (lf 112163608428616) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404873) (lf 7305577262904345001996) (lf 132506789404873) (lf 132506789404873)) (lf 3424615))) (node (node (node (lf 188423) (lf 7526974227183351070744) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295908500) (lf 9371909869724328706120) (lf 14295908500) (lf 14295908500)) (node (lf 8121147495) (lf 6272613645666841002010) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004497941) (lf 8855355973274968883224) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 1035937872303685684) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701915) (lf 8412724221582542372950) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 6125057697579801018376) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260741) (lf 1044939574134472766) (lf 3260741) (lf 3260741))) (node (node (lf 12013854883) (lf 16107044904) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 126457528238156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 101164465553420) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408241))) (node (node (node (lf 106507) (lf 1026904284635398168) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 8412670155297269645356) (lf 3288719399) (lf 3288719399)) (node (lf 999917328870719638) (lf 8855491107652069310536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 828752502127362080) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822122132367603810436) (lf 8265123213309972791320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638576050203) (lf 1035944469373550644) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 8560289140584953397286) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 9371900838335818137628) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 8855473083357955145782) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 101164197117960) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 8781650087062056714310) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565637) (lf 1008922871206674472) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 125358687682646) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 8191075026037589147668) (lf 69826438324327) (lf 69826438324327)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 13422362631) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 1144039658134208552) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353737) (lf 128658162139236) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 7674755343157132083220) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9961593105863934033926) (lf 1143997876691959832) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1966257) (lf 12214255668) (lf 1966257) (lf 1966257)) (node (lf 8120868889) (lf 9372026965513663807564) (lf 8120868889) (lf 8120868889)) (node (lf 2040033) (lf 8191291205416773091360) (lf 2040033) (lf 2040033))) (node (node (lf 14429905047) (lf 1035913683047612444) (lf 14429905047) (lf 14429905047)) (node (lf 12819325111) (lf 1053965465221333044) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 8855491123045232099428) (lf 15504007363) (lf 15504007363)) (node (lf 3522857) (lf 891817192172601406) (lf 3522857) (lf 3522857))) (node (node (lf 1269911) (lf 117653515960360) (lf 1269911) (lf 1269911)) (node (lf 128107132035271) (lf 9371864826031473524794) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 8560289124092278980616) (lf 66528037642313) (lf 66528037642313)) (lf 3277151))) (node (node (node (lf 2483134469) (lf 954873077803057159) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1080958476085526572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 8265060189303468556360) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 101165136642070) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 14630469684) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 8634112170965712289876) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 936849888569327652) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929289) (lf 8264961085922410414108) (lf 88520954929289) (lf 88520954929289)) (node (lf 55530505150531) (lf 1144050653250650164) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369781412) (lf 828743704423596040) (lf 15369781412) (lf 15369781412)) (node (lf 3522869) (lf 936859785516154954) (lf 3522869) (lf 3522869))) (node (node (lf 123705863938201) (lf 1035930175722176552) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206375243971) (lf 123158724870216) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835899593) (lf 8559955859918876213260) (lf 136904835899593) (lf 136904835899593)) (lf 3342697))) (node (node (node (lf 40134926016521) (lf 8264843990133075312664) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055082509) (lf 131952938975276) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054855) (lf 8412724213885960978504) (lf 6376054855) (lf 6376054855)) (node (lf 8523800663) (lf 828753601236353050) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 8412670144302153367576) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1144024264971190324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 9150593984532266614870) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522835) (lf 101166210383910) (lf 3522835) (lf 3522835))) (node (node (lf 10404369013426299748362) (lf 131951865233436) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 98531217821732469624815622) (lf 8486457137089800208438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 8560027915313891016712) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 8560289153779092930622) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 954873077803057192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920055308) (lf 139651667968076) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411765419) (lf 1044936278015803404) (lf 131407411765419) (lf 131407411765419)) (lf 3506545))) (node (node (node (lf 1155085) (lf 7379472332187444281368) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 8265105209906579554348) (lf 4228243499) (lf 4228243499)) (node (lf 9076798001593970114710) (lf 9372026963314640552008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716307161192) (lf 828755800662294560) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954848893111279748) (lf 8486511163792654336024) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 104466155454634) (lf 981902372551442484) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510223393) (lf 9150621008329054142554) (lf 6510223393) (lf 6510223393)) (node (lf 3178785) (lf 855785095679164458) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 9150593952646429409308) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 9150666024534118629430) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 1044936277747367944) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 8560289160376162697290) (lf 3342673) (lf 3342673))) (node (node (lf 125355869642884) (lf 1080980466318344232) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 136353804124246) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 8560027921910960783380) (lf 140203907735787) (lf 140203907735787)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 14227767307) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 1144040757645852712) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429430988) (lf 128658296356966) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192074417) (lf 8560289130689348747284) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 7896044216647034552344) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1116992771199516724) (lf 3959873587) (lf 3959873587)) (node (lf 8120770585) (lf 8486466160781729382484) (lf 8120770585) (lf 8120770585)) (node (lf 3187075) (lf 8781695102167609573408) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 7822194192156302082076) (lf 13745439023113) (lf 13745439023113)) (node (lf 139650796044470) (lf 1035953265466703924) (lf 139650796044470) (lf 139650796044470)) (node (lf 8634112179769926238370) (lf 9372063007504822370404) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260715) (lf 1044939579503476798) (lf 3260715) (lf 3260715))) (node (node (lf 1826967) (lf 126450682724392) (lf 1826967) (lf 1826967)) (node (lf 127557309112518) (lf 8265105217603160948794) (lf 127557309112518) (lf 127557309112518)) (node (lf 108807751488355205487820872) (lf 5903624713299868942348) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 1144026463994478603) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 7822257251347178405932) (lf 129205167022243) (lf 129205167022243)) (node (lf 1744981) (lf 8412670170690432434248) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 1044936278686892054) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 7896107267041817853976) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 15704342580) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 8855491114249139077204) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7674701308757696561188) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349909) (lf 7822257242551085383708) (lf 101715631349909) (lf 101715631349909)) (node (lf 55531042054213) (lf 116560447045686) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 828744803935240200) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162431) (lf 999913478834339920) (lf 3162431) (lf 3162431))) (node (node (lf 2885984291) (lf 13690830888) (lf 2885984291) (lf 2885984291)) (node (lf 128656552321218) (lf 131954818023496) (lf 128656552321218) (lf 128656552321218)) (node (lf 1080992019110461640) (lf 828747003226963980) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457387))) (node (node (node (lf 79791760605869319544422404) (lf 9371648634557661675544) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 7896107278036934131756) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 9371954905720602493000) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 101165405077530) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 9371900836136794882072) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416630936) (lf 1008918473160097844) (lf 12416630936) (lf 12416630936)) (node (lf 123710025195735) (lf 9150611998930776129622) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 999900283486847014) (lf 3277077) (lf 3277077))) (node (node (lf 102814874558611) (lf 8265042150715703230492) (lf 102814874558611) (lf 102814874558611)) (node (lf 127007083520195) (lf 8412679167994082541622) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 7674593206973476683784) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 936859778536783940) (lf 3342663) (lf 3342663))) (node (node (lf 55528894275619) (lf 1117002666804314152) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362968260748) (lf 125358553464916) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857655943338) (lf 8560289126291302236172) (lf 130857655943338) (lf 130857655943338)) (lf 3473779))) (node (node (node (lf 81000834017446539126980612) (lf 8264916047727113371672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 8265123224305089069100) (lf 7449600047) (lf 7449600047)) (node (lf 5839167513) (lf 8265105227498765598796) (lf 5839167513) (lf 5839167513)) (node (lf 2089087) (lf 101165807730720) (lf 2089087) (lf 2089087))) (node (node (lf 10256777027746147745798) (lf 8486529178191163850776) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855786745484361882) (lf 1053959967663112244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101206689) (lf 9371972933313251541088) (lf 15101206689) (lf 15101206689)) (node (lf 3326241) (lf 8560289142783976652842) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397517) (lf 837764092583575592) (lf 88521223397517) (lf 88521223397517)) (node (lf 4899528713) (lf 112162668904506) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642343) (lf 891787497708224520) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178841) (lf 8781695136252470034526) (lf 3178841) (lf 3178841))) (node (node (lf 56628540203047) (lf 1026938369496236072) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192781) (lf 126458467762266) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957436268774) (lf 855785094202769428) (lf 131957436268774) (lf 131957436268774)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 11543085063) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 1026943867054456872) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901283135817486237712) (lf 125359358771296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 1071957876316946452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94568470126724) (lf 900803493190074392) (lf 94568470126724) (lf 94568470126724)) (node (lf 62125695639569) (lf 9150593961442522431532) (lf 62125695639569) (lf 62125695639569)) (node (lf 5839069209) (lf 8486511192379956658252) (lf 5839069209) (lf 5839069209)) (node (lf 1720444884026638398) (lf 1071957877122252832) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615582834835) (lf 774704900767809564) (lf 100615582834835) (lf 100615582834835)) (node (lf 434205) (lf 1026940568519524404) (lf 434205) (lf 434205)) (node (lf 6778806307) (lf 9150666047623862812768) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 999900284157935664) (lf 3211559) (lf 3211559))) (node (node (lf 87971467575436) (lf 1008900880973791272) (lf 87971467575436) (lf 87971467575436)) (node (lf 7047028805) (lf 125356808634426) (lf 7047028805) (lf 7047028805)) (node (lf 57731273269289) (lf 7674737322161552801800) (lf 57731273269289) (lf 57731273269289)) (lf 3342681))) (node (node (node (lf 106663500726404) (lf 15301640199) (lf 106663500726404) (lf 106663500726404)) (node (lf 10920940892388331929636) (lf 11543150636) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6107619411) (lf 136355146301546) (lf 6107619411) (lf 6107619411)) (node (lf 16175145137) (lf 7674566193072293806102) (lf 16175145137) (lf 16175145137))) (node (node (lf 5436088337) (lf 117657945423896) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1026922976333217844) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 8855446078252865290324) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 792723698934480932) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 954848888547082268) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624729795) (lf 1080990361923141684) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 9372063008604333998182) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211569) (lf 122058139484228) (lf 3211569) (lf 3211569))) (node (node (lf 53328528777241) (lf 954863182198259752) (lf 53328528777241) (lf 53328528777241)) (node (lf 127557309112456) (lf 9150611983537613340730) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835916005) (lf 828743704692031500) (lf 136904835916005) (lf 136904835916005)) (lf 3539301))) (node (node (node (lf 11074183301) (lf 1144037459110920203) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 1745106) (lf 8043744296414825070664) (lf 1745106) (lf 1745106)) (node (lf 1728691) (lf 999881586957123606) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 7822338305145354944536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 954873077803057204) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 8412697199984778100822) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 8560289139485441769508) (lf 3326221) (lf 3326221))) (node (node (lf 828746454143238280) (lf 116558702215196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115941660810297348) (lf 126456051843126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214755541699262988326) (lf 6051252706886319079432) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178821) (lf 1071984267011932264) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 119860458373196) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 8560027917512914272268) (lf 61030076604459) (lf 61030076604459)) (lf 3309935))) (node (node (node (lf 13422895236) (lf 954846689523728408) (lf 13422895236) (lf 13422895236)) (node (lf 95119165653132) (lf 8412634126500250615852) (lf 95119165653132) (lf 95119165653132)) (node (lf 122609976533143) (lf 8855473093253559795784) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 1044919782925172762) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235077) (lf 8855401009271242670104) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 981901273039798324) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 9150666042126304673878) (lf 17114587355) (lf 17114587355)) (node (lf 3227927) (lf 936839987327434790) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 8634031075386093895708) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035945575462789314) (lf 9150593966940080570422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266394310) (lf 7674638242969750470664) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391821) (lf 1044957166320730180) (lf 3391821) (lf 3391821))) (node (node (lf 88253503491431971867082756) (lf 1053954470104891432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6376005711) (lf 139652204838996) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574823) (lf 7674539170375017906196) (lf 69826572574823) (lf 69826572574823)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 12214255627) (lf 286731) (lf 286731)) (node (lf 15436529831) (lf 1035953265466703912) (lf 15436529831) (lf 15436529831)) (node (lf 123709085556937) (lf 136354475212896) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662138960) (lf 999880487445495828) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647185) (lf 1026904284635496472) (lf 647185) (lf 647185)) (node (lf 1450156) (lf 8634112148975479734316) (lf 1450156) (lf 1450156)) (node (lf 6510256153) (lf 8855473095452583051340) (lf 6510256153) (lf 6510256153)) (node (lf 2089201) (lf 936836688792551456) (lf 2089201) (lf 2089201))) (node (node (lf 118209782161559) (lf 954848888546983964) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823216672815) (lf 1144034160575987764) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789635) (lf 8855473108646722584676) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 8560145030894435418160) (lf 3326247) (lf 3326247))) (node (node (lf 1319063) (lf 1144008871808172072) (lf 1319063) (lf 1319063)) (node (lf 5436416009) (lf 136351925076026) (lf 5436416009) (lf 5436416009)) (node (lf 66527500738633) (lf 8191291192222633558024) (lf 66527500738633) (lf 66527500738633)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 16107044875) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 1026915279751774252) (lf 32438613270563) (lf 32438613270563)) (node (lf 14295916691) (lf 139654620758136) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 828753600967917590) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 126454038577176) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 13690830900) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 8634103163766457532500) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3449251) (lf 855785095276511268) (lf 3449251) (lf 3449251))) (node (node (lf 88520954929301) (lf 1053928081825628188) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235375299) (lf 1144042956669141044) (lf 15235375299) (lf 15235375299)) (node (lf 15571132642) (lf 5460866824533992112136) (lf 15571132642) (lf 15571132642)) (node (lf 3424565) (lf 999907981276201030) (lf 3424565) (lf 3424565))) (node (node (lf 10805813401) (lf 1035927976698888232) (lf 10805813401) (lf 10805813401)) (node (lf 99739700883462732043010058) (lf 116561655005256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 7453151215494289850380) (lf 136904835915977) (lf 136904835915977)) (lf 3457383))) (node (node (node (lf 319495) (lf 7822122132363240767512) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 125355869110316) (lf 3020251173) (lf 3020251173)) (node (lf 1745044) (lf 8265123239698251857992) (lf 1745044) (lf 1745044)) (node (lf 8121147479) (lf 828750302701420570) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 7896161310237346398232) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 1053952271081603124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 8486511197877514797142) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 7010555472807673069606) (lf 3260687) (lf 3260687))) (node (node (lf 10404224881745549475850) (lf 125354795368476) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 56630687899719) (lf 139650191573046) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 6493992579054663139336) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293509) (lf 8191246185913173721150) (lf 3293509) (lf 3293509))) (node (node (lf 15235080355) (lf 16643981352) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 128656551526476) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 909828289194442764) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441009))) (node (node (node (lf 221195) (lf 1116976278524985368) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 8855392013067104190508) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951382) (lf 9150639012831959007304) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 8560027928508030550048) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848893111279762) (lf 8412697165899917639704) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015911276699) (lf 1053958868151468084) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338129) (lf 8855446081551400173658) (lf 6510338129) (lf 6510338129)) (node (lf 3162395) (lf 8781650069469870669862) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 8265105201110486532124) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 9371981917422762115126) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 891813890416492552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 8191291228506517274698) (lf 3211601) (lf 3211601))) (node (node (lf 94569074278532) (lf 1026937269984591912) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 126458199326806) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 8560009907512451268628) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 13422362635) (lf 548899) (lf 548899)) (node (lf 57727112241189) (lf 1053968763756265512) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069898653896) (lf 131956697071716) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792259289136) (lf 8191264177221939052564) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1140957193) (lf 100065759117336) (lf 1140957193) (lf 1140957193)) (node (lf 16107577516) (lf 963870381587218484) (lf 16107577516) (lf 16107577516)) (node (lf 8120967241) (lf 9372062994310682837068) (lf 8120967241) (lf 8120967241)) (node (lf 1974497) (lf 8560226086891635212320) (lf 1974497) (lf 1974497))) (node (node (lf 963870386017198226) (lf 1080949679992406044) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 140200551866551) (lf 1080987063388209204) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007331) (lf 9371999957110039068772) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 909831590682116158) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 119852807651368) (lf 1564827) (lf 1564827)) (node (lf 114912455614601) (lf 7896161328929044070458) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 8781695088973470040072) (lf 66528037642281) (lf 66528037642281)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 1008916274136809479) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 1144008871808237612) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 9150503904843137646664) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 891813891356016662) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 15033172020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 8855473099850629562452) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 999900283352629284) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349911) (lf 8633895967397272535068) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042021443) (lf 102266795671606) (lf 55531042021443) (lf 55531042021443)) (node (lf 15571132580) (lf 7674512142180183867400) (lf 15571132580) (lf 15571132580)) (node (lf 3359031) (lf 999910180299456586) (lf 3359031) (lf 3359031))) (node (node (lf 123156108116120) (lf 1053944574500093992) (lf 123156108116120) (lf 123156108116120)) (node (lf 129207314784459) (lf 125357748158536) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 8781316788803793485836) (lf 136905372803273) (lf 136905372803273)) (lf 3359083))) (node (node (node (lf 79790579942186610048679940) (lf 8412417942723020161048) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068262641749675245580) (lf 136350985551916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376054807) (lf 8486511190180933402696) (lf 6376054807) (lf 6376054807)) (node (lf 8523800631) (lf 7674611231267590848538) (lf 8523800631) (lf 8523800631))) (node (node (lf 83417800140907063963435012) (lf 8486457120597125791768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 954875276826345524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393756520526) (lf 9371954913417183887446) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178773) (lf 891813892429758502) (lf 3178773) (lf 3178773))) (node (node (lf 10537361555) (lf 136349911810076) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848774) (lf 9150539923744552026166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 6494001586253917896712) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 8781695118660283990078) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 1026930672914726952) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 117661971955796) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207851638955) (lf 936825693676273676) (lf 129207851638955) (lf 129207851638955)) (lf 3359091))) (node (node (node (lf 42334217805837) (lf 7822194189957278826520) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 8412679162496524402732) (lf 7449468971) (lf 7449468971)) (node (lf 6510272597) (lf 9372062992111659581512) (lf 6510272597) (lf 6510272597)) (node (lf 16712130793) (lf 828759099197227040) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 8855446045267516456984) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 1008923970718318644) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321425) (lf 9372026973210245202010) (lf 15101321425) (lf 15101321425)) (node (lf 3211553) (lf 101166478819370) (lf 3211553) (lf 3211553))) (node (node (lf 2214830093) (lf 8855464061865049227292) (lf 2214830093) (lf 2214830093)) (node (lf 5436416071) (lf 9372026953419035902006) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 1071957875511640072) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 8560289163674697580624) (lf 3391829) (lf 3391829))) (node (node (lf 1368103) (lf 1117009263874179112) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 139652339056726) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 828753600833699860) (lf 140203907735783) (lf 140203907735783)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 14362001419) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 1080992560946429992) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429430984) (lf 131956831289446) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194321) (lf 8781695095570539806740) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214731785) (lf 8264979098121896673304) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 1144014369366392884) (lf 12550856883) (lf 12550856883)) (node (lf 12691792315561036808216) (lf 8855401042256591503444) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195139) (lf 6494001601647080685604) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 8412490002516081475612) (lf 1677910037) (lf 1677910037)) (node (lf 1597507) (lf 1080989262411497524) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 9150639029324633423974) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 1071961177267748926) (lf 3309867) (lf 3309867))) (node (node (lf 1827007) (lf 131948911951912) (lf 1827007) (lf 1827007)) (node (lf 114362699792520) (lf 8634040099078023069754) (lf 114362699792520) (lf 114362699792520)) (node (lf 108807456308923179341512744) (lf 6051198665889813790732) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 1144030862041055243) (lf 10000343173) (lf 10000343173)) (node (lf 102266125508770) (lf 8412553061706957799468) (lf 102266125508770) (lf 102266125508770)) (node (lf 5704933445) (lf 8486457146985404858440) (lf 5704933445) (lf 5704933445)) (node (lf 2023635) (lf 1071957876451164182) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 8265042148516679974936) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 16107044916) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244874) (lf 9371999948313946046548) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178765) (lf 936838887815807012) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 7896044218846057807900) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042086981) (lf 117659958689846) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 7674521149379438624776) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 1044949475108126800) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 14227767336) (lf 2886000675) (lf 2886000675)) (node (lf 128657491853515) (lf 136352864600136) (lf 128657491853515) (lf 128657491853515)) (node (lf 1117020816129425608) (lf 7453178237092054122508) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506539))) (node (node (node (lf 79791760605869320014209030) (lf 774702701744554008) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 8486529204579442917448) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114800375) (lf 936849887898239002) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235091) (lf 8043744270026546003992) (lf 117108257235091) (lf 117108257235091)) (node (lf 16644513974) (lf 1080976068271767604) (lf 16644513974) (lf 16644513974)) (node (lf 15101321435) (lf 9371972927815693402198) (lf 15101321435) (lf 15101321435)) (node (lf 3293461) (lf 1044936279760633894) (lf 3293461) (lf 3293461))) (node (node (lf 120407060603027) (lf 7896161312436369653788) (lf 120407060603027) (lf 120407060603027)) (node (lf 127008023060679) (lf 8634040096878999814198) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 8560036922513145774088) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 1044946171204288580) (lf 3162443) (lf 3162443))) (node (node (lf 29140078370853) (lf 954875276826345512) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758972044) (lf 126458065109076) (lf 13758972044) (lf 13758972044)) (node (lf 129207784521898) (lf 5903633724897170210836) (lf 129207784521898) (lf 129207784521898)) (lf 3539315))) (node (node (node (lf 95118293049477) (lf 8412490000317058220056) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8634058105779951190060) (lf 1450033) (lf 1450033)) (node (lf 6510272585) (lf 8412679180088710447180) (lf 6510272585) (lf 6510272585)) (node (lf 69826438225983) (lf 891813892027105312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546404981246148614) (lf 8855464059666025971736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 483381) (lf 1080981565829988404) (lf 483381) (lf 483381)) (node (lf 123709957996704) (lf 8855473106447699329120) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178789) (lf 855785096081817648) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 11543085096) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 116560715481146) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 909801896486141960) (lf 62129454243913) (lf 62129454243913)) (lf 3211609)) (node (node (lf 88858040197222780681601030) (lf 1035945568885194792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843418129) (lf 128657491050586) (lf 62127843418129) (lf 62127843418129)) (node (lf 139654084813034) (lf 891813891221798932) (lf 139654084813034) (lf 139654084813034)) (lf 10200743947))))))
set_option maxRecDepth 524288 in
private def p36180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c1014103809a040a07ec04d01f903fe02680fe8203013408043af80e60eba03dc06d00f51f161fe83ce846b01c411a47c18fd21f6a3d6c7e90f591cee3f4873a8f431fa43d047678fe21d9a350c7e10d411ec63f087b08f031f843c046db8fc21b6a3cdc7ed20b91a6e3f6869a8ebf1fb43e047458fda1d7a059c74501651cd63a287348e471d1439147158e8a1c523c8c79b0f211dee3cd877a8ed71e6c3b547bd8fa61ef23d7c7d30f5d1da63e987688f471f4c3d146ab8fea1aaa3dbc7f50f6d1ea63fa87a88e871d0c3e447b58e861ed23ccc7430f311e1e3a187868eeb1d0c3ba47518e861d423cbc7970f8d1ece3cb87b28f2b1f143ca47838f8a1e0a37dc7c50df51a7e3f7869e8e931fbc3a447018fde1c0231dc7df0c751b563ee863a8d571f5c31d40b38daa02ca00cc6ab00311a9e35380188d4b1a9400c46a18d42006234fc69f00311a6e34d8018a1430bb413a83109fcf013c7f3509f816203ee02680faa13b00f4031509b864e0d8a813c03d204d426609681aaa12f1464013509589e206b2849c429088d0a2613780a50511410602782b52081424637a81aca11f010c075508d88621312845d0130e831e5c3a050898082018a373c03f0dcd421e20883d88ddf1fb43775085815a046c07d508383c63e3a840c10d08e141fe1af8470a0fb0104033507b860224ea367c57f1f8502563678094a0f301047d050778732019a373c13100c51b763e286dc8d9b012c04a804b0d9a1f84373906101f541d63a986b2a0e740dc0d64fe784e63f9a3b0c7ef0ec11b2602580950d921fb4359805b000e07d2804c095201203f23abc0950d921b343f687e10d661d5c02c800906a1287e50c8a1f0bda2892838c385080941be81281aca0db01bc836470d856a1c32836c0b1056a408a835c02b00f9419e8338094a0d31db420350678d9a1adc02d46d38da60252832c04b024203f2831c0b501e54186159820888e713cc239505f8d6e1dc234ec04b0d394176364809483eb07d410047d98fe21f6431d505b8c520a5282cc04b042a00bc02b50578d6e1ca282ac04b00620e2c02c4ff78cfe17c430282948e1b012c80987970e1a07fc00980071fed404e02586bb0dd6404a39fc7c50e7d414e3148290a0a3402c3794ffb803202547fd869e8e3f1e5c38f474b8fc21d2a827c1f3209b0714132504b8c3a0a523aec7430eb94126022825d208f07140f746cb8d9602527fec2ed012a3ff40a74473812a102c23986c8a08b012c04b807900b2410e35b86c2a08302c407d423185da08c281fc427099612ba81ec4cb19f940ee0388230a0730bfc5c55037a0161be281ac7750e861b1a819c25f051d250617f8940a03b097c80e47138fa61c4a818c5e10ae140be3258674a05b1fdc3c5c7f10f151f9e3f487e68da31b4404a47778fe21dda815c655099e1a12814c5771f1d1fce3fa87f31fad1b6636c87ef0d69409e09a80628e2f1fb438b47098fc21c22812c6f90d6f1f8435b5023809a025480481029f5f00fc7d746c18fde1b02810cf870f39407e2938fed8c763fb43ce501d808a021a38cc7ef0e3140560279014a037026c12a828aa00f00f404346ad8eba025435686d28d471b3404a469d812a1b24366869d0d461acc3ab900700b540663f08756a02f1c343cb875aa02b06fc100501380ae001407d501180823e72393c6c10fde1c9a807c03f00c5403680480948e571cac04a500b8fc21b9a804c6e70fc21b32395c6cf1f5603ea354c6a90e55401e00483528dc71fb43715005809a00bc04f81212007015c7f1c0951fc61aca7f9c2c104113ece7d982888e0b3fcc38250018b5207ca7ffc7ed0e091bc63f786f08ea71fb43a94ffd8de23fee3f786ca9ff31bd40d546e98dd21f143854ff781f6015c7fac6e31fe71fb43594ff18dee3fbe3f786d89fdb1fd43eb4feb8d521c327f4c7f70f731fc43dc41f58e1a025435486d083e307c400e81f49fcf06fc0ff4fe5851202543928fe38fda1b227f0c1c304113f7e0e1820a8fa31fec30886b18d621f427eec01f004a07ba7c4c64b1f113f6e0e681cf0c913f6608782d49faf192c3424fd58fca1cb63f8872c9fa73ea40134fd18cae1a1239bc7f50e6d3f3e21384ae9f9b10a47e5c0e508913f2614d81fb056d1f6e3ed863a8ef31fa43bc47898fea1e22357c7890fea1f8a15cc6af0e760ae27e3c2f705f20a94120472f8fd21cba7e2c34300321d1c3f6869a9f871a0430787f30fea1f2a7e0c1c7038a0bea7dfc2fb038a09027dec32707753eee19383c29f7302d40754fb793be31ec2c88c788003001c000826d04023ed61458fb38e0a1fb43924fa79f4e19ea39ec7ed0e793ec61b2866d06c53ebe09d80649f5b1d647d5c7c50dd115561b2854b0aaa19227d4c1c7039219227d3c65f0cc613aa7d2c63d0c8611ba7d1c6610cf53e860a080629f3f04bc05a80ec9f3b0e6c0334f9b89f2107a239c7ed0ed911b6239863f08d93e661cb83649f2f0e5c1b14f95872e107a230c46102893e4e0e5823e9f230eb42e64f8f8cea149c7c6c7e50f3f1fc43cf4f8b875a12ca062c0bb018a06127c4c6750d061f8c7c3c7f50fe5329e321863f041215b264fcc9f194e11ec6694c9f8902123464f4f85885a10bc0134f839f0612042428bb49f072ec424b8bea9f032fd4607847f177d3dfe1fd84011915) (ReplayFast.packedGroup 6 0x2e40c2520b848a482614f82f6a40f0c841b88350a40b06ec901c27b0401480622380f0a3ff00f403251fd803e00948fdcf85089547e62ab8fdea3ef3f6c10451f5895605528f9c32f0c9147c625d8fbca3df011c29a51ed8ba647ae19783bc90af1ef43c740cda3d6033442b80d112c5033606680d511a947ae447892b019e2baa8f4c7e50f3e14928f3c42923cb19c432451e386d60e8a8f0c03f00d1477e31b82b0a3bb0cf48edc5050a49475e338846e9fab0cec2c785248c67162431987a30a4e18bc31b86751faa0ac2319c7310fd60ac431986748c6313348eb86350c6247662e48fe90d01475e266915323a1110631a84410a51470628591c0a3ab1dac3d251d38ce211aa8a0c505228217228e8c4cd0959473e2f185090b9147360428264a39709fc30843759e5635dc1ba8f32a393075c29351c78f421f3a8e2c1fb1dbd470e06482b08e0b1c1402d51bd899646f28e0c5a90a5d46fe1fd860ea37b03e471d51bb9f0e1a0a8dcc5e10d0537966f48de502de369a8dbc5911f1d46d63d18730a0ff19b483f51b3861a3e228d8c5050a4d46be1d685c8a35b163429351ab875a12b28d4c3ad0b9d469e21584c4a34b00ac02b50f587d643d215cc2b90ff1468e26684ae8f9300ac02c90430f9137060ba816d1b8146863e087f8a33f072c10549dfa0aa3fd407d49d593de277c19d89d483a307440e98648a33b19240e982faa33701c413586d0a333013c0dd869aa32f15041ab5195816240228c9c0f50785464613c86a2a31f118c194836aa31b0494080518b89de136a8c4c4ef09ea3a428c3c25b011546163298682a30709640e2823ea303163c2c48c66a2ff15f42c1857718c11fce3f987e2a2fb16242958f8d9f1a19d28bdc35b004d45e62189120a2ef1414294517587920f1c6d5510ba216172a8b9c61122e31ac43f550e7a1ce0d428b7c1251b3145b6251916b8f0e1af23a1c4ab075d1c863a18720a2d3011c07851678ac608428b2c5c70761053e058814ea02f00e480b51638886127a36cc38908861b6402c5161815a02c46cd46d98db20362804c04d2011457e0a7905101f9457628a915b8cde19228acc3f30a760d4a393c727051540368068100a2af172c8aac30b045a0bd28a9c7910ffa1e3c3de85e50b9218bc3404b31810a062a4cdcb31133626842c68b209337165c2c4899a96632cc44cf8591163d45468aa915305fe45428a9d15322aa0bfc3318ab30c7e112423b8ab0a2ab454c8ab8663170218fc224847716fd454e331915322aa0c1c49d8b8101ca2dfc23b91578d2a2e128aacaa122a70bfc1818663124a2acc0728ab108ee454634a8ab6a29f140c293514d8a8a1ea43ce514b8f3e149a80fc503203d03d621884c081df03d400d80eea29317943415147a262111a8a2c42b088d450e1938364a283149489fc7a10f7512d626984b4a27b10ac226513b8b6614ba89cc161031144de2f08680a26b19c41695125a24a1732899c7bd0b9d44c6321852ea25f10a4224512d89923f5a895c23b05f517362f285cca25314342ec5127876e12fa892c7b70ec9448e338810f08dd44860b084c0a23f1334258511d81d2113288dc5110a1e009a88cc42b097d445e11d85daa22b1434298511384760bd2888c7690f1d443e039806d221144360398071220d442e3f387baa2130ff41e851078a0a173a882c4250965440e334868aa203013c3ad90191fd61a8c0078200a1ff01cc1f7879aa1fb006c0f750b1835242c403c50fb87c20efa87cc04703e543de3608754a1eb0c941bf835320ea016a879c033009a0264877908521e31b8c35f50ef82ea01e2876c031014208941c5805aa1d7144c2ec50e980620dd41a990e7a0ea0162872c03d0111438e31185fca1c310c425f50df80f242c40d550dd8862137425f50db813a00dc1e6807ca12f115c081455f8a36425a2acc023017202ec1b585590abe192286cc6230529435e19583290c913ff603882751ff91c163828200a1ab0ad482086e903fd434e3158294a1a31f043c684aca19f061480e50cd884a12b2865c02b070a0f34864c059218f410c03d50c58eea102a861c50d0a5d3e0e01f8f82a18304e484450bf8c3a0a4285ec71b2016410285dc4a702a942e617682750dde1c5c85c8013046942e6176814ea16f13d420250b586420d42859c1ab00f642c636086f6a15f14342ef50ad80f2035c855c6db0d8542a6289856ca14f0f3403d50a5827e0b72851c4f5035541c62a8836aa0db3ea40f9506b81fa3eac352503789e2115c0d5903701f93ed67da8200a0d31b8c36b505d88ba040a7fcc79b1ff141163cd9068a02f110c06c4ff79f8207ba7c1c13f00c53e0607e905102a11fd619083528fe3115c07e47ef8f1212b23f6c0571fea427a3f4c13b201d0b5e090909e859f0b3c32082d68e7f405c1a9471d8e3a1cfc18847e187ea3fda0fac04f03e908c603882308fbf028c83847dd84de0a323edc27920d91f5e03690448fa73e0c7c047c980da41aa3e3c04703dd016e025805a80af012c02b405d8096017202cc04b00b1017e025805e829f01bc0a741ff809e07fa03ec06d00f908ce038823282a301bc0a8415580de05521aac05106a90d4e028835280f301b403c43b180e60ec21a8c05106a10d66028835886af01441ab415380de054a102c04f0409080602782008407)) (q (ReplayFast.packedGroup 6 0xc1c4a5895712b2250c4a784cd0b1e0cf47b35337a6660f0a99ac48115c94cce00f81f2a65f4c8c55850fb882643ea899c94107860534197822d0752097429a932f0d1e1a5c7478307260a252c4ac894f2266447a357c6af0ce94cc63c49104a65f08b455e92f726472ad455c910522671414899878e92834c8c4a0532d89fa48ba995c04704d14c8e0ad9322a6532ac4993c2ff16fd4c8e99180850312061c26080bb264a00741225325835e03c2991c085262b05840c384c10c8e4c0e0c882f6a5d7178c65d4941a60625022e8c5090bda17424a0d31512764c54975492f928224ba636c5710ad216bc1b14c6598ca31b2990c5af0ad14c56260864701ea0bdc98a93210d2a4bdc183895708f62522990c22d26424c8c183895307522534185895912aa25248158fe90b994c8e346931ea6431a4c98fd2f7262f0c1c4ab848d12994c56260864705ee0c2c07a822d07524c5498b93130d2a2af45618abf0b9a17943de87fb0d06192c32a8b00a63b1fec815531b8f7a4c663fd8682a62f1a44989531581ea1a5c989d2f7156e4c4623b8ab2a61f07b429a530d9bfa381c33f8e02a6171f9c81753098bce4612983cab7260b0c1c4a6500d809a4032981c16525f54c0689f8526a5ff192c8be52fd8c963e3a97dc93b25d54be67008de909e6380a97bcab1128f0c1c4a352f5891611dc56452f3816e03ca625c48b091a11dc62552f1891611dc45e52d58902233a8c4c2ff060e24f24a0c307128124ee18382ff12753a3e18389529bdb3a3c27784f52312110c6f64e8fa5aa3d842788e8e953f192c3288a9ea5df123423b8b00a5db16444c84aab89161234569492f95560c0c49752eb924a0c0c55052d5888638642788deaa1bf026486f527f80724b528a6c575229949961f8927ea3d315dc8f452638132498a92bc65324ad00260518008a38b16148e25191809e464284cc09f2131462e1f3918aa1ab09e486a525d815e499201ac03524b949ae027926aa49b0df492646318bca18c28cbc3f3232d46062bb9180a14f0274853515f8162457a877c03321dd12d621384b4a1970274865423184ea08c23eec0a50fb91f5e01587d69f4f1a547d352d1839a4b4294bc3e3252d49a60199268a50b15d48a75085809a42122a6c54d25094ba601e8066a5cf0efc1de8025065a448412152e582c24b8e260864705f54b8617f8812a5bf0c1440452dd8fce19d296dc16125354b6614f82d0a35b078c8d647d58ed61f5296bc57b03c2453a96ac44301b54b4e010801b03e51d5e3ab80030022439a968c2bd04194b3e0e1820ca59b435c1b252cb8cde0b54964c6450ad94b1e090856ea58b191c16a52c39fea0162960c32106a90a2612482888bfb17542fe52bf8cd210c4271846aa57b138c07a52bb85fe221295cc04701e54ade5bf8303128d4ad619f9176a567196432786551a4d37866f08d3d1bc2048c6a452a98b164aa2958c58b0afe16546884c6b98ca31ac2f18c7098cb179c2f28c64a55f19bc2858566a55b0bec12c8fbea5574aa4631859713ad4aa62cc85951425274e19f833d13a54a9e2ba858b0b1231a28bfcc6322fe317a952c52b2547471c30852a1807a3e7294fc1bb04f207fa94ec03f016a04c4076529b8856130294cc517004d4a5e19183c7075d4a562a88364a52717548c9529183960902947c03b0706148c1a2528d8a320ed42ec528b97b611ec60752898476098a943c5e70d061fe439d87ad056e18dc2a2514d8a06453c2f3914ca50b18f432192839fb6082a828d05102a93fee03780b11ff54a0623e8483091232a293fc06f00a211543569206a3d3193428191e90ce949069208674a4071504901527d82fa0222931c03324c51c1e3838200a4f717cc2b5527983de14d28cdd03b0e3e466a858c03302ea026485852779f5a0d6293ac63f0c8e0b62939d26d083149c67a28f370b8e3bea937c45d01f949b634b841aa4d305d4934526b80e206fc34f5269813201ea933c67105b14996019817301b11bce36d86f2a4c705d48595261879601ea855c033013242aa92fc6430899497612a807ca4b7142c2975259837607fa92bc5e70a85495692a8d6f07123c8292ac37d06e235b2929c0a1043209b43cd90090d66001402b525186f60e1c6be524f86fa0e3c796524d87120e4c7ad501584e64052925c37706e236023f9c7f3205d49266b783771ae136266c483711b09491e09181aca48b05849045243842a3ad2920c6ab0fc548fe3ac90191f561a8c00680fca47b142c29852218c8618f42384d5fa442357a91dc6190c0148e62e185c1246f142c29a456f84f21c322b5c56f0c7a15aa855c175215548d63258680a4670edc2ec5231856a09e4806522f810a0f82855c07b21560362916c03100b248ae1a292298e921ad2913c5030a4943a614d9226a0af0c84874428ba0ae0a2a913c503229e196c7f652258e920d0a7b5c1231a7937867b58121024e37827b5cde9023a3892081c2050dd2040a777cd3f023634da776c693083d3ba67b58eed1dd214ec7774f6ba44a3dac29e8f6ca44b14fc2a08f7ca4473cbc2a08f44a443084c6b4521f82c2061290ec121024e378a90dc21d1d2d486610c82151d49485e285856ca42b0864781521380c6484600e820880131ae43ac837906a2002402c520f8baa175c2b3520d8c86191c0ea40c38186) (q (ReplayFast.packedGroup 6 0x174653f830516110cbe1978c0b091a309a197c6930d2e249c2e886af065e0f0a87dc5ed0ca61a02357c5d1124e0efc899892721f517462e889270d5d4f861828a568d5f0ea4357830527bf29342468a56a7bb0c1452546af95721abc9768ac0a6fb2b0c8dbc30514b1174649393dd077e46dc6078927075244cc2e8808504ce075c60c8c03268a1e343d09177067a48bc2088bbea36f123432589271f7644cc2e8808504ce075c9be8505236e27129eecc2f091a3042067c0cf11294f3e14c82faa77b077c4f753b9845a441a4c7c1e3131d4c76267868092570c2449549278d1e249a814c7a90fc52ca6281864d205125b614d865b0d55249e59493cf124e4f6c97b49278d2e1a4c1d493cf277a249c5948be112da45e45ed8be509022f5a4b6c96d123a258c4b581e50a0a192c9dc492795de249c5798aeb15d205848bc92e509822b941168647220e0bdc3de830b2639260e0f18982a7b7058426093d98c86191c7df8534a7af19147df53d58862474a9e9c4bd0c914f3e9e78b290d264f4652b830515814f3e9e593bd16524f1c8bc830508f629229e6c305149d4f2e34b9322a79319b41af846aa3bb163c8ee53c7860a246a9d7c64d275d4ee69dc8f8e92470c1449151f3865a47ca9e2c47b091a3332197c025003e0cba9e1c5090bda17229e0c305148d247e182891ea77f0c1452953bd96524eee18392798612289a197c32f24f14ee62c8890ea747011404453658c9e2fda98bc32f0a392ca65948693262e4e8c97b531796524d9434b93a3262d4ede28585a50a5d4ed628585a50a614d9634b9364a767078c8a753b180ea09a29d7c5770ce94eb60f1890ca75719b42b353a98b2224229d3c32707794e9632382f6a7470584260832d07792ca62e892e522650dd659a8b2906ea2b4a899c69725ee1a4c98b9132a74306340c882f8a73711ec4b752e3853e0c5417a5133a5c60f0c011801f01e617449cd819122654e6e17c818d22674e6c899539f85f64e760cb82f4a5c717440b292e2a7370f5c3158264a6cb4d9455b539981060992406d38710194e5e223842d08560f0a9cac18f08d93db62cd8583141d3416070802699cb17b47b64cd189a612b2637cf85088d31660f189ba918731bc6688c590936230a637cc6f1a0a11fc6724cc7899e331a91cd23915594e4e3dd87a123b548e617f8b7a99a3125c2428cd0928348e429b45d1928217444a553918ce61a629c7c2ff17194e36011801f01e14e2e17f8b84a7130bfc5c7538785fe2e429c2c2ff17054e0e2468c0aa7030a6c158537f8866009a9bec4950d2e23cc23d8ccd021a11b2992c48d17f117464a093250ba14dee0a69104a67710449175325810a0f0c011801f02b206249928186a1f7021499d90faa6e30c5c9b85379a68a13349bbc7910ffa1a022e8c5d125f54dd61fb860ea6e719b423552418a12193492053718cd61a2a3d2c77b0f494dbe3338570a63f2b3c12250fb87863a3e197852e959f074c0e285309297091401283c28ba3250411683a9159e43ec98f92f726ce4dbc1838e8f1ef2252c2e88951092247044a1536fa6ce2af45618ab50ba22aec8e0849115594d9e9b38ac0a6db15f49a9930ba6161fe29b5c435004d4d7e087846ca633190c31e846a8ba3194c2f685d126be1ef41859318a6bf109428486530ba21eec3df87c10f220a649af9104a6d306541695323891a2ada96ec0f708d943ee56790fb128208b41d4931f269a4bc49919367060e3de496e894ea6cf0c1c4ab5323a5ee2b0c2e685e50f761ef43fd8ac10c961a0c1859322a6b31624308532395722ad49918505084a05349ac52f1a5e22afa96ec5890b9a192c96e87baa63f1a4498f8ab725ee4d962468ac0a6c73de4561536186164d7e0a682f6a6bb169c92d535b829a0c2c9acc7c105320bda9abc7b926ab1f343074f6d89a63db29a9c6530bce1a029a5c505235932f694286110426151265accb519792b3e4a090fb159e0f5c34a83c3065e4d2c29785b5083d4d2e1e1801f046e4d2a9a8c66308d54d2e0f98afd852a09a2567c6950d1a0ea49a58fbb0d1a0f0c19783a9065a2bf42ff93510d2a0e745674afd8d2a19dc2358afd26974d2c55b8ac3157e18c455a4afd9d1e2adc97b847715f94d463308566a69f30942f38c1ca69b3a3c55e534ba60a3de4978863126930c1c4a552f1860e25527b6c34f1ed932d62f38cb486eb17b41ba4f79860e2562567ce8f159d319e7828e7709e63c1a597c5e50bda319a596c5e50bda32da42ec0d501a22172593c48f25e12c962f285ed164d2b3e5968b2f164a2c2458a8acf0bce13342008f78a68f120424b8c38a68b10948e846af956a2ac455b8ac1158610948e8864b0d5d4d0e01382a7268310d4324533f88f62bda99ec497158d4ce606a80d110954c4e26687f2a1f743ec12d862b07c143ee4a083c3065e43ec297853504ba4cea87dc23712820f0c00f81f312823eec1e1832d0046007c07990fb0d2609a41eb869726254cbe1838932a6274cbc0c8818f05ee190423a9313260a0c1c4ab848112914cbe99792f71bda4c12997d2f7226737b455b50fb92820f0c197822d029a44cc12d825921f614d4349932f07c21044314868f260a4ce497b53378a0a420e2c89082a65f0ea49978abca26725041e1832f046e44cc13493370a5e4cee31283e0a673) (ReplayFast.packedGroup 6 0x4efc55e53dba8120bec01093daa9031e243ce544da1ae0daa9edc025087607429ebc3fb079d2c0e0c28187008603c244acb03090622521b3c367289930e6a428c39090622ea1b3d3db06ce2ada99ed487189211f445f436786ce05849ed933d27ae16d4a40547f8752473a1b3d47f06cd03060608116a9330a0c4df549788660d6c198436786ce4f6c55e436786ce4f6c55a54958506270aa2ac6110f9a520c3e5436786ce4f6c55b436786ce5254655933d0b6a5152a4ad33d27b65194a49c693157d52461418610a91f10cc324548d8bca50d29bdc3a926f5522e1d483d8a9133fbc3aa54838f723e1c5314367a7b60d9ca41548788f2124c470548588fe12644675483956e2ac4a40c48b155951ce0b09472a8ff1a3499e547b87fa0fe462053dba67a1a349ed947b02c24f5aa3dd3db284e4cf418291b7277e292ca3d8a45075a18c4a3ec69314a951ee6559455a8aa14ba309c3fd0c2551e616d867aa8ef0b0417a53dba84e4cf42b985b10b6a169c18291b7277e29545218a510bca10043298fc3099213349ed8a4aa8eb0eb48e74ad3803a008456954738c8e10e4a04801d15a551c631f84c4a8df1ea43e5546d838615b28abc7cd0f961ee47c386810d0e18bc8ab54698bca195c340533da67a51a4560546b8a165182a34d33d06ce2adca33c48d156151965618a81155d5176336945ca8c70d7c1d2546186be4eaa9e7c22d279d517e0bd8148a8bb0d7c2b653e1829a060a99ed33d27c1516e0879266a8b310947c5545787fa514e2f2860ea2b7142c8ad533da67a514a8d1c42523455156288850f2851514e1b393c0a8a3138c8bc544f9fee14d2885d10b0ce951361b39449a7822ac25aac6510c9a2d52655c01f01023142622ccab092e31129f5c28328694d1e15282f4a50f195c943533d891a509a654d3eb17b52b4e078944295572aac5698b1909162bc2555cca915564cf2654cacb09222ba2625cca918964d1ca24544ba8160bd2654cca9289a512a654cc991952121461d544d88f61244624544b98b611e466a5449994211fc62154478c9619443268b6ea37b12145654fbf892e221a58ac3fd08022b1256ec49d159529862408ac886cf0d9c346909314c2113c072944516322c042418892953714242f185ca91232bfc5858891237a2a6a1b3d14506ce2c5477d90930d26298456e84470c862c5c2da852e962f2c5c443848315912c5e24c847f111529fe1d68a7e961f2c5c58784cb16052c5e26784cd15e92c562278fbf088d0d9e849836695bb2c1457b8add162a2c6c58b9153875a454aa22d445111a122457b502b95fe40ac599544589361204445544385ee50fe0c8818486cf0d9c34c4fbf8c86191c21685351f7e05fc628436786ce33962d98b138a5e230e32185110a1e11341bac0e101d2009a1b3d3b714c23bec223844f0c8610b429783670c322c4c8f082e5118650c41ba4b1389d62c1457b8b13162a2c6c6728acaa873502c17b4a7b9102120c53d54318936120424b88bca853502c013815d28113d467a88489093a31227a8c8bf090a2382745d4291ea213d4745542989e213bc744540b854a0a9c01353d98a2207527b7cb4b1692473c5a34a61888e298434693e11df610a4a1384810936229a628c3c307bd29868a28a609523179491a4a81875a18c2530ca61236d29ce1fe83f918a1298e28485ed22ae4612530d3dd14c2509c9cb8a73060a4efc5408a62951f169c33d4a8187be111c9ec844e94e71a4c9f04a61a72e509ca058a6115020c14240909314e52a061828a63277d29fe1fc8f6e94c729141d6942894c34e5ca13940b07b20f7c1fb808114c229fc53183051501298e32585e52872183c2b9943d0a5d298632584cd14c20c14a1887e31f0e43ec91a85e5092e2a448e08a6294c31334040864b060a2a4c530943d238214bc54785730bce3f0aa05d40b276e4efca1f93dca883133c5f4543f899a0c145228a51075a4f1aa05c3d907be189429785370c861914a058fbea87b190c288850f1a0b341422653d78a5e4f5c29b543b8842111aa1cc7cf0fce50c2a1bc57324b550d68b9902ea867179c2be860ea86319d42b99146a85f0d8c2b6542d833e3f1aa15c025003e31baa14c63114a94f660bf93d8a2a7109c26991530959509e1828a4c99a3109c668542582b20bdaa11c29f062e0bdaa10c22d283f0a7c18b82f4a83b0d3c92b4a7f860a29fa530c49714c1506e0648632a833010c0434efb81ca113a73acef91cea13cc77d4cc7899a331aa0bc1e503c6261aa0ac66f0a2e1922a09c4d3099a3352a08c32d088d4fee321863f27f5503e0bf844e865f4e5c197540d81020f82a05c17f0899502612082faa80f078c4c554059db608646b854038b1e26eaa00c30514854ffe1828a50a7fb0a7c8f353fb840e15c29fcc38d070e0dec7ac53f789a633329fac64505e9248e1838922a7e707844d153f18cda19229f7c1df140d4fb60f08998a7d310ac9f1c04708994d86266878d0ff2447c7f4d3611fad249e2f693c31fd24612197c6930d2e0cbc9f18927077e2f945ed93e908224fae24b8baea7d30cbc97b8305245e291a9f3c29f05f94f967c691daa7c70cbc55853c7a7863fa487d432f8d1e0cba899cb09226549e60f281e312fd44ce93c892496130c1c9e3491f860e247a357c2090ae10cbe3498697065d)))) (q (q (ReplayFast.packedGroup 6 0x53d61dc815b09be009ca79c439098153be1dd832d29de53c6270811508e953be561930b19c72ad42698ab29757300c2698fc2974719346714ba185fe2e8c5d094ef17554dd60da937509fd53be269930aa9db0a548e654eb852a098a061cadf0a1a177c0f581ed018614baa74c2ff1751539e17f89b0a9c7086c1128d5885532a541868aa08187538c1dc80c30872009a061c50d29ce153c32482a90362030aa73c6970c01538e34b850d0776008c19682a90c92153c30054df833e0be256fc50d0476176c29786190476537ca714ad195be0fe456854e5880229cc61954e3a9c6143411d85db0d324d7430048d19bc223b46f688d0a9c75394286823b0bb6538c29754e58a1a08ec2ed91cd0c420a52985d30b2469538e34b869129ba067c30081b109fe16a420d54e184764b8aa6fc31929bb056417c54d9a9b22f92a6dd4db08f6536c24a88a6a9af17947e1549d83a61a5ca4e54bb89a64c6aa59d4bb22915276a4294b329ae52742828a59144e192c841897ea9b72f5c24488a4a9b32fd423e88b4a9af52749be824b060a2afaa6ac889093a2b1a52dc591131921d652d8491092a21d252dca5b093a21da52ed4d514ba127443c54d5890a122443a54d3860a222a534ca69092211ec52e4a6994d2121452d54d1975e12145eb54c9a28a5322a67c66d0ad15336238819d08d53f562828fd4a997192c3278ce8a993103c223842d07860f62a62c22d2989531e0b084c4a5cf18fc2234f8ba5ce3e2aa62c3a90b9d530e17282cea98314142e454bf8af2348a4edc58f0b2216244ed54bd8d2e074aa5dd155112952e63378568a96f16444e654a9867e52a24c1c1e5130552d626e9178a6ab1e7c9aa54b3a95a4f42a58c6550cae2d82a57c7610edd52b634a81d2a9570c64a1254a9867a30daa53c425084e3282a4ec69103a523ce47984891999524e240849b11c5326e2408c9aa8fb191c22354738bca10042c58fc2a8cb19b432492998a2a4a62a21c49510d551062698fe8a813122447d41d383a62bb298dc58926162a420e9c1d30902502498d830521262922a16c30512fd092e2f2824aa85310947f4c7e50fc61e2c7c38fe9095d50260e9849b2812509c7e68884a84f12045595409a8ce074a9f9c481091a29a29f6c3ad26c14f6e14d86570f814f3e1af839ca77f10cc28a93f0a2bb10cc8ae502d899a468c8168fd0849f40d4202424b8b12092c3e6879f0f7246c41278894a7274f04514519ba7262252135c26b233528262bb859114114c6e5769449091a074e0e993d0a603125423d88e0a5cf52048bb448791a632642438c3a8fdf1fbc3ce51bb95060c1458847cba3761f2a8abc0950f2a135a7e3c1e527d92c5e040818a95db509c55b41d383a6509c0e98ab695a70a6c32e87c0946f17942c68681131f40848d8436786ce0c149f94367931e28da0e9c1d329260c14a3e41d383a61a34576937d27ba0d9c815830528c90d9e5228a8114a5074e1b393cd0d26074c8ce4a33a77e28ca0e9cb1706ce1a4c0e986630d1a2bb45698fcd27ba3f1c5298a27294e291c2f2842522ae4b9c33d85af03e249e42fd8ebaa5cf141416d9279147246c432b829b1fd9455e2c6897e9f8f40ac26685e5060a3f1c12587cb22ae3e1c14f946915293f1e2c6899095a7074c56988732126123c5234ad3a0562bb40e98b171f8e133412985050bca2b4c1828a95053e455c125858d060a2642569c425087a133432b94690fee1e2c3ec91a305320534569502b860a2af2129d0932891092e28286110496094c980889483a7074c0a6869315da2c5c815919da9522afa815caef233a2924525902b14a546765778fc7060a2acc55e902b8caa40fc2f293769f8f0c1455a4cc9899a133c66441d3a93a074c576902b0d1a2bb40e98b171f8e1a4c973830b05ee0a6457783051472292452a8a4b14a6195c8ce52e78d1a2bb40e98b171f8e1a4ca5493bf15de14142f286870fee1fe43dc8895045a0bec14c8305147229245258657084e1f027e3cfc720570a7c3328efb27b53f1e815830b1f8d46762829469084e4682815cb0f0d262af42828ab5152a2afc55986571fa2179421387f70f721f649e7889491bf133426788de95df1334a2041d395da074c57782a70c8e111c65580f0962f1a349be4aef830a06447e341d3a812074c0109443003a4802448d31b1129074e0e98b17060a224244ac5050b952246524847f1485074ea218aed2812009431f869305ee0c2c17d81d3252208b434683670bfe0c540cd8c6d289a2bbc1fb93cd290a1a4c275850505ba19ec2b988950b9622448db85ed0bca307a448c891164a178c59548958f761e848d892790f721f343de87fb2056514c44a4aefa01e0e7a576caed02c252ac32382fb285a058497384c295db0584a398aef15da198c21884c50766502c8ce942895db51cc77d8aed060a4f0423b8a4895db2bb4988c4e522f12bbe071808103112bb634694730d263bec0b094ab0c7e190c323843705f60bdc948830b285a17fc2618c6d07524c445798aef124e2bb2a39d4ab085651caa55c161285a4482430c1e110c152a61828a54a94f291c2458a42a94b142432d85e3294707ec2a24ad395a65022a50d1f30785527e882885790ae1722a4ec3672799469e0b091a6a9370eb41e753cda79a2ae2a43d40115594f769ee8ab4a90b) (ReplayFast.packedGroup 6 0x576c508857d141d576e2bb8589143157662c285910b2e343aaebd5d71a32160468855d78af6163469155d58b263462ae2c02f2b89574e01780589ed704b47b54d3b825a048c69d55d1841e082c1628fdaab9f008407555cd816203f2ae5d4e301d557267d490f8ab8f02c40a85573824255caae2c21f00ad570e22c849eab8300ac02c48bd88b222f2383c2730e0d56fe83980fa8d8f1d4436355bd808214bc0f950a38d260a524b9c39b083d24d605390a2922324d448881fb12e556ee28585a70a6156e60e58208ab6f063c0c24fb9807e3ee2adac03f01e156ce67d8cad091a3442935c32706d544061cb80668b3f14f4902870f0f6a167a00bd10106a6004400b81f4a16f0ddc85b4707a4d61c1aad8c3b7098956be09995ad816a045aad5c10f029156a6050828b00b5569e331867aab4b14541b0856cab4719342f68680a3d7190c8f584c4a3434684342559f8c8e19042374877ab3e21f42468876ab4329c4543848f1101567e24d849514d51e4e26b81510de21e4aacec5e526aa46c28e3c60f238e1492acdc5e527ca53041e3860eab3319bcacbc5130ad140ee3d787faa0430ee425f471d861e3f92175d30920424a12135c5e50c9614248178f8926164fac3f287eb0f721ebc35885cb0a860144174826a83830bac0e0871d20753f9605483e71fc955a628287a30f7a55a42935357a6ae1722acac3d70839564e27190e0817b50e405e80269ee70fb41f383f51ee556462558e54ab1f150429e8f308ec71e7c3bb852b055e111215cc65705723f4238fc71f0ec5419e02590669ddb1a54776558d805a02bc0b6809f02a2554402c528f878e4a3a968d2d106d6513401282c50419562e22b9522ab130fc4903558787ca1164903432587d60c941a85585815e0542864c3890796432284cc4f121311b6601686d8ab070c841b890f188860d0a842d26921e24212ac0c5d50bfd55fe1eb8089003e0eeaabec50d0bb555ee33982e4aaf3144c88b53a582c24e92abbcf1f0a823c52abac3a90bb155ce04f81a9204a0162ab8c4cd285155be2c4935922e345c433a556d9ab215046b7556b853e444a8a7c79f0f72453cab4c89503ae08b41314cbd8a061fdc3fc87fb0f3e1eb43588cbca4bf497c29a5567a22e08ec9fa426b8bce19348e785090b9650cca1a83ed0a8a06fc13553eb8b2e4faa135c0a904d555963108268aac7158c105514d8ca64532004c3e50011558608d9522a47f02141ef4035813600d2877c09921dd1f8613e87e0a463013c918472b809a1caa901c04d247d1cfe2a0873f2405557e1c2803100b11c2e38586b900ae001c10050e7824200241bc8fab20ca005400290e6aabb01047e9555b8f3e14aaaacc4cd1fa1555e2ed8f930ae1555608982d4aa1b3b94a865553821e448c3239134aa8b502c01380dd02ba10d4aa255518de21ad2aa7c4250889504e337856c99e314440f585309997504c6658cf0aa9b06440c1554b8ce2043c2385549804e0574a1c554788660cc2aa2c109018d523e14f8fd8a56719c4a474ba3a5662e8aaa1c24504cd54fe34b953ea9a3534423d84911761550626e80f494f729ec543553fa67a111c21487d2aa7b039489e4b9585fe2e52a9dc5f30bb554e69cb83deaa6f19fc75753418cda4d02a9acf131e4e19fc79555338332067c17b553185fe2e02a97c50f0a5d533e2b594cf21350f7631583dca9e7057ca7951e588624792853c037214d090e0e28242aa5b191429750fd804243f2a95c789223d54a628785349d3313c433f84ef1d31549e07e9525801a1e6aa91c0ad01f954862e38232aa3f0cb41dd551d85aa066c168551b8c8614d2061c50d01853d4622780e51ea154661058fd8aa2f055c0c2818f018d465622e919490c70bb443155158872057c1de84c4aa271394a88c15b0981543e337950b9dca1922a18c02d00b13ff60578ffca433542c4d24f0f9e1e354490c8ea09ea350c47a8550d8ce24d02772c2a11dc954160ce8148a9f7041c0a14f0faa0a53ea061c0c30bb53b9615180269af73c3c6bd82191dc9542e18689b0a4a7013c9295509971e0c345a655079e3213d473d4ccb899e332aa82c21f04263562a81c15b035e0612a6cd4db29b1539e6ba8f0904323b7a97ac671086a0a8c3245267a5ea2b9423f8ac69a0b3e146824c77a9ce2642622c1af031530e663b8c39188933d60cf84eb033a499a343c687230a33d42668d00aa0306bc0d04fd98ce23f62a7fc64705a14cf66548bbf17ca122c6074ca9995212442468bb498ef31dc662848b1a1530e6248848d18b923b60da84fe890f4cf424348df91be23b426988e0964f2c9c61c48f191e253f626588eaa9f73b3490c8d608eaf01443ab5389a7122b02a7cc1b50d3153de5bf830d167953d60ce82cea9e3300c2668c0ea9df31d41fc8c94a70f4e1c56154e98e761fe2a71c0b901761922a58c64b296151e605d8188a477538c766821d1ac12eae332947881871434061852e9743160461140c3818648ec9ae93b70d310f4650581fb1a01030e286852f0a1a177c34b94eb15be53b406181ed03d617842b986012382154433786970d2a53bc1e894f50cde0eec19694f129d22fd45e98bbf185e0fec32a8baa87a353d4337869707520eec19694f1052a2e841328075270e40bc3f2876705fe2dec5be83fb07a153be34a8ac129de)) (q (ReplayFast.packedGroup 6 0x6346d482311b3537c66d88d9d014e13d40d64de58386072c00e8067073236d40e785332c4e36f61478d359b46367c6d28261049208844c4485ba40e36aa3adc85b1b4209b40288dab0642369c0a090791f4201ac6cf8029073606ec1098db107ca02a4ac38ffb0eb6366c7f581ff056a065c6d4485b881636dc2a9820b003a216a205c18f1b3234d46d28987081534d64c38dab07e634d4903875b1fd6422403580631b3e00746de820b0b5a0a526decda104f615040dd8205056a06446d4440b9b5634d41f9806b06da0e6c9038db12032182c0548771081613bc34342cd84260b342a0875b1fd6481269ac45918cf063c6cc4a89844634bc2b9834d07ee0e74543c06b130f05046d348d18f0e128a42dcfa11b4d213e2ea86030d1e17f23e1c2c31b4d1c8690880668bdf09dc11987210bdd1d7e08582d28e1b56e4382c2c11b4d1b2683c8da68d0f064c6d940038a7a1b24001800f0e0917c66cc916f0e19136682b8daa88d30cac035440384fa0fa433f84ef0be21f0c3af87950eda136420184a7078a0eec70a432b8272369a166c54106420fcc1ac40cf8ac611a4067836b24d60b32067c32b08d2067c0c88693019e105427f432b88d2158c8a18365059b009419582110bbe0c6c30140cf88d2065c0cf819b0322158c302835b2cba0b34160831b0c0636f46f284210c8610c421a85df1f7a1044b2b802703863ef42b18603061617840678687023205240a2839901e6430c917816b051e216c4278c671cea092446e484f909e261a42dcea51cda394c7158eb7016240dc0548eb4909f2a1c544468780c603c46f08df11a6a380470192f9005e4f7a067c0c9028a018c6f080cf030a213c42a848d10b5033e0648de1028a0ea40b580cf0d0e0e9c46887f70ae61e2c7c491d111f11a1e341864b0d0d3796b2e8469058e0b34b2586489b7b10a42374b11892a126c6514a83980e12345ee4619aca20c0455045d39b7a3792234c5632c9a49ac34786190d2e188430f85d3022a463c2348fdb22cd174e2b186030ba649ac8a1965b1fbe098cb2e8671057a19248f3845f2ac6007454183a71f0651246f68aec95133f1c5034a8783c257640ef8b11091a2baa541cfa1074d261e4c38a89150e2a0c2c88f88accb12346035663a3d23022b30cb45061a2e1ab2fc45f08ca3f6ab2ec563041d596e2b1926b041e44d40e69562acb335240928e24acaf0074ab15509aa1230bab1cd4f7091a56865a1830d1709377e092812b025a377a9efc3e72c7123769ef8a4690ef21dcad040cf819e2372b2ac10d028d594e08a91d690af109c42b5651860a0bfc51d564fa576226a70ad64f1c2a0f2c6d8564f879a0f1c6d7564d8ac61a3c30185df2c97073cab1423585da08d2b24c1210201591e05384f5071a102c3b986fb248d59161909158ac87558c2b1802506d5590622c8100ac7f0f9427a8377081558f600f83648f93025c3e4563b808603ca4dac99d05fe26d2364c27b043a1b22b1cc0a3071e102c82f805893ff33842c889feac6f0fd4802563587ae4e9ab19d533065d565e2f99596a013402490194e7802a0d4291dcd511d723b7c10a8d749aa348ec10e82171aa148ee75082231ab124c60d984fe90bb48eca7340cf90ba033c49856299aaa21926abc1d7251135564e281a7121935366aa8d572c5235346aa8d572c52353ab18c523187958be4c89279138d355e6aa82210446085c6ab4d4d843635329f8c42927e158b6ade83a6ac5710741d355e785ca0b4a42bc3ad10ae12b23dac6410c8a159a015c02b0b46579c3da86bcac53087411282231d3d4b2632092c8ac4f367c2918daaac4b05bc0d556238862131ab10c5e527d5587e21383ad15a61eec2e4561d84b6065c17d561b87660f7ab0cc02304760a9c85782fb02ce0eeab0bc23b0112099ab0ac5112c2707ac29a5417a72e48fa2a6d19f0a9a176a9f7c33f23b528b60c781469333266458881e114594756a0b93ef15050f561ea91d50a5558463a9877ca0eb41d4192560f87ae106a7f6cfed0a4958361368200ac171b04934495d987603544ae56098ea61d1a480c0a32abd235e652849b11ad224e44981e5120123d6246849511e9560e6598cc10aea32e2656c57d0b1232b265bccb10aee32da478c0392b05237e46f88f111f5581e33782d8931f263c8a456058a26176aa51c65b2945442e28485e30afa442ab01c5130bf2176aab4c27f2ad1580619684b7078557fea718026abfb066c16a550d846e0bea768d50d004d3a8e33385f90ad1357e218951e9aab3a8c6af8d549d473a8c10c82151d593a8e751821f1da157ee52c8a5126122952afcc01d289557de0e190f8abeb133491a55ed807a022a3f7c4250a0a0cfc29283ad0fdd46ae21391aaabaf17942e553d3a7a60beaa9dc5132a7536f6af695d71b7957ce1eb8043011557c62ba85e70ca63f0aaf7c5f321d557b60ba8dbca9ff18fca7f55eb98462e241868b46abd31164ab0522b80620c8c1e5922b2bcf025c02d46d3814e1b4aaf2d5e31d723c241098edeabc7578c11082171d99578e752821b1d41578619d8524a15317fc8548600abbf0d8caeec01f00cd1cfe6d58da11b5a0fcc0dd832106e21cfa6decdc302da36f2aedc3710886256aaebc1731c9d283e50795d71426288c2ba8a1aabb3077c0f08b20a2e345c430b4a0fabb2) (q (ReplayFast.packedGroup 6 0x36648b08db3013e115c02b8ff501f9033e69781c31226072c6d181cd0616033c6ce818d1b360bf443140cf8396368c13a830b1a5e070c48980711b3e00bc025809f00ae400c35d86a9051236940678a871b6636d40ce85611b31033e278886b07e236b42b180cf0d221802489cd9f0446087c6da8a871b4907d622b820b0412558c29c8553056636b46da810106f61bb43ae8c54834b04646de8d2f081636740318123003a36646d381a51b420b0c10441a59b7a34bc2058d9d024636640ca8d9b00de060c08c80630082367c13c81bb1f4236d4b1382171fb607d40d28913247a24527edcdbd1a5e046403180411b3e102c6ce81231b3206546cd82791f4236d410b818300d6132429f8dad072e13fcb144fa1825a34bc08c8dab00d60e641cd8dad1b62029c9324dbda2de04b40c78d9c8fc31f846d24c5588ba0d5a402c67f10091a762f082b3041256e410781c31b46367c03882770d3a31545028d2e8d3b0accadc8da304ee01c410481c31b3e073c00e820f0bc21a74033870306da36b41f984592012029c6d8839b1b5648f46da93ab0a4627f234ecd2f0ac240146da83f30aae36b21bcc5611b6a34bc04f8da900961a741598fe12b72083c6cf8da30aae154c10f8dad1b6e36941f98ffb0d6e574c1bc905b1b611a762b08db51a5e027c6d4869d1b3e087c6d28da7150e36dc13e87571b5a155c105919f25a2368c228965f00e236cc1fa900c950f154c85f919f04cd1d5e13e83f30eae11746d981991b364584037872a8eaf480c80680710022368c1ac8539233d1a762b08db51a5e027c8fc8fdf1b5a14e42a98db707e613622b0cd2f013e36a434e8db70ac2088c6cf8fe1150e0acc6d687571b6606648b090228ac31a746db8d2f013e36a40258dbd05663f846cf802f041e0824adc80570a7215842b181b91b461acc35b8fdb1b5a09d47fd871721ea0fc46d78db32c0206642e282351b3536f6697809f1b7a367c01787ed00ae366c35981990dc636cc22b96489b7b1a746db8d2f013e36a45438dad06fe1d5c02f8db30d66066437182d785ae366a402c1991b651a76697809f1b5236f434e8d9b033236cc33f88051b4a18241128fa10fba0acc3948fe10d6e57146cf48059a5e027c34e8d9b033236cc1fa8dbd009620141118d9f1fc20acc6d5905513be549435948059b660fd440282b31fc2367c80295b900e2368a402cda91b6619fc1fa809f20261e5c3f082950a721a3c7ef8805200a367a7d0c09f044a422c1894a878ac63f7a3abc09f06fe11741f8875721ce09f413782751b6236dc6d28da30c460964148469d9b7a34bc0378a871b5a14ec1f9837f0d3a1b3411181c31b3d2a1e0d180f7029a06840378dbd0bc234bc7d08025039e070c0e5965f1b3e0dac1118565200a3f6c1f78a871b5d3e860588d2f1f4234bc7f082b32047277c6d546cd816201bc3664dbd9a5e023413b827d04e2368c6d48da5039606440cd81971b3a36646cd81211b7a3e866cf802f044641843f64dbd9fc20c548c14c558322067c6ce96371b6528160e581c30a2e28146d685571b6a14ccb138de51b79281600e806706da018c6db853907e628141ab8c5518cf066c6cc4c558eb23eac08c8a8981fa065c8b04a0583362812543c5db2c011c363868da2940b11646cc44039b32102c1058a0500c60514033836d00c60464105866f1b6a0acc16082bd1b520a5434784032202188c6d58dad1b6e0c84b208fad22b1100e302836d0a72102c6ce8db1151236b42b190d7150e36dc6d584031b652a2605396412c7e1dd43764a87a1ae15741af80270c921a5c21c84ea940b36642058d9d1b6a0104b13923d1b5628146d88383150e018414a84f50d2e3152543c40b00d636c46ce8db5073a158c6db83e90c0e591a502cdab0a72102c6ce8db505660e1c0918a0500d60e5c6d684592c823eb49604a059b6a36ac1c38041247a589c0308bb6930f066417b473f87c60c8c1d846c980ce067c6d5801d1b660c84105845d0a7249dc080440b8e7e1b246d68103081636d46d390791f42589c00e818f1b321164105923d032611b44fe473f9b4e063c6cc86c91b5a040c5438da9081636d40a090791f42367cb13801d04422a246d28db1242643640c9820b058a36dc2368db30d164abc22c867f19bd1b262058db50d92369c0a090791b3e08846d290a305c91b260c786870e7e1b223adc3972bba3e6239fc1030e06558a364cdb702062a1c6d4867f0992366422b8103150e1c0c10582090aca1a2c502835f2b3e01ac0a09134820736842058db5020636dc4c3908900d6367c1b682172c4e167c303873f072e36c2081c1031b41102e3648dad081636dc3ad904b1b491d6e3ad8c66950f369c16092111f411b261cc8a8683ff0e2c6d54103832236a40c78279032606346cc8db3056a458484b86eb1fd6040c0dd81ff0426085c6d2904b1b69040e3648d9e801f013415a800f0d46408c38480130409003e006800f020548161f183e507ce36bc6d68db32cbe49aa239c3e708e5463e3b8876d2016549a8b3c3990aae0d927fdc07104ea1a8a7e3d0d71f2d39d61938f969cdb08546d382c31b41394e0188daa9be3369c1618d989bcb072c0e182668e07070c6cf81cb003a019c1cc8db52c4e36ac01d806302320e5c6d181b91bca091c0f486ff0e061c5c37d8df10322) (ReplayFast.packedGroup 6 0xad46d442039ffe1bbc371809300aa368416b8539202a08041018da30372004c1958d99056a36a40c8819f1b3a36cc22b9064865706540ce8d9b1b660fb46d783270baa09141e182e721750b5e3718717011e01546d082d71b5208d46d9819d03263664189d2c71b390b5e0c8819b032e067c6ce8d9922c236cc83283ed08a249ac6d74235811e024c02a8da109920fb46d7832724d617c40ca8d9b23264a4c2e28da3037e08d2160cd9d081634ba146c19b032e067c6cc916124de36ca144c0a12b8909260ff805c83eb063c0c68d99213e366a067c1910336065c6ce82d71b31015606780551a5e1f0c19540559b7a394c067818f1b3a027c025819d1b6606546cd819b1b52015402b86b30d761adc38b86a903ea0824adc81b90386368c6cf82891ff608c46d283f507ce091c1488db70c4636c20fac7c3019f01546cc80cf1b6e092469781f51b7a1a741bc42499b32102c6ce824902460d62124c2c11b5a0a3412442c19b6a0cac0678db71b32013402a87030416100c337855d1b4a18246d38db704e2102c6ce80a50566015416082bd1b5219243ee87250e7a43fc1898daf0cfe36cc22f84b71f8e0f847de424986b20cac159840b1b3a033c6db8d990492100c6d280a50eae1c146d44249803a09221acc32b0566033c6db8d9906f636b4364853904160074012835900cd0dee02a8703058b155c10541f59b3201546978dbd06f2027c162918d1f561ae402f805707260df40178db51b5a47e46cf40cf9b320154067820903ea558c1598dad051a34bc0908d9d031a064c0c88d9b22c236cc6d4837b20b90a366cc840b02463672067c01d019e09261468062819f34bc0678d9d04921a1a067cd2f1b32068c0908143019d09260e18d9f005e072c6d18071039a01546ce818d0322366c17e8da905da09d41248a8721b236d46d8839101460f9c83342499b46367c6d28261049225f21bdc6e50dda1c643ae837b0372070c0e58d9f1b4608c41238249051e36921bdc20b2ac614e42a98dad1b6a0fc41bf8c5486f336740c88da9032636cc0c68d9b00aa0de4105820903ea14e41598db7213e0fd413e86eb0d9a1e5c05087e086f336740c88da9031a366c02a81cd0396368c17e82ed13610b16697845100aa36f422b84591b6636b40cc819306f6590c6cd8d9d1b6a36dc04f91f90d3a1fb40178d9e851b04646cc832b0566102c6ce8055028a0b0415e82c51b520de438190d703ea459c6db8db5080609f46d280a50c120a344e687290c5a402c7e3845102010de620581450232366419582b31b5a1164b2086eb0dda1d043ae83791b660fc442d43799b5a0cac16282c1056601540cc83790396467c90581f50a72144c6db86c90acd0de60cc8d9b1b5242846d1432b8816367402a82092b7207346d1832b033e06646d48d9b03060bf4176817112150cae02a95b90412073400e80630e0636b41958d99041e3f8403384590232102c6ce8db308da13c44d489fb0d3a13fc34a84151b6e0e6c3868a03140236d491e85891a690cae6d1819b032a06740868da91b360bf46d982ed08aa26ca02ac3791b32158402a86d30412007419580628da70de46f8456186f2366408c8dbd1a5e018c00e87c304110de62b083791a5e36f402a4561841200742b0811900c636f46974561ab72368c0388209004a0074107804d00aa102c0338d9d06da15848b38563072e36d46db8db104ee0fa430380a709ea431436945618412007402a806706da102c6ce95b91b4601c40e18d9f041e14e46d685610aa636d41108da508b21c346d880a707ca0d5c804875904ea3eac5448da88e1b0824adc81c30c46099c14845619b5a082400e805500ce0db4adc8da300e2070c0e7820f0a7236dc50283f304ee36a42b08db50ace4eac333845906ae1d647d580fd2c4e48f48b0880519bd15861b6840b1b3a0e6c6d88459014e40221bcc3790a72102c6ce85610aa6155c6db8dad02461b261f98dab0566102c6ce870d1b620e6c3648da90eae0294431d05b1b491c361f98321014e0dbc3ab83531b521d640cb819f1f56458482e8db28ac3081c07b8db5080636941108d9f09b301040f9850b2b790de67ef820b041e367c00e80250566018c033811906b236d41108da51bca0a3a1acd167073636ac6d68db12c823eb4ac340559a5e15846da80551fbe082c8cf820f1b3e244c6d182b3043e39b46db807104ee36946cc8da70582416c1bc8db11b3a4814051818d22c21caa02ac5611b6a34bc29c85530aae36dc6d683f300aa36640c78d9d013e136202ac5611b6a154c6db85571b5a0fcc697870d00aa36cc0cf819306b11c362b08db51a5e08240e18d9f043e36946d382950b560b7a1acc3791b3901566d6845d1b6e14e415981010dda1d7462a835900aa004400a872b04fa09dc3868da88ac334bc1bd8223044a36cc6cf8da71b4a3f847ef82c305820af415982c51b3236a42b08d9d031a0a3c6cd9161052a096484f953b1b461b9417686f123ea05546d784a729410dee0ce819f032636642b08d9c83eb082c2a98db52ac636b410482b30a720dec0fa810b10c507d6ab18dad0416154c6da837b04120acc29c81f51b660674431cd9908b25904376875d258236aa0fad5631b5a08241f8845503ea21a408a8d98819f34bc0e18d9f005e244c0678da90322066c0cb819f1b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc186889a851b065caa642498c460a4a120c32322c908d68bf9181254e31ca100c4f309b507fe240848d17ad07f62e385ee83f356e47f0826683eb010482341a5ac7a019a0b8c2710d4505561f2812306ee11640aa801120110556091837708b2001a090c3e506de1fd2081c50d0a69033e17b8244812b15742b2864881230e541b1405585424feca0a400f813e04b402c400d84ee5482003d20306a1000e00380031b620e046d5400780aa36840018db1000e0f9c6d9819f1b5206746cc82b5032636740cc9161001a13d409195be800f000c6d8800d019e36740038da90336065c0cf8d991b3645846d9812302e240da003c0031b620034003800f019e367402a8da1009e09e404a86fb012236640ce8db309e606b40ce81a51b65024602a8da1009e000c6d8800d001e09e43518709056a081400981230e55003e0018db1001a01546d0806f0122366c0ca8197033236646d48db308ae003a067c0031b62003402a8da10206063c0c681911a5e36646cd91611b5201bc13c82b51b7a1caa006c0a3014e0b02003c539000e36b40018db100aa36840068d2f0816367406783991b6a36ac29e84f51b6e07d40038dad000636c402a8da1009e0484935845102aa02543cd87950eda10141e28fbd094e139426b8db282ab001c6d6832700aa368413c82731b52368c0cb819f252504860018db100aa36840278daf1c2a0c8c20287710ede1db43a587610f364a3c1d8827304da367c2e28da31b4a071412c8240819f001c6d680031b6201546d0836506d2450c00f832908a236bc1ed806500e645d408c810d1b3248c46d48197033e366c2638db3095630ca006c00d00aa368413c81fd03f236a40908155019d00366d58dbd000636c402a8da1009e00c4aaf832b0d6607ec371879b00de00346cd80fb032a36620fac07100e6368c4278dae800f07d4003409386de42d2003c0031b62001c6cc818f1b3a06746d984f309fe024c1bb8455117e043462441f5800636c41f280071b3206546cd806f00aa3684027818f1b3a029c0cd8da904f202543ca86a3203206746d9836d08e6181422a918b06ae465c33e85390c0236da049c0071b3206746d9819b1b52000c6d883e50349001e0018db107ca01546d08459000e3674081818d032234bc6cd8da901461f6a003c0031b62029c27a812320e60802001c0551b42000c697840b1b3a001c6da8093042e369c6cf907d21820e5c0ff8d991b5a1d647d582008127000c697840b1b3a08d437681f51b3208046d683970125080609180551b42590414682d683eb000c6978da70492001c6da80551b42066c86081391b52367c03182790376007c0fa820084931c3c11ac75d012607fe0038db5000634bc02a8da106da0e5c6d68dab0a7e4b0422a8459046a36ca0fac5390a7e3e646d64093800634bc83e80071b6a589c6d58537070e275a003c0031a5e102c6ce80551b42416c6d2826d014a000c697839b000e04640354007800634bc1cd80551b4207fc6d981f5000e01bc0068d9b032a065c6cc8da90fe20ad404941ff83fe08d60ce8d9883ff06646cd819f1b5201546d082b52082024e374809283eb0fc40fa8dac812736a402a8da1000634bc8088d9f253e084c4314007800634bc1cd80551b42013c04a8fab08d236640038db3033e06646d490411b35001e02a8da10fe245840cb8da908ae48c2001c0551b42013c0018db5012636a40c8819b032e067c0908d9d1b32366c8b08db3013e01bc0ff80071b5a07d482d8da51b5609b410c8031200507d61fa83ed1b6e07d46d74007812636a40cb8d9b00de06446ce809f033e36cc0cd8d9922c204840018db500aa36841f8845d24de494c8ca8fab1b4a09cc35c8da320b2001c6cf41ff86da0e546d58dad00624b0c9374093800636d4049886283eb0c9c94a40939b7a07d46cc818f1b3a027c0ce8db300aa368410c90951b7a07d46cc818f1b3a027c0ca8d9b00de06746d980551b4209e402786f70dea1bec38c879b0e16024c1f885391b6e08d46d641f59b7a01546d082b503ea41040808d9b0332115c6d941f580aa36840018db50dd63fac0fa821910c507d602a8da1056a000c6da856f253e3f9c0508d9f1b463694003c25920a5000e02a8da1043a000c04f8d9d031e06340c88d991b3636a415a8dbd03ea43547d580070d72092200bc623083d000e0ff80551b4208740018dad0a7e0dfc00b82791b52048414681559fea017a001cdbd000504860c8819b1b3a04846cc4003800636bc03981ff00aa368410e83131b660e4c02f86b30d6e1b8c8c88da90336065c6cc845722c203f2001c0551b42087418981ff06b20db46de8dab00be00c435986b50d761bbc3a487b3000636dc195827304da368c6d285d502aa438a195cdbd00aa3684027900300de366c0ca81970655000e10e827b000505561af85391b560db49d38fbb078a103c8e08155038a589c2d093c506950556253824505ce05946cd84c102aa191c0588c6705ed0d6619380551b42087418985732286426c7d885391b5600c41c5805b0d663ffc80a8da304063eec8c9843102ca074412242038a2617542b441ff80aa368410e81ff012636dc04783131b660fc46d682030d6636f402f431380aa36840ce819f032636641898da88127023c04980551b420fd46d9819d033e0cae2f88da885af) (ReplayFast.packedGroup 6 0x41fc219936aa41710dc0134db99b7239da856c033215940060e19000a40b18348e3520388f612344fd51f59e06116471851df97e611ec5f151d3937e11ec4e051c7982e52dc61551b98b6a430a8d2c0bb2571465e49d8924a21719348855195808a07ca8c9c645273d355e13f8d56a0bb4174557518d837e09cc11941279fb655440934d69a31a35a43058d90a31b181c3048d66a317146c11c85daa30708ec13251818b6a569a8bfc3990aae069287bc09321ee436a876c4572b99000613680a1000256a2145c0a1044a0a2c8764b1b9636134c57b517ba7ee33f2626c4cd099631322e4c3c70b913a5e27884ef1d2d45d601f95fe9a5b10c42374d279e8e563c76f4d1d9a4e34b42ba8d1ca15b02bc0b990aca2e711641924da39f5a5732093c02d013e049c02b4c67852e3c12537ca6b18ce29ba68fcd1f1b4543062d990c0a2df08ecabe4e4188aa115c72051678c8219142b45165876e43aa8b0c42f01d5450ea8d8446a26b08e428d81d4a1eb04dc0db50e787fa185a85dc10f028a42ec0108435017241fca8c50e39dca009c28d91e6a1b30b7c0a250d589c2594a862c0c9225d34c60918d30a183427c29750bf8046007c07950bd8226031a85dc10f028a56ac01f80f2a14342842c8859b176d4286a0189c6a13f446c0f68536a12f0e542975095a12a1be2468c8d10dd9425680595cca117025c8d2405b86da016a71ace3d1c56148c71a4cf78c8a33da842cf191dfe182c78f507b80c60e8a833c2bf08e141865ef85ed17c141761838944a0b30424910505384f209d4765504185ca33da81dc64108e140deb308c1a925340dc5528303125140de18382ff127d408ea58865d16f133e66658cf8a02b037c07380269b3b194c6ce4d998aea366247cc03111f105560538154a027048cb20500d8caa4c7239fc3c70e7d024e1f28092a00b096c1484619848e18627dcc1311f713a8e2898ea2a007025cae04ffb8cda56927f8c11f2b153fae22a95889fb705b4ac24ba38ce62e8a7e9c3f1232931b63308c6c9f43072c9a34ba38c962e8a7ccc2a128293db62c78f6c98a7311c62984cf189d3e060238fd29ed70264b124f5987da0f1c2799297295e1f7a393c123206d026e04d872700f13b0e1b996449cdb18fc9624d7d9afa0df49254d7d9afa0e241c08d869afb3d641c78d7c9ca703a407092989c5b103c1ec4df1873648ba6f2c27f07ee185a6e3c2f32732502a6dec5e70f95081613d82049b73182c7434db781ce112a6dad19f05e936ce14f86489b63081c0ea4daf8bce32f49a94dad836a06126d5c19505ed36a63359423053e0c5c9b44da7a2e619d26d2c5e71f1134a628194a29a4716bc7d14d1f9a3e348c2f68d289a3f17942f38d1e9b47349c69685e31a553686109825501363eca6cfc66d08e1367628485ed0a892c7e0ef81e1163d1fc614187f09b37143489d953e9b33140c9a9903b24ad34d62f2935523b52c9e30085d88f971f2c307456f8bce15ba243cb27090d34be87e92b89a331604a524d0b847a075267bd28305a91c1e0df870699df140c3954c9983ae2ca2633cc67148e326427688dc993332642d78a42993311dc5248a51091e32644394ca18862449a64cc5730c0a290c2da8a4f12fe140c64c868d14b2194c2f38cbd2bf64d4c18584c909de554c3078a390f9e1eb4a514c9985b628e4513865b03f6078c14d914d203e29648999651084a51445254c83869a11c2633c48b27251b1e01b83430d8e01ea62ac5010c5e46e42ed46ad80a21ab2189c3130ad130ce82781f09513157c2ef4a879bea39bc6e38e2d1d863b141e4908494e70f948734a058252405a4f2c1272b19154e2a9820e93ab475c8e9811322f5246e83d891a84830fbc12049d393a627544f24a01a1ae0d8a4efcac5067e2b1a4eac9d513a60ce44eb49d393a627524bec5e5112907d612c81f4922b0fc4278845506a2584424f4913861a2f02485c2230a460174914834691f30e2484c9025001d23d609489351fe2405a36cc0af0db11d0e1f6874291b7061c021818491af011c0228188913f012c10c826d2005226e0df90bd046121a605d937e90c708ec9cf485b80860222402d4e514e6320a2c1cccb1a1508d611a92b1100a163c2c18d0e900b4ac468c851f256252fa3fac5891f111ab6b2283f30d5901a602080688fe316342f392a325ad1fb67dd82032a751f8634784ea8f8708ec133479787fa183a3b7c79f0e5a477c293476dabde54ec7de920e8eaf199433d473d8be655e2395c33f0a491ca628585a90a651c96348864b18091c3e219836108e1051e0238041028d1c36270846c8e170d7c90b470586be11b2381c023003e03aa366d2810d9a125424d8c988dd323d446b46cda5021b3466a46d3881e0f82366d281091e3282364c4cd19a51aee2658ce88d3b33bc6648cf68be317c447c88db08ee23a2343c09f13bd05a60c581688be317c498088d28be3123496a45ef8c7e191c16945a1869e15222b7c5750a06471a2b2cf6b2cb1158614f835889b7109ca2044738912227a234c15d05f609740c1440b81623e02201c63d0c8208ec1ab937b05f50ec61d4923e86ff16444fd437bac0a098c2f091ca86f354fc34c4359aa6644821abc23b0bbd0cae04383de8627191431e82d085af04640778de082e302940b842c19c4205bc6dc4293912e)) (q (ReplayFast.packedGroup 6 0x4e92a1fcf852a1d50561d3803f089d504e96b864905a63e140ca818f11b550269d2837586ea113a189c66f06254da620a837e994717cc289911722650b2680490a105924da434b837f86fe500c2c88c9b9936328aa01c9e9090227b29ead65113210dfe9e2847b091a0dfa9b4c57306be043c9109413040e483c6cfc06107450b269b486730be2500c850835f27aa191c1648d9ea7ab4f543378673022a067caf35403a7aa19cc0cf819d29854fee2b9839ca7ef159c2ae839ca7ab4f549b486730be11a1e0588686a07340e455e53f58cde0c5496053f3853e54729efc08318a14f56850835f022a11b29d2c93b27494eae4e8859118354e964c8859115714e66223842d202a113a28ac5170a294e4e275819909894dfe321937b9ca6112228ac6430a2a112a960c29f25814dae131919504c94da634b9008910f12542488886a6ab190c2319412a63b3e042265301832e130297cd2f919ae126c47552f9890250228e3c6912995402680485890ce6471a96bc647223a3b9296ad2d519a6122447b52d58936120447352d181c23e02963c11324214b1626e93d4a58736ac16c52c1a6d20bda8bfc29f28460c5c0ca82d8a013305c2cb89c69c270c1c55c4c3d8866519261dc0b701d9205e1858c54902b30ec61844b5867e4f92258d277176e45fc5db92af1672194491c902f20121f943c58bbd102e20545d98aad060a290c960830b061e12d42588bba896b0c1481787eb0d621f943cf85e526364d2c7098c3c896308ec81d82f905ea0ea40a684b1096a13245d881952b3d40260b08651205e1f943dc8bbd155a0c1452192c10616402417c83a9045a08ec8838bbaa58340bc3f18f871f124c248a485e1177255e45dd52b1aaf22af2957cd47178134b626e8d2c9893314c26684d318914aae0428186a51f56e4a6752538bca464a489cb3912262dea875d25321d53cd621390d09c4709947d49194930f0a7c4c34a5f860a297a62fc58518bd373e3ce87b71129351e94792769a7734ec6a381251c45351e69d8d469b9b3cd46e783c9078e37326e7cf23079a373a79acdd11e6a0f2c7924e2b9c6238ac10f8d3c9ee73dcc0c4528f8d1a4a3c95586911f9a1f4a955cbbf11421a4424d8bb49bcb379491752a98472177a953c19b08e94a8e0cb943ea51f1a34947529f82c2508a949c33f11714a3e348933ca50f157c88b528192860c245215277928649961838aaca4a7426c2b8524b845a09fc8e652318c6a1caa874c1e30af643a2914c5132aad485e0428266a3271ac4ab48610a2ff2ef42c48bbe93b316442bb89d8a2830eb48a04c3ba8f630ea87bc3fd1e693d9e20b8f629ebf2dec1808a429ccf3d9c7af84ab1ccd311e2558c46a1e7067c893503b84764fd41ab5021a3de1132804d3a5298d318e32394c69887310ca548c62887310e48108026a003157c3244ff58bf255e27f9c237010a3fcc19683de9fe7552401382f128f13ede9729121046e10e27b9c18d03153d96637963a9e9f03ac07780bb088d392e22e90f69c9308ec8c983569c8f02145988e45831a062270ec2072971385619083429c273f943074e118c8e40ea707c3c7095938260fd8581250d37be2f688909bbb0b6432384709bb315f46ec4ddb894e0eea6ecc64d0bc6369a6e2cf4f1c893446042826898d33fd4ae64b1b96363aca630c5e10f9530f62c486511b4d2c6e2a08eba961f178c3074b058a262aae2fc936e950f48cc32191269437140c2ba8524942708f417d49dd8476537a495c91f125628ba2c3c9dd0b0e34442c98c688b0f161c2bd8c6293bb27745098579143529ae32286410c8e47dc2b64a3da33e4b62511c5b5228d17262e4860e933314440e18530930b4fcc53a847b14d51c8601f8066812b0d8c04a872100ce043c01f8985032605124c2c72100ce00fc0879553032205124c0d1d51331000e001817302de37aa001c00302da3712204cb0f16362c120d0c985090a26020b4cdd502ea3a1204ac067003a082404a864700ce00747f9801b25d204e40a0813f08120bd41b1843108be05a40d04a1185fe28f2204c09500ce007401482db05663fcc9748139028204fc0c58409226525764ae89db255631842cd8a1092bb257463995d51445257695492ab0b1a2772204d2e90316113c323855d0ac63b448bf923d048e09a414a86050d1e1a5c31583e11c1e17640678199155630e47238dd91ee625745438c3d0006386c7088def014e0f342044c3d987a274c22181e3194530f66ed8e9321e639224aecddd187a25741c68f650cfe3d2a6eecddd1c1219fc7094ddd870e38526eccdd91bba0e1c61e8e159c2a30d26eece4b1d3637748798e1c9c8f37b47458e991bb2391c748ce9b09ea3dda723cfb7187a3852707cd5f213537666ec8e471d2243cc7074095a00256e415e8094a0034ba47688141027e062c1339132987b0e1c4e98443187a16446214ed18082400403344099da21022008c3cd006e0dbc19081212c120d12003d0090022001a6dfc06d00e636fa909c75d1fd5374e7418dd302de3982908c67108e2488481ac6470d993b4681a807c8d9b4acc76845f18d9a17c27e9c06f1fa53d3e22b84591e9d28862f18a20a417110c48a5001a002070c26c8fdea003070c800820a889740542254347888600e41a350018082400271bc4551c6d10e621c920aa41f) (q (ReplayFast.packedGroup 6 0x41c55480cd2182105433993b710cf219c64d89e8a597268c0ae82a705f6064412e8186a0f74d1c9b5437f955210542ad862b1552248420a857320f64b2c1bf866d06be4da428b946ca6d309149b552cb820e15cc6539368a0f72aa44908415020e15cc13195b906fe4b2c086907a800300046b54ca786be329a98fc8d7031a336272dc2ff171137f62b993cf06fd27fe0b289ff0986191ca9949ff82ca13124d1c0230036058ca1c40cd8d2e03340ff4911865e130a230c57308c2459c17b4461ab7257e410440cd8d1e2aa4066869708c2470443344619552248406690c108c20a9c08495331345118633981071552248416f8573019a33c4860801b2382083418e860313fe58e4769931f08c20224132862b1bfa064c0cc8e7b1cb6372ca83816f122137f64908aa9218204244d14461882214dc316903307c103364908aa908c24204083857306be1a5c0668ca794d619b4a99939f046e329c23a8dab833636aa066c1b7020e19cc17080ef263a0c7473d8dfd2c52164406644619552041c33982df08c2420634b855a88c315cc1af9081021a10d4653846d003a064c0798460a78b0d7c8408647021a3f66a99846c999f15dc4714c9b81ba06bc08490d8941b4f1464d4a09a276333ca1e49218d2e2484a5e8a0892431a5c490492b97be1254457492192421614483d0a1120e0c144844921925624824ffca0d091a3f624d1cfa52275156e4ff86731346156a504c92b27aa1614490455b9412156a9d5c1d30c314ea61808b8492571a5c49581d3276e4ea2553c19f033611b251fcfe10ad528be51f8aa7060228ba83dc35f0cda5334653801d20f51866b288619144d4ea6b28861927aa164451750818cda0d7c840531da63a4eaa9cdc047004d4c7608392190b2240da239c47317394b46a368ca6a59715cc1bf8ced8cda0d7c910856c92ff0cfc5ea492ba76e24aa385c66d0e1524ae676892b0b2225fa901c411210e45149014ced860a24ac18493a8925b33b41314921924224b2940c1d3250133ee80a912e955333ec55452c589920fdc47652c193220c1c48650a1861225fa51fc2ff060a28fa3afc31b0ebd3366022804703152aa6554859519b136d6013911b25652e666da90a0955333642cd89cc94830a7c53149eda1ba4e9c962492d94620c041848aa903a624b2490c30505fe0c1c52081d31241041e4f68b99020e36d2901cfbb073914ce8b48532973327b45cc90a0a2f7043c89184f902852e665cc89ed19b216544e6498b860a262a850c9cd0afa2722820c023003e2c426dac5970b0a307a64fcc9f0b2e340e9019402820f50dc0834cd99376165c5de49ed8d2e27b2667c01b19b215cca97852f0c8618f498e4ca58a1a4bd2588c5731477446c29749ed99f6041c2b98a3b162227b489d952f0c8618f4968844c993b15cc8614c878b0a321a506cd030b0a2832588ccd9020d28ee51d8cfb020e19cc58889ed2276190c31e8c9d1b6a113264ec5732a5a41024f6cb111476219e3748585193a27b424d8866993b1234a214b11820e112c51d8b1113d332744f4848113d93276246847b199e16144fd4b11820e28ec2b9952d1622043c29786431f4a57440cf945a87430dac1d049ed994a16144f649e9993a16144f44fd9997616144fc4b99a382041a5cbcb9709022e627b6c0dd29f53986a988ab283ff07fc5f5847b17b536de9cd89609b6b02d4075804719b133ee339953e99db4e8c132444b8ae654bc29786430a22112a66cc5730a6d01a6034853698bf132c6814b11aa3226647ec4a3ba76e041a4fec29f1b6a516a083c107147627f2343c55b09021a1a51dc107140f15dc2c889c88abb2824240855c934712344d195b293ff15dc2c88a09091a27c24fecc130b0a271a48dc91b06060c2451d49d9a33e3f7c13149a38b0a27ba2adc55b140d24662f792828d0f27f42c28cd88bef45ec676455d8ce615dc4ff455b8b0a33ea28ac4312a250c4e37485850aee2c4443642d19eda27647b68c5f13ad0b2648c830713450b1e2158648820f0b241638107062a3bec9d24107a1420b241639009212615cc083861f02160e741ae96432c0e191c6db8ee4820f428416482c70cde15cc083820705a21454a0a856706ba50fa168c2c7059219bc2b982d121420b1c164810b020e081c1ae8397202a050c77d844b031a191c17b93a485a314542b341078cde15cc2b491670c860b646db810725310b1e163819f05a10b4e80783a0858f42842b982c7073a19bc85082c90ce6424c16982d105ca0d74b2193f303360c4c16a42c785a219cc80490a10592424c16985f705ca19bc1598573082a06440cd93f5032e4a6c34392cb040e156c1638649085a5022168d0a10592424c169855d05a2590c9fd455da012187c16942d18ce6428416482e50cde15cc16892d925920d74189d2d727490b4e189819f05a50c4e33990a105ca19bc2b982d3062639849fb86730ae6428416482e50626081c1ae855d282a50fa6f0cde111bd3986169900921420b24339909305ca1a3c18982cb0cde0acc2b98415062a06440cb929b0d0e159c9bf93a48d0f0e5c2b288df1c7635cc7938e610d0e3a0a189c66f0ae6459cafe42d38ce60b24172866f0ae60c4c3da856705a6065496093a51ca656da189c6730ae60b9418990a10592081c1ae855d0cde19cc17294132582) (ReplayFast.packedGroup 6 0x2f8a9fad3f709361274244865100024fd433a87eb0f5e4fec34b884d21262ec2426d0932382213468c8beea7f7424c5f553f58ca200049fa53f7892a26fc244909313814fd69fa829b21262aca9fad3f321262fb29f9c6750fca1414a1d87d89e6f3cdc54a53dfa65e2a529ead33b2a7d2136849884ca76b21cc1828884a75b4d04a3253ab850629229d2c2951a210b4e2d482d2a71f1a449b15339a6724bda9b4c84b060e221299fc0e901c2446a98fc1fb15754c7610c8e76a603086477f52cb860e4eb293cd2792c5e0784513524b956611ec55851d383c6474a6f2cde51a21472e8e58262a4072f0c1d68bd8a3ef0c1c55f518f88022c3a8b3ce5b1575436614e8aa0a193075c78b42fd819e0bf285bcab321030c1c4a450459f0a08dc9064dd9a216492c6ec4f49812e3d224c3d3ab2265161e18a8986896319cc25842d185a2161a811c64f204536be3298dae84030f9c1004275814e09d2539c09f14e540ce2d4946aa01316cc29b470b8b521c2a70ec5171c3924c627089309f6b008ca8a4dbf80de36fa6d0c26d1b41242e017890a913f028444f4fa1809a463a65ec58d19793d2601b90c89b5f16346d74469854e11a236cc12b0db109d61f290b6838309d40e0426b8b0a09aa79bc30514713c5e90b94c5247d392e4928885034e2ada6dbd25326c5257e6db848d0902257a709ce13092a12444504e13914a12745d74cb1893a32c26f0c01f27bd374e1b095469a4b40bc92987ea918f0cf419d88c6996312144534b998bfe459a46cc491093a2362554cbf1154711ec5f04a29836a219a508d42d132100060008b99196247045544301942228a41808aa294230c145084cc7a7fe2aea4fac9f5170d32c60009008994f4e3c55f4a3f970e28be17f8ab8945b2fb423d8bdc9413074c51749f58606253a479d49311e524862f2900c90cf436442cc1950309214e68d85771a492136459848917e51a1e0af95408b3f097c0454449822e56b421784488abb32c42c889f488c3123499f444b8bca344a1e4cabb060e25421d0d5b905e90b4e67882090e1509de7d0820883fb38cc0928d6a82af162497840cd9c26253a000caa9019a055c0008a0903f9055e00089210ae6055c0668aa904ee4304225801b2a5e424c03183a084ef000406681fd8d2e0b4a0abc68f0c56055c5548411020e19cc16f8277274600049678415019a2484123860506da3c5c9d2844b03da06dcb1480631cee370c6a48e711cfa00dc0fe415792422aa420881070ce60b7c13b8415019a0f24860844b212610bc0ab43c99552105400080cd05a7424c16942778c5609da169c55d0d0d09de5548411019a2484134885b089d07f613695a8839b3a0c7408dc31cfa39fc7258e24800324840008aa923821a3c29c81070ce60b7c0e681fd263a0c741e441fd839a03344908aa9238207f42b980010c4250540f98277032e3f0213bcc3303e609749a341cd83fa214c49080010ce6041c16f8aa923821a3c0e6931d063a09da0fec0cd10a624840008673020e0b7c55491c10d1e14e4169931d063a07f41e4c621079107f6083892100021a3c55480cd10a60b4c18e867305be470498e8eaf0c0a0db478f81fd1da6085c2cf85231e2507f6083892100022aa4429867305be4704adc921703f90b4e2b981cd0c425594131807f046e34147c2835d089a3f2c16941cd8ae618b43da81cd0ad60d7423043c99e32091c3028eff19364da40548ed3037209b442642779e3215cc302836d0c5a28fc78f903304b23f841f48dcb1dea3b4c036809d04ee013c82283c5079a0f249d38f4890a7214c55491c12749214e4298621000215cc4908107019a1ed4554939f046e505463748538002033455491c10ae621649018853274630ca42cc921000203345548263046e31bc429c57328291ed6323864123ee459a000c921019a041c2b9800126fe18ac30f8c9b0bef4b9c2b440018c56041c2fb89210d1e0c7455491c1263a19cc16f84110a720db42b980010f69213610d8fb48fc3011c2274001a7463bfc1238605125a30ccadc804110ba00023dac1070bee2484347831d1552470498e867305be3bfc20885390c0a0db475782211dfe091c49682692b724394000c0011da517de55480cd124247043da862b0bee4c7c0f98c33281e3f022fbc61f0c564dfc1318269046e01fc2fb47b592422aa406681070ce60b7c3158411082a47043478573125a56e411b8ca70fc24b4c0f98041008e4fa442e87b48fc3104449695b9082a1a3c13495e310b60224872913d00361ed63f081632c5206dc08b8de11d05058e516814a82af008c1de82a7036e4e8c4d181632a664c040ab944509364c122fbc5731a0a3e141ae83310f6a58ca0abc8df1ba63cdc4268853075a2162066c1571552033499d892086ff331c2fb4157924203340ab837f1552430434b88669e2f041c18e85852bd63b4c10d8efe86ff42040abc921019a2aa41bf90c1004654549da8aa9124243042b98cf10d1e19cc08380cd0d2e082438584eb25960c742f88157020a54026fec04703050736adc8209039a4e7a64dd5b9041227a60e1826286ff0dfc55486971bf911869cf815904b611840c8818683fb24843478539048e181408395b90412073401281b9273e0ef498e831d1e323c5c78f8ef507d207f2433c1070ce6219a1bfc92106fe)))) (q (q (ReplayFast.packedGroup 6 0x511c33a87e50f722b946ec8f6e9f1b1a5c4d84dd996760eb45a04a29909a12a459e847b167d12d600084a9136221345148b4527be3cdc25a864b0d222d3a514cb450d222cec5a7864b1f19213642684a913624f7c3398a28936312a44268a95265e2d0c2468b3d1f9a120459f44a9936212a4a4245258f3e1ddc2928aa38c6a11124d8c9b109524d32516c16123d526c62548651109a00044d88c25145a06d45518b31157a032433a829b0fca1fac39686b10562075c6f24aa3895228b4551884d0d2230a47e68be11362309432880011bb219d43f587e30d623e1c2488bbb05a63074a1992c526a53766254884d15463f345f08bcf182a0cfc254865100022af433a87e50f3e1d8e9188762945b12a44268a2d154712a45f88481181621343398a29154536de92f961503da47ea4d8c697095221344d88a2d9f9a4e0c5f049b189522fc434b84a90902302a4aad2e91ab112d633a87e50f721e7c86444a9895244cc25484b5109a51444c384a9945a12d40008db7212612a432886750fd61ebc4aa943d25ed25568e089548953213451684a91b6e12d400089b10d22424c328867521ba3764a5a93a89bb3194433a87e323a637649b98c23238251028e9d3f523824dd286ecbe326e62f9a4d8c6510ce612d4000867521ba26c434c50dd800228b425484b51b6e492c339909323a643724d8c7eb0f5e28b46db90930ce64c4495e815f13624cf2925c67321262f8c6ec8bdf23a7470499e4db7945a12d4000924b23a6194433a87eb019a1a446db92f0a49712a451684b5109a00047e693370d22021432886750fd6492c24886d30961492e9258bdca753329c9b99386a66f213451684a90002194433a87e50f721e7c99b96652193141486491b0a1bb194433a87e321ba37642468c08a66f3f3499b8bdc896b12d434b898695074d2455a44b58d2e4ea44268a2d095212d4983848d25ed12d67e686970ce64cec99e44a9895244cc4268a83095212d4a28c6910ca200049be919d26e619d2a1bc5090bda528a25ac697150512a625493a9145a2a0c00092f720ba12d40669437287b124493b543785a61a5c32886750fd61ebc4aa44b5a5ee194400084b489532a0c9d48a2d0ca221340008673286e12a4a9f86750d220004a1e937328872f9ca20c491178150f65f1937589222ef29b9c7e31f0e1fac3589374a1bb4fd45f14ae5a1ba1374218943d274e4dca254c6910ca21a5c16986750fca1f8c57287b91f0e2abc5ea8bd1179a50f48e7946905362f1c254924095cb1a5c34887e50fd61f8c3dc86b11f0e50f4572944127ea4dd62f2937528d14fd655f8c0127ea307aa20cc05185a51d4611543da96a4374653947f22cd50de9d48651000250dc5e58aaf178619d49f2850505361f9421f87d8a86f2a0c42693a900021a4432886971f1a306c60b8675285b17943f5930b0d624dd626493749f1b3e349f79336a753424c5164a83950644cc5418a2d109a074c7e68301091a4ea2541ca83145a474e983848d1f6b424c97b4a83909a28b47e68673267a19440008a830cea3ed416987e315ca123455b91d318112b963f287b91f9a480c5ef91cf15c92a0e3288a830cea14143f2879f266e12343958bc8a66f2ac499b89bea7eb1424212896ca3a714244b6842517f13ed67da90c123a54f0e17f8b7ca57f4e1455a51d38d32564c9d392be93630b4c9fa8ca723a60bfc72d8d1913612b969e18be30d1e2f9a024c06100912b265648491090a2b92564cac908f62b1a9fad0c1130d11862308ae509022ba2514c0e5145143669ff9014945b28b486c92f708f642da4aac955060e474e8e98abea1b3436451693f51099505eb0a9398a82717948df53f5889e111c073864327ea44caa07c42717655026935839ea4972f8c9298be6a1b343645168001019a194433a87e50a0a1944a04924aa1b3213451690d8a7e71414a1d86aaa1b3000422791330ca2039c06693f321b2111c9ff8f8492ab24344aa8d1912a1502614d83070fb24bdc2118948a8070abc8d853ff854a4fde11b939ea3a7264468c8aba945b4fdc4268651000219d43f2872d145a474c0da867310ce032407180dd08f6446c559938103ae14d28e9cefb0ca219d43f587af0ce6534477d81b510ce038c06e93ff289128b642680011df6474c32886750fca1ee43cf8a2d08f614148ed91b1067e2f148649368a3a700044268efb17ba194433a87e50f3e46c48e98ab0a7ef4fdc0ff53a9a75229329ffd11b218214bc5f189bf0b5234645ef53f79df6213642688b1109a12545f0909309122fc4426d3f7109a225a9fbc4950912213459f9093167921369ff849527ee2134a2453f7a7ee4ffe42693b4a7f70c1455953f789122134849936995660c14524492b91b2231242ac8a5091a22aa428c85509022142426c92b109a4da2444c889091a22329fad61318dd2136495964f1256221414d8651000219cc42688a51c26536424688ab296a1a4445488b7084a40bc92087e5115e1f6428282d31159213649588850536194400093f50d2e22cc33a87eb0fc61ebc3588f8727ee505c34888a3228a22dc45485e51522134c8df884d11414fde9f988aca7eb22ac2409093114d2136849884d1381436614d90d89257126c24a8651000219cc9fb93f51562384ca6c8bdb0cea1fac3d7933717ba0b4c34b892b1a32) (q (ReplayFast.packedGroup 6 0xcfc8f483c92c06581439e93630bc24bc4325956e8ac7158c1d2487d90fa38b618294449a53178486e48cb8a065072443c88729a9230646588d506722302463c8c71c59342e2bd8d28987b146c68545178a2e30f2811c5ad229d3d96228902299f3146467c46ad80863d921b9c3730d59489e335917e92170e2c4854d21a3b6489c69048cd8476585c466801f227a497c322939d2255497e1dd83568ec71e7c3b1521d83c6556a5acc65116b146feaac95f506161784ab3511b8bca172252dc5e7237d26264c4858914b526264c48597151528d60f18a348ec70cfc3b150d5867e14aa4bdc97b060e2c8a564ca69060a2b227dfcefb22650de691b92d124be4b4490e837921aa46f43398fbf020614d431e851127ae17c499b8113048a446c03f82669f7f4b4490e8379237a19cc9ba8317283e3efc02482e514794dd633990d50d3240241bc521da1aa040c4c34379a7521a3c339837921ab1a4486a925f25a1435690e867321aa46f290ed2d1243a4f5c9c1521d8c32040c8de921d0ce64dd486ad0d529b14dd64fe8ba30cea0a7c9ba937c93fb0c544fe53d78a6a1914321804922360374a8b404980fe038c02453a98ce625029c1c6730d2e25029bac7e31f0e1f943dc948514c6331a9b9d1bf27ae4d0e2f0957490a351141838850a5a34bec8de92d126830c5c14f866b258648cc6d4533fa05e1f943f1934d25f6520c1e452d1a6c646f4081921d25a14cde1728cf6a623067ca7a4a3d8cd60c5c51e941ea1ab14d432190d4a5a34b4481752eb862e27f2968c7e50fc61ee47c3934d26c64bec52083c8a58b081c16c4fbf846e54a4aa44cf78c8633da6d8c0e91ee530f61508db088eb30f4013864706c211d2489c10f028922364898fcd1f7e223295ec22d22152aae2868c4115554ade11e8d0488e70bfc239525f8a6a4cfc92f4b979d92084c7784af785fe2e5a530c32f2c45244e57b849714c10d3e6618913069e57aa8dec10305a52bde8de8af6a54f19b49a152939d5e3b4c1098efea253467ca754c418aa23ef4894492ba9f2062a46cc92b11b212546205233a33e51da90ec573222a0002875c5f32a7657bcadc8fbd0ad536166c2861b1af9075632481d51f0929ee43e8a7a996732cc18150dd8a2643aa6e7cdcf236135365e98c27075a300a681c5ad0c59167e022859e9a03178c1d6935699c327145d4c48d137d2e9e2f183ad07fa4d5a5abc5f9137356e4b02489d93722ea42c68ba688e72274239496f8b524372428c851093625ba505ca0b16ad32e61db95b10986190c34492329417282c5b0489d8936120444e496f891225ba646d26b07392b9689e8ae494eb0834632899890fb21f424d848110f121f643e848914e92e3e1078d4c941711dc5b349759a06282c501847713ed25c688d913a92af25d44b5847712e10c0e4ab8303171d1d7e335875e98f747cc1ef4c43991a310a538cce1197211dc680407794e231ec03b896a9ddf48747774f8b867e3e2a466d61700861f0a45cc8cd11714a3e5fb847b17cd28a630783f714512e76a0483d8972f2e5c23d848d17394936ad08c10a29f17cc2899460a1f743ec2f6914f0fed295e9268a56a4a3157c163503d916a40f44ab524f88220f827b4c35b08d938b645d9293118104ae0958d6a997f2cec1868b7c89bb137421c4cb5876a38b2596ccbf165a32d2661cbf7167e0c345c04cbf99864bac65f4f5ba7f23da47b183771eb53da61c083711ed10f561fe83d49a3b0c9c5934cb3a56e11ec4944c8d9a3a32346594cb7996e33027bfd4f717cd323619c833d1919347619d833d18f530de7bf8c3690a7214c68e524d8612255a81ec1a7181d214e429857d0b12344a679d03d19e53a6e3208647033e4a9a6dec6531b7933e61da85de999713d474d444b8bc6112a2c1cccb0b0633e42658cea8d3b183434e4c7d8912126c63e52298bca466a6c6c4250d55362671c8f19056a3b6a6b2cd6507120e3c7884d659ace0e046b24d8189563632437c86f07260e1c1c68d809b0b49349288d8898b7144c61ed341187a009a437c86f07120e046c8486f9b0a0e3c7b1486b98b621bc24b886a98b7127424c8a0a986f31cc61b83fd18b523de2f995ef251e54ea462c5f3245122e646288b907fa22fa466c8cd11ee0fec4644c65ab72154cabe4b2f965e3192466c3f908022332925c1251c5d4926924853d0a7e3cca924ced70a763b82918cf3f1e520f346ea51ebaa7655f42df51d38c02176a86ed09b0aa244a27bec55f0bb509467508dc904a23b2a635c38906fa3c82629cf1b1c760ad476e40ed8046007c0764c499892314c6268c5c965f31ac5974d89a49a36227bac6430c7e4b4277ecf7d1dfa171c7ba4c758bca1f2a35dd24f24911a7635d869c965f2cbc63a4cc987f2324a34eccd31a12134c34e46bb99921aec34e50299e663b8429f8f469f1b133c6d74f6f84160b52632cc6518e1376671f8e390c1638c2696c671021e34b25b6d0290ce92b9692f91fd18a201148fd9615010d2b5666f84891205238e24e848511c528a63dc948b298126c66a38ad490ab2f2419f8bda8953215424d849517b50b4e25482d3169121362f285ed16d90b4e2548f3709524f7c4d8884d09520b4c6ec84b5881e48ba169c4a9096a26c45148691109a2b941698dd99672124459e4ae589523e344d88a290002) (ReplayFast.packedGroup 6 0xa8caaa47038e0647f21e0d1f30781214e4298d208663144c1b083b5066130de323951c98670cf456b4b19876a48fa1bad42b06e92bc658c92ef15e12c9664b833f19892c5e200959c95bb30dc6838cc918e50c5e14f8317222521860f28860911b223424d8adc9593043c83f920f040e39b252ec64b26c92316af7909b118928a628f9278944b2c9455e4a07ac1238524edc66f225e0d7c0748e530ada081c63748f78c5e452a476c43521792366087835f20fe4d7c0cf85ee90fb08dc9a34877991a0f6243acf9507b521ae03f8db08c5b020c369458fa5a64ae21efc33d06762f0a168c5e514510a3e67c83b504ba0f7a144c44722c2113a04dc2d302ae0a2414780850136460c310827990c6191488b409b82ae0a3c0428247051218140b586730a3e1a3c18e862d082248e42c786250c5634448e6907d2b720b7c168885d1baa3c7476f8f09005209e404d462d82ae48bc1474413810a3444a068c3285a302146198d10851f0a2416986730a3e0a3c20884130ae621d4168441382ae0b4c144828f082619cc208861910ee18ac30f862d05c601ac6ba8f090ce60b8c28f81f11d72087c43594868c5b4a34209841113b623b41b286430c5a111c62548778512189414748758a2623da316c6452a664c62147c2d3051221d42b98a070be60a3c316487585121a5c30c867302ae0b4c144851f11b2297443e85bf0be64a3443b940d10e921f628f81f10ce60b7c0ab82d30c323ae44c08a25281a21f464c4a5d91b2055c1698289281a0a3c52e85f31a05297628f81f10ce60b7c1078063051e4eea46cc51f03e219cc16f815705a60a2430c89db11b216fc75c8981144a2974a068c9894bb07c475c8025251a083431095e52c5d289679f819f1e8613cc0c88e8491b3055c16982890c32276c28f81f11df6503446c81fe93b7144c2f988ed835e4cfa46cd3372a8a502c1078c3c90fb0ed41ec4875a8164adc9cf428982ae147c43e8289245e13f45988295162d0a260ab828910ea3bec52e4875851221f40ab8efb10ea4f5c9fc48758a3e0a24339815710fa3bec0f882e3281a0a5c27f869109924fe4849844708920f6432380630aca0e7c1d3926b0ae615440cf95330aae0a4c78790850fe62892144c29710fa19cc28f828905c623b420784b10b8621d44ed88d90922526478448eda7ea23b24c4c99b060a2622476c87d09fe4f7c144c87d11da103c4ed851f0ce6170c0ab829705be07c47848eb9036a3a14207811902d6222427b80671e8635d484c9025051123b643e82d30ce6147c34888ed251a33e465a86012b72170c7fd8ac891db055c43e88ed036a222430c940b2a65297628f887d081e29729fcc51f14bb12c424e84852126534c52e53f590fa06c40ab53df90fa1384a6d53d7889e060436953bb9e1e28429dcc239242d4ea60ae82faa71f0ed4013487d82ae4e3c43e93a503ae12a4849844f288a506c96a487da7524e3c849887ca75321dc9c7c1571df60b4c0ab938f010a4e2c14a9182a71f055c77d9340a7174ca49c1c48d26874e2c55b534195da1234a24533f91124ccc5744cb982c232e221cd4f308714cde1da8519292d4cce0ae80dd030934761ae8d1ca5db3e148004e2d9c5a29ea8f3cca31f012c5e8e68d11038a43e2574d28d0bb608f4013488981c62c5a43bc67310ee0c14444849509362ba28a7c3b713fd328e01293329933453caa447f5ac0656e475141578fea055c97d82d319461fd42bb83c88feb0b4c48b87f522664bec7fa8dc719320f2254fccf928164e7a3fac91705a62a7c97d87f527bd371e11d92890f8633e4041940b2c3a512a3fad3630ca219d43f586b122664bc411d8cf922ba1fd4308830b04fe444c6e382f8a2bb44cc2f085e72af20f2254fc68f22661a5c8ae8917153e4bec98282d3237e0c2c9b187f3099a4d228dfc23b19f2559c88982f90c42371a54fca9f0cea1f8c7c392fb26c62adc1698ab5237e2a528aec2d3122e44cc48e92faa24f0edc218908d0332449a8a7c23d28952a1e2648a86a1e708f49cf496787524ee24b2c5130bf2580c1af95b926dd25662f09578926f57d49a191d0923b0edc1ab903b0c8643ca48bc51f20ba245c18392ed122e0c1c169891d122e3e640eb8ac316524eec97d8ff51575247648b8f9903ae0b4c81787e527764bec3cf823b0a560cfc9cf947d25ed245e48b8f9903ae0b4c4ac8b2912a244cc7fa92fa922f192c7cc81d7122e00048178f8f0fca14143968abd126e4e043b180c9089e259a48bcf9903ae2ca448e85890b22245c4a891330e7a4bea48ecf9903ae2ca4325902f1f1e1f943f587e30c6e1e7c39686b11f0e14ac19f89250562032422783050a0224744b291890476445c39e8c550bc225a4185935905ea09fc0e3936a9f330de4066905d25f644cc7cc90b708f64bdc466914f09024c1a8a7d38f08f64bdc34b92f1269a14142f28fb5228a2a0a7dac4d310ad3e6697d9133229e3ed4983848d25ee10a44668f9926c6508c24b92772682065483f4f99a5f60a7c0839307091a4bdc8f385010852192c99f8f8f22ba3e649658cfb26e93ed697d9133229e041c99b8691269a4d8c32593e5067e3ed29bac88509362ada222c33f08894cde14f87c32226587494452d18a26543a8a7d14f20b9342e2f38d0aa29f0b4c89992fb251208ec466827f25ee))) (q (ReplayFast.packedGroup 6 0x1d4c35e90031ab20e5c7dc8ed722e638ba70ac11f228a424c70a524b9dae41d61cb8d589c2b3854347841ca0cb115476b4e15823613ac46f8edc999f047c8a28c37aa3e111a474d611094122f6ae68e54868341d4801411f823e03941e2843d023650ac76a9093088e22f41b68341072e356401888e9025e06740cd8e711dba53fc278800f0d6a1ae43a487830696055c25248e99ab200c408d8e2f1cda05240c9818d1dba395422b95cd0dca1bb43a48787199e0d2a1a0d42b1daa047c8499145117a0db4223864301ca0f1421e811b1dae0c844748e2f1cda116461b8edd1a661d1c3be8341199f055c2504c378822064c27581490d1a1a249b7839b1dbe451c50748e9823604bc472ce71122a15b245ec3631dae0dc4445cbb10bef116422a8e2f0adb067476e411f823e39c408d8ed5088e451431f86430c8e10a405d8c37022e38bc44585f71ab200fc1cd839714763b7c33d8ed70ada11644728ccf11d117de1b683c5087a00c400786b30d6a1b8c3a48e1506863b5c00a8323072a51348328ed90bee115c9cb85d51dba580c275488b823647845008ed724aa22f208fd093031e38bc08d8193031a3b7472a84572b9a1b940db888b0de205ac17f814e8237046c738811f2495090e123824d04aa3b2c1218ea0a88f1fa4738411f823639c408f87e91bed047e08d8e71023e51060c78e2ea497063c9258d58a87f063472a543d83263b7208dc119025a3564a1e8e2f0236403c6fb46c7879a1b1aa1ed43d025237daa1ec12d28431b9c6ac424f879a093c853541d816238ba539c45914e5506e4f28e54a0df13d4096906f001d101e1f48406a73707149cd541187023b52a06c3891da950260cc8e54a80f13c476e53fd933208221d8c505010a0f841fb83b0a7ab09bc30852e582c208ec97253b9820e1fca900d14f03a515a62ff8568963307c414b8eac834f069c457494ba7aa53b49dc920116624aac05b8b19010a4ff46b1961b247e47cc179894aa7fb34449ea8294a77318f429a93d529da480459892ab016e2c640428d632c3648fc4a5920102b24aaa900d20127fa2c640d8850d29c603740c993d501c248bc861841f0cee0e549ca85f096332c64286930f1ac64ee401353fd810a3912900c1af27aa48fc90083c3032653cc9fe5201a47e008c00f832d2402391a9fecd6327494f5634993d4a5cb277497253f9a5a61884315940d250d4fd61728c36a7bf444c11d864523a5339632b84cd29ad2a8e672953e8ef714a43bd8aa2a7af542404d9036a77b196c3298b78a77725e41838b20a75711541b88feb0eb21e0c25153658d8a0c1487740c78c8619140635347957215d455f533f803a573a203c607080d4cde37b86f10df2402c05895cd02a2114498cc4a709d54bf62558792a5af0c2403d52d181d23e12962c0011f112a3e3308a8e9957040c6555259884e134c868510b99460eea7e8c657056e53a47e850eb85a6508488550dd9946497a7c9c00125f93d46000948c9d9f06bc8994d7b8c8e18fc9624a4f982e271c1418a4e8b6316c42d9953e95c732fc5714d6383da07ac013495f85ba1994172495792be255a6adcd7b1ab6089410e8ece9ab7358c10d8d5a9bbb0bfc5c94da1a276143c28683bc99e709b4109925894db19c46ee4a199d7a3b44771460983763684109960c8a7b182429e821b143128a60c58187016e56d24c6ca292c5e2ae40ef8a4e834f25440d38c08918b29b49de8aea8ae315c4227476d957a078c4e545718ae20b4c3398447085a039407482e5186e081c68245718a2654ec2b8866f118a08f414f8649058e3e144c6876d082250324c6c8c50a2615c434b93fd1ea123162b895ef282226343378513118a4b5c163876c918b111c33785f308524374462498d8be657bca9d83b5131a43747c990eb0b5a33ca875d11d25a14376289918b21b92636af783b50a2617cc4c68e1d21bb21aca1f4cf38c7e10a486e45718a2617ccaf7953b2b72026c8a28fbd25ce15c23b6c5ad0eda19bc875437f99e60dfc66f424383e21a5c12192efa51a4ade2d990c28487074c121528d8d2654fa93cd12b0c8a0d5a147c1eb051e40546db4a9f8a1a08ec9878a9ea43315ec281854688cb119422f8fa8a2c3144c2ed825903e1452e3f287e30f163e1c49b50bd8aa20da2720d19f23a5377e34b84189a730f8c1e387de9a671b8c3a9845d07e2539c9374cf386fe33ca439ce4110e534c66ef8d31023e04a469c4d319bbe34c4699508d97c60a0c5234e41850622ca6e2ce411b89409690c89d09ff72704729d3ab17e5389e8f983ba912737ac6a5811d1c4d0fd61fa83f31e5d22064498880986f18fc61b4dc19dae0fc476e4db1820e3e226bac4eb0bf62cbc6248f449a43585468bccc9088d33de31e8cf69a0f08dc28b4d03800639440018dc11bcd25060f689409993190c9878f84998b4ba41ed4c3d8ce230f2476c2a311d9296e2bf8a5a996b14348e94c8d8b6a2eaa367c5e70d9d2016266880498e7179c68b4a35941e16ec756495d852e25742e18eac94630ea454448d9941e23644ae496782c20bec4b3908c933f401c5ce45ef8bde11c24c6c66f2a763e4cacb43b187624d5a48cd407146107960f28a35131907960f081e5133d21c67ef951c90c3199448c82ce90bf218442f81e310e11f462ba87d123092c5e2c58b16987b) (q (ReplayFast.packedGroup 6 0x430c93d855b184206642bd8e5502de25e2101c411217e0ef2015cdc9040200ac10186250839080e097836d0236400c35a86c1012e3b5401b83c525ae1f2201ac6050c52186c7668ee104e2406a015c12f1b92080476a8035052200ac097836d023608040028009040610446d092d2852302dc72a812f06da046c80186b30dc602d471795cd08a2008c76f875300a608040028ed510ba48ec14884111b42188c1de8ee122c23b0c9358ed6852304bc1b6811b04020024101c41d078a1f241238d2e806b014c0048035257248ea01ac2011daa04bc00492b900573b7c1b68dc90236400c35a86c11d42148c01583c508221f2401a824705223b32015c41d1f32181401540059daa00143738d59006204bc1b682030626372426b800f061e060473844d78626372400286e71ab23b5476c83230d661ae43a286fb033a063c0ca8edd1ce2395484c874302d60f1442d4341816a58ea189c2031dbe002400286e7025e356476a8ed906460db408d8f49012e0f2c0b5922d0a463a840238f9f1ce205bc127c1951ca9080e00286e71ab23b64100812f06da046c1ca8ed7040637241a084550ad9080e76a80050dce3564101816b030239c447c856c8407010c0049063000b3b6476a8201025e0db408d8e2f000a0e541cd8ed71ab2116401883250eb21d747d586bd2b9a003c72a80ed831a39c2002ced91daa04bc1b68edf000a010c01f80471b923564750923b0a4648aa002ce2f040204bc004800508a2115c22c8edd1dae0e5c10180ed03260522076c0ed0be23e8c1b542039ab23b6476a8009023605ac7a48dc9030205fc0a485f11f4e51c433d40059c5e3b6476a8201025e0db408d8203072e3b5c19287550eb21b047d595cd1caa00140b5817b02fe39c46e4803701324982002c11b025e0db410083971dae0c943ac8fab2b9a395476a8009187604ec738901301fa0acc002824f078a0f2c8728dc8849f04bc1b683250eb21e0c3aa87491daa0c8c08d834502ae128c0cc9406840738bc76c8ed5025e0db4004811b1ab200c4127830f0d661b8cae68202861f356408d805d2006217491d901d1b91093e76a8031025e0db408d816b1e9237240c0817f1ce23954634800e84033b5476d812f06da046c4458edd09de0f9c1898e71040238bc3738d59120223e435e816b0eea121c3ef4201814e0f9c277811b08ae135c100824f1caa02c487687270dda05ac3ba84870809093e08d824f090e10140cb87711f423b4c805830f0201093e0b5817f049e372226bc0a702361e543cc87730dfa101444081aa862750fc4458edd1db6063c717845707ce13bc097836d0012046c87687210dda3eac76b87870f321ae425184d71202129c2558d591db204ec1cc8fbb11c23b7c9e790c30625222e1d7914711163b6c27a80a7248d222e76d88bf090e04bc4458d5909ea029c1b6800902361be437b86fd2032402c36087752b0e10142068ed707d218141cc8ee11dbe183476681990522395412395cd21b611446e485592c7522fe76d84f50012046c0b589350df21bdc80586c1214e37240bf8e55266e5734346928a91173b6c053812f06da00c4837488182d6121a390cda30125121e1e283cd10b63722097c009267a00240978881090e1c840c99504910304bc3398ed502361144349841f1db60e043908d5912021ae43c184a309ea0ebe0c98e70825f19cc76e83af0d2604bc3f6c7211ab104be76e812f09de107c76d412f82363b742288ed500620e243f68e71117e128c097877d1c5e1b8c44547ed89e245b400743af8d1a19cc76a87ed1ce21a4c1d747ed9f5e063c6ac8e2f0712115c5d843af9daa046c27893ab1dae426c76c832307da1fb46ac80310712027c02c8c490d66129c3a28f59075e3b6c1e284188fdb00242438ed502623e547178edb08ae0e045d84203a5e6395208fc45106c500263f68d59023e3b6c10180091dae504421e8ed51f72046c48086bd0eea1ae43c1849f1a72114470a47ed84061c82004c11f1db622040044471831e39c2004c7ed0852114408f8edb06ee0d341018e2f08da11c426486710cd200246ac8faf1ce213d40aa8acb18ba2d44187829b1fa1002608d800914e63eac738888bab9a50fa440cfb90fda114408f8edb06ee080c21e811b117e127c0988783001235623f6c11f1db60ddc4458203823e3b6c10190931daa45144408ed70bee1fb2440c11b0732356448086bd0eea3ee469c8ed924d63ef42a883c51dc20fa43ef47ed9daa080c1b6811f1db610f408d88811dae0e646ac89010fda1ae2440ced506da047c76d843d0236024c3ac87ed8f063ee424f469dab9a38ba1aec093006e0f345034203a126047c1ce820325ce19ea101c88101be039c51d888101ca3b7c08f8edb1daa0e9c8a2813b1ce213d4464835d202a245c223863f07b23eec3f68ea304060f84275920d203a3b7434e8ecc922f43947de8dcd191632140838916919349ac5078ed9210e0f1c4f18c871915220608f88811191451e0ce8e2e91933b6c08d8ed5228a0e747de8ed9078e23247dcc4f509de50f473848819dbe047c08d84472126451ca0a863f1daa0e9c33d8f4f245e22048448ea09103148c47988809c2b426c76c4ccf92020f1c19192250d69047e08f84191daa333c76c8323023e10f408d836d1c2a039442d8dc9006e0f2c1a187470ea2) (ReplayFast.packedGroup 6 0x3b5c76a8009000a13b408d8e7109fe053c6ac8149025e1ae43c1849f087a03ba0a7c03f220104be018800e81eb3b5400284ed02360dc4097843d029e38bc22c95c30efa1b8c07a414f825e10f476a832106e2046c0c788e4825f00240978dc9029e0d04717414f829e001476a8371069a046c22c81531762103c76d839f0e42403c72a813b033213fa0a9c0f7069a1c34002412f829e3b541b8834d000a04bc76d840f02a638bc22c870d1761053e004885b1b9204bc76d834d000a13b408d81531c5e11640a78dc109f239c4a0490951ed5054e76a83710012046c94e8d5920061acc3a98feb0ad9053e0048ed506e20014276811b08b242d43ac8fab0f0657342518e551f3202dc95c412f9daa0dc4004800509da0f94243809d00f610146ac87710dce4064ac38e2e811f02d471780b71caa02ec05c80ab000a13b408d811f01fa402c7d586f90d723dac7388faf1ab2400c1c9808b8aaa3b7a03dc009000a13b408d84871202417c3ef4009800a00246e4808f0d2e046c76a808b1db60604738817f1caa13b40b580a703561be437e877520321bd41c084ff0d2201ec0978ed70bee024a097c12f1f7a10141e38ed880f7046c76a808b1db600246e481811ce205fc72a800509da05ac05381ab0df21adc4808d590dee1bc425395c700f504be1f483e31dc23b640cf9581274e3b4c76585c52171023e08d8ed501163b6c0048dc9030239c40bf8e55000a13b40b580a703561bf43ba86f70de21bd41e2869709fe0f641c082750d22101476b83e91dc2067cac08ed31d9642e417685c502a6129c7dd408b9daa00246e481811ce200140b584ed0236022c6ac8031013e06ac37c86b707120162045c0091b9205fc72a804302d60014045839700ca04c4717926d016213b41eb8ed909ee3b74255845707da1e4a045ced5001237240bf8e550086001476b837101160f5c2078ed900ca13dc0988edd098611b422a8c4681173b541908051001237240c08e7102fe3954037804302d60014045808f04be461c27b8ea11d963b7401d81bd1fd61d5434f86e72839023e276811b1d9a02940d586f920323fac047400980123b5203dc6e71c5d00ae77082711d99002600480970132511c6ac4009801238bc01594211caa0014276811b0712400c35c86fb1ed611c2015c0091c5e05ac002817b1ce200ac76b837100f60f3476d86e71ab223e4047c4f71db901ee01b811b00fa5082015c17b1ce200dc0b5800509da046c01583c5216500ae0bd8e71006e05ac00284ed023642cc1e683cb1db6023c76c4009806e05ac00284ed02360024228845908ae3b5c76e802b02f639c40d586f70d8201ec1e283cb23e23b62015ce55000a00dc0b584ed023600ac03d86bf0d8a1bbc37d814f035639c40da92ba805700dc0b583cd07963b6c76c8e7509f2426c6ac8e7106da55ca004c005006e05ac08d802b0eb21b1400490a700f63b5c76d83c507963b647de84a7011e102c72a408f82d600148f8817b1dba39c434b88f920ea106a015c16b000a13b408d8fab0df657340d58e5502f639c2004c32106e200dc276811b2b0e3fac1aa8351064a3b6c76e853907e63b6427c8ee11ce2437c12382491d9a09344278eca800b046c097836d04023b54002802b02d600241e283d71b9200dc03e8d59072e1b9c76b8e2f08b2023c03d86c30d7e402c07acd332b9a502476e408f825e080408d836d005605ac00483c5000a0f5c6e48ed5006e01f46ac83971dae1b9c7178459011e02649038e710eb205ec7d588bc80fb400c04b90c6801300ac0b58201025e0db408d841d00fa3724004839b0c52356476682430fad00261008005083a01f46e4802b025e00240b78e7102f61fa420e86930c5639541b6811b1ab20e8c42e90031f7a25d4359845101ea119c371869c82df3b540978201000a00ac20e807d02ee3b5c19080511b92026476f803700da05ac1b6811b07461a4c3738e2f08b205bc23681991caa02c4ae6915f20d61b9437686f10d821d74ae3807922b2129c1178ee1077e1754765416f80121b9c7178ed708b200fc76a832100a201f46e48099006e01b4015812f06da046c2f8897501ba05bc128906b016239540cc820284a306e40ec897103e63a820bbc1a302d60e5c6ac88f91dba47c40c3416f88c22bc203ec605005608040028ed5025e57cc0c0817f048e39c4312862b1caa3b7c30f8ecd00de3b84052827105160dcc925402b800a080401583d710b500ae10080051daa04bc1b68dc9005635641cd83970dce3b7c76b8e2f08b2403c09d8e71013205bc750852300fa104480486931f3205dc4bc407d9d42148c1908dc9006e10741e283450e8e1d2c3a986c322b20d5403e8ee10a7217f4128416f80563564004900f025e08041cb8ed70dce38bc22c839b1dbe00fc0b782911382327c1898ce70b1a160466e91c114e10c4e691867b0c7a14bc5f7857b17d90a46ad392210a5e236450792c91eea4eb20b7c12f040200ac6ac83971dae00243738e2f08b23b54190839b1dbe0db408d86050d2605bc4ba846d03323954ae686eb0dda1aa43ae91591dc2067c3118ed31d9a1f74738813b036d05be0158d590dce38bc3f48e711b9202640978201072e0db40b782039dae046c76e8d3309e242420b7c02b1ab21fa47388201025e0e6c349839700123b7c6e480050406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240b5808f064e015c0608e5501ea3b740028df7015e00cc6e4811b202e1b5c37186ef1fe2054471784a707760f5c76d88f5024d00260198dc900ae00f407a8edd018239540028df7023602241eb844f1db63b541c084ef0886024424f84a508a2115c33980091c5e255c0c7816d1ce102460028df7015e046c3bf877d1fde1b8c80b8ff102da053a047c0331b92015c01e80f51dba00146fb8ed708aa023c04483c507ae3b6c76a80932c1223c2047c0f51dba3b5c0028df701823954057811b02d6023a02bc0f51dba030472a80331b920ea46ac805701da028476d8ecd07ae02442cf8ed706fa05dc0b580b482ef11540028df702363e6476a844311d23faa0a7ce2f024f409c73840f5800a37dc0608e5501ea05b41d740f59daa0ebc0028df70182395405788f501ea3b6a060c0c103323b72060c0c11db600cc6e480051bee046c2778127029e05f473880a703561be48058ff1032a38ba0a7c127006637241d480c11db603b401e84ef099200146fb8ed5089e110c4b084ff0d2a1a5c0c7896b12d2243c717859702a63b7c83b8ed6824f05ac76a80051bee110c22792f681db35640518056818300cc6e483a907ae066476e80c102d643946ac8057013e03b2060c0c1097a00cc6e481991dba0f5ca88818d21ca39c46ac88f91da903060198dc903323b741eb80051bee046cabf8fbd077605f476a8ed7063e39c42218371122900ce0608e7100663b74a0480c11ce200cc76e80051bee05d400a80f5833a03d2060c3a9024e0304a1e4127800a37dc08d816f064e3b54221814f072e3e5c09384511c5e063472a925d20d257320a7c16f1daa01d40028df71db600541e681731caa063c717814f1dba0f848f8414f88ae053a0b7ced5031e38bc76b80051bee50f40a9cff11f5a3faa093c13500d500ce1d480c1000a37dc019811b013205d427890b3002a06ac1e286f91daa40647f58ed7072e49ca060cd59012e015a048c0051bee0f5cb1a8fbd227a02441ca83971daa3b7c8618d5908860284766859f1d42354429189ee81230f5c6ef960e80af3b640028df71ab200b408d80571db60e3c27783e700b21acc35e87530dc61dd47f884051c5e0f1476a8feb1dae3ef4253807d800a37dc0c78195283639c202bc0051bee3564016811b00ae01f420c836d00b21acc3a986e31fe238bc0028df702363b542218feb1dae3ef489e818f1ce2052c27888d280fb00146fb802d023601f202bc0051bee3564016811b00ae01f61e283d71b923b541c4817900f9015e27684c9000a37dc6ac802d0236054c02b86b30d721d4c37187831fe238bc76a838908863fac24f84a51dae11447de83270122129c76f8107032a39542608127018206cc73841539ab213b40028df7005a046c76a844f0712110c02c86b30d721d4c3c18feb093e129476b8451274e0c9c1b18091082a3b7c86185970ab9005676d8ed507023b6c76a811b000a37dc85386c30db602742219017002a1b1a0a7c0051bee046ca9186e5031a1b049348e7081af00146fb80ad02ea00cc08d95610dca3eac7f7936501ad03d60028df701ea356404f811f8db23b5207ac0051c5e37dc057811b1daa405c36b86e32bd2573476b84511ce902e605281a8816b00146fb80af0236023e76a8feb2912405a045c90120be34e2004c0051bee3b5476d808b1c5e02b40048e7109fe23d403dc16d281100260458e2f000a37dc76a84430236064c0d98edd08ae233a002c00500f638bc004808b831e067427f400981ea3b5c76a80090116023c84984470c7e191c2168fc7140202446ac836d00620c3a047c07b1c5e02d476a8009253a35641c48152811703d476b807b1c5e02d476a8009000a13b408d86b90f06022c04783631f6211448498463253a35641c484a301723b7c08380011f02055c861923b13ad02e676a800900f638bc00280f51dae0d8c849929d1ab20e241b280b50a964ae434b80ef021e14d4258408f81ea3b5c0048329088e42fa045c009000a103c42d8dc90d721bec03d8e2f09da046c27e8e711ed6093a03dc0f51dae3b54004800509da046c0a78023017202ec05b8e550116023c6ac803100f63b6c0b7830f0d661ae437186fb2b9a43b408f8edd081e13e442d8e711ed637220b7c3950aa901ee0478d59029e02dc72a80f51dae3b5408d807b12020fa43598ee10dc6156422895cc811f053c04580b71caa008c01080f51dae3b54004811b201e04ec738816f1db6121c053808f07323b7c0bb855906d63b8429c84d90c0e101c75087710076148c805874b0f620d2cae6847b0b3905de0a7816f000a403c09d8e711db6029c05b8e5509da046c22890732b99023e07a8ed7000a002405b80b90046006c010808f06ca0d8c6e48c5b2a82216c7dd83d882df00140a780bb004603dc07a8ed7072e3e5c7d884f708dd022e05d80b9004603d476b8ed506da0e1c045414f9daa053c1b683890fd9053e07b80f51dae0024002814f1caa05bc0bb8d59007e03cc84984470c7e191c21686951f8e3b6c34b836b140247041cc82951dbe481476641779ce23b54004800509da046c029812f02921ae437d8f6b211e37220b7c00502de13ec76e416f829e395400284ed0236115c87686ed1f561e1c35c849f087a054c3f48d5882a7002408d90032c7637220a7c18d03323b7422b80f701ea) (ReplayFast.packedGroup 6 0x2e0058015022a004a00ad5a705ba002c297810d1f49004e7d2852e80170d6c331846708be14dc232800b033e066400980471f0250e406e92fa8027064c0a18041001256f2005c5370d2a430c00581ed130d002e34995a70d2a002c0098f4f12963e0cb1540138a6e0d6c297846508ce0022005c53708ca07ba004c199018e009a002ced5002a0db40028df700563564016801300123b6408d8443199e3b6c1ca800b0d6a0174869885c801700146fb8443023600ac6ac80091db20c8c0098015005a0db46678edb072a3b7c4858ea1001639c43a48fef06860f141e58dc9274605ac0be8093202d00560158d591daa0e2400a811b000a44bc6fb8ed5088622ec0159654802b002c7388017002a50f200bced500560e246ac401580663b6c0028df70056356408d801500123b6400b8ed50646002c73886b30e8a1d0ca1f40178066005c76d403380123b6476a802b1ab2046c1c2890101161acc35a84ed0e8a023c6a39297189a3b72015c02b1db6004c0048ed9000a37dc08d8ed500720c8c1c083c708860d0c3a3874d0e8a1e0c39f85c500660e6476f80011f721292019c0051bee3b540048ed900563b6c1e38443070200cc6628c3080670014227402b801639c4a208ed500260e5c015907d1d4202440028df7015a013422180091db20c8c01c800b1ce201cc08d83cb00960d2401a86a70d3e1a9435486e50dba3fc406d8edd03c600ca01ac0091db20c8c1e580051bee110c01c804b069202b40058e71023607740ed80db0dae1b7c37186a91fe200d47cd8edc809700146fb80ad009a110c0048ed9064600e40058e7100e6046c3a787470e9a1aa4371869b0dba3fc406d8edd03b200ce01a8f9a805700146fb8ed50886002476c83230072004c1cb800b1ce23b7c1c392e91b920f2c1a187470dc63fc4a1e4015a86202848698ecc8027002c0b78e70801b0bc4122400b9daa004c00680151b92002c76d84f300123b6408d808b12a9004e005800d1db613cc05380091db20fb40028df706da3b5401c8323078e10143b8874b21e1003e1e59262801b3b540048ed9000a37dc005800f1caa00ac03983ed001a012c6ac8195002500ae0048ed900e63b5400583ed001a012c6ac80051bee110c191811b06da0e5c48a8ed6802f0f14939400f815e05b42558a050de63f6a006c00b001e11440068d59002e00acaef8ed6805711540054017872e4192006c00b001a00ac1b680051bee3fc400b8e2e8057014c015401780123b640ca959100f9003e046800f1ab2005c015cd591daa068c0028df70236052c2218389089e22ea00bc0051bee3b5401c800b02360db402c86b90f0613c48b1400f80123b6476a8323001600146fb811b001e0db41cb920b1dad003e0078e2f000a37dc00b80af049d005e0078e2f00663b3400b8ee104fa00aa00bc0091db2002c1f680051bee005c0ca84ed1caa05b497e403384de00ae0cd8ed2801f3b540028df7001655840068d5901ae372497480051bee02b40048ed907da046c1b6839700663b5a006cfab0d72402c37c808d000a37dc76a80390236016482a836d1dbe003420f84ed03590036314861b0055002e76a81a31dba002476c800b07d63b5c1f78ee1001a00146fb80511ab200b400786b50e92110c191834307562794a0440519dba002476c800b07d63b5c1f18edb072e3b540ce8013800a37dc22181a300123b6408d8e2f028a02b48ff80ed1b910036002836d281a356476a83871dbe42f494a8467003e0514032400b9daa0034770800b281a35641b68edd06e20e1c76b8edf018242f46e4845108ce035c717400b9dba00146fb800b1ab2027c0cc8e5502da047a005c0b51da63b740048ed9000a37dc03d800b002609bc8298ecd03ea06647508e55015e05b4028905b1dbe3b542918323140a0d1c3a886e080a300146fb8edd033239540b680af1db623d476a400b9dba002476c80051bee01340058e2f00a23b6c76a8443078e0362028c0511dae01347178467000a37dc1cb83631daa47f4221883480f73b740d180051bee046c0538099014a3b6c6e48ecd254206640ce8edf219e051475085371daa148c227844311a9004e76e800d1dc200146fb807b00123b6403986cb0d821e6c37a80f51b921a8c3a5811b017224d47668edb25423b7c0098ed481eb00146fb811b02ea005487780b9048e0924766400d9daa02d4769827d00123b6403980051bee046c221804b1ab20034026800b00a238bc76b80ed1b92030406c83c71db6113c1cb883481b3002476c8323000a37dc01c811b06861d3436e80d902da093a076c3cb215500360048ed900e602d4769827d009635640028df7001a03046e480990796582c36540c186da4ba2006c0091db201cc05a8ed304fa012c6ac80051bee110c00680a70132029476d8dc91d9a4a8476f80130e8e1d4c7618ed7072e41f47508537089e58c2009c0091db20c8c0028df7088600e41a383430a460f142cf8ea0801b002476c807304fa012c6ac8323000a37dc221803902361a8c36590ff0db61d2c38c86f506860f141e58dc9007a4394af6816b048e02e480b8ecd0026461c0068eca8097012c1c4809f1fc604ba05ac19f1db9024e0578e5481234ba46e44015800a37dc0ba8014811f1d8494b84a71a8e13aa02bc4a7078500ce937845d0dda1d7485a40099daa)) (q (ReplayFast.packedGroup 6 0x1a5c978436f86de0e8c8408ab3074711ec97b836f87460dcc34b816f00022aa48ef836f251d0e8e348837286fb0c144c2437383fe05dc1694087a8562b940739145010d092e0ef8a76838310bc2168d63228505de0b78987089e039497d8177046e4e620bbd2e325f505be0e094db06e600040b78d21088e191c0bb848926d105de4428305110621e443d964f09b640ba0b7c16f03822b541b982d304ae2fb451f848902ed07060b794db0d2219cc479944522860c1453d81eb03da31ba0b7c16f116212245f8416f82de092c12394db0746141416982b300020df4325902f0bca1f943f192c50f724fcc0e095d6849705bc1d183af04960df21d7c00106e6536c1d1816f075e28ac244887b2976220a1d7c30514921224327887b1106593c33a83aba8fa136a0b7c6910ce638b41d594450ce60b4c0b7847287570e8c282837300024be4325902f0bca4c6c9f287e50fd6214446f87b90d6203042e48c7c87471414a6d800107464b541d585710d1e4be45d1902f1f261f8c9f982ab28890eae42883a38a0a536c0008697238e19d47c787e327e60aac55f437d916e12245fb4373a28a536a1b7d42d205d0d9e65b8cad2b050d761418a5286ab490c6b840c782c2031a1a8cabd000246c21a5d52f19450d2667c819728950d1e5729143008e0a221a2c1070ce90d0e3d49218868322140f1886486632f8c4df858d205e1f943f1879f0f163e1c558932925ee46b497285010c6a24dc5ec43278932124c5ed43258aca3c3c4324323884e134caf893530fee1e7c3c58e0f14350c7e1838990835b1a540d6417582ea0ef205ad14f016900ae1b7835c8037006c01543138aa64ff2187c5c51ea10c26214833085db15fc8c742d5a082328a160c2b3013504263268108857b19b423a429195563a8a145c2bd246509d628c8d1c84e3140c19f8fec84af041c8174251854a4daa127c3d116cd093628491ae84931ac43b487a32bc20cec2809372848b0a7ca554243852a0992117cf81225d02de05b8102840b103ca0c83e084070a0c4e8420190e621920fad2990ad1077650f802d1441076e2c681e30a5646d415841d985761cdc3ce41b394361e7c3e6879d1f0e179c984856f26a61c7430841ad8d1a49320d5c5e70afa50d20d4c2e51edd068e99c892482fb111c2278647085a43cc80a413b961a2c0409d8ae082f30f147cc4177853e136c4774175802a0f0a0b7c2e51b5105462c585e7119651bc307400b8b6a002a0a7c5a9218504ee8d58abc825f11b4acf85512599049e18a82d2823f18fc323887082370a7c96141098ca6196467540ffaa6e3ada07ecf0b1d76087c6bb40f5a60235aa076d2491a4d005634b8015240244ca06dc31527cd03661b38a15151a077c591406590be019200ac9ff0d2e036425d83b70d26036c3108627033e54cc272920905f21ed416f95b905a649ac00a800481b7036c1d980d909761a4c0758fc1004e020c9f483e10822139462540eb84d2098c0418237004d036e06c82a72a65036648e832f07b212fc34b843122321a4c2088c4a81af05842f2897d298208b41d480c798c60bea060c5e5076102de286835703d607b4b0c83b9004d02d61698315248902ae212914a81472af400093e4810f021c628409f9296467204cc043016e05fc075409383f60012048c64d16da1512046cb7716de178c5b9402d805a287a03ec07f04c901ee6bb82191e150156ab68d7680a30a5c0f8919d131a0234182808f1d4a0b9414b81f1131a467404693d100a24f34182808f12ba28d47538119060a023c02a85070a4e1e9c3cf87150e461f3430b8a11044e08ac0df82570612432a02ac1191d4a0b7c1598ead00fa18bc32785270f4e1e7c38a87cd26b2185c2f0807b00a901f608c8ea505be0acc75686751b4e45c43f585e100fa01ec38980559a9e08ac1cc80610272265402a9210811f0a0c4c8408da7a202340478a27149a237458484811f9a2922047c08d27a2263450881f1052e0b94752887309362932046c98d233a4f349e88a27011a5124319869108864bfc52c408d83e24f448ce93cd131a28447df829705ca3a944398a27091218cc8628e52811726540f08a2a80fb19d43f2879f02323a94756852b1f1e0b7c28382b300f6353c1cc81391d521164714407b8a720fa4051905712023aa435985571ffe081474f406590fe223c0ef886c80a326249e84015802a3082025c115009619c4a9682d4809747047ef85368027004c29b40359d2e3a42009c013008228ea019c64d277900ae01092c6802b563c81440139da21c2c005851f06da430c00a8c3d2112046408482d31842004c89d92211f4a0e5c0c98145016e03743028ed1187a02ac228802b0066012c01a819f0d1e268ca848f188097067c34789a32a1239ea01ac0a709ea128c3c2877d0f021ecc37187710b4610340fd83c5127203fc9d182c080673cfc71e80331d09004e8448109086a004c33484e908dd004e0058ed10e16005461e90c305a6308484481090046008467d8119015611441b685fb1a3e56f49108f471e5638fc1cb80131e82110c703813b1d0e00ce27a88d101f900b62f385e5142d005621a802300423b4402080150ce2044c77289d5033e0b6200bd3b9270d005600582de802733042c089f68017002c00992210a5d004ead380130272422429b40138746) (q (ReplayFast.packedGroup 6 0x5a6602868d1805054e6028a4b060a0136346804c812b1a442aa404d961a0134246848115ce424c57a4077880e5522026c691156d007ea4a8a4a801f01ac033803f1e5238140268f43001e3cc4190811908860dc40a989151c7a04d4742400f809a3d0c033803f005241f403592e9003e3ca470284430232375400781351c7a3fc43728fef24ba0634731400f9e5238142218dd51d0a05a4278926321be003c1e2923102f2091c79c8fbd1dda44f403b401f80ce00fc00f806b06c606bc0868144809b019c01f801f00d64ba404a804d06663cc41b18467035e0512199d07d00ce00fc7028f291d72110c1b8844f13762b1c0f18537176d0256702819302d101360368067007e3814794907d1d7200a400f801d00d604642e68f3106c6119c1b28cfb1c7a48f404a804d015a110c80b8963000a256c36b81bb06661a6a2e6c06b00ce0074794803f1c0a4e64aed45c996c2024c501456b9e8614fc79742c38d260b0c2e48be285871a4c34686650b9a0d7c2d78fa3058642a42b545cd8d262f8c34684310016148c2e18b7f0992448497b45c98d1a10c4005907f23ae13242e1cbdd17ce36bc5ef41d9a50a07ec0ec45a382ba23b22ced13f2695165e2bd93b28af3252c8e693f9242d15b62c0945484af50dc3d587af0f721fec53140738b063ba46104071832a0ec2037c23b196901b640592df0b3a168c2bc882f00da01cc03882570fca1f8c3dc8f8700de20cc2e6882d0b2e55ac1858db1261215b2037c2570fca1ee43c585a30af220bc036806f00e6165c14f8317283e4a7c41690eb046e208c886882b220a20a440e8cc922b5095e03685a3020e095c33a88330c9e207c3489093104a123440e45a390164b7c03682d30b4620a42e183071001170e56f92e08b4701b4407865105a615e4417806f00e6055c2c486750fca1e2c2cb92e510464414259881d084e424c40f45798d2e20942bc88010b8601b42d187ff091a05bc7e6881c8b8720942bc880100da170c414855509f2202440582ff10260a7c34792e5222620cc411830b099a4ee22e1c80b0af2200417f881315be4b7a2d1c49b00db01b42cec8010af30c1c405456d92b220aa036c8310d2a01b220cc0d117b501b603692df10150a36330932082b756541eb85b7083101b62cb856d02b60a3491f806f00da01c40ac8dbb2556062411d81af078654e49c6428d8af2056c146815b0ada16741df87c315be559c8f690dc8b3b056c2ce457982b615e42cec1591b7d15e62b6815b077e1f0c22e8adf21f115b60ad859702c2061c0c993148abf099c8b48f728ab7061c0c9929a82b71a340ad455984760c6417c415b8d2602142ac882f0ab6056c412807300da15b43b285788ab701bc0398847108a20f42ad910f21261d94998883e82b7056c2ac882f010a209403780710abe49e411d95951cae0be40c8819f1c9a13cc72c455f80e6157c41c863110751566412882f010a15642cbc81305fe202a2acd2e5103220b42ac883282b7056c349868d010a01cc0368159104a15b43b2882f0af3442440c456d90461e240378073223e20322afc06f00e601b488485590eca54ac421455d8abe0d5a2adc06f00e601b4424884510824424888903e8ab301cc0368071224a44222aac15705a6026c198854b09f2293427c8253092e290a2a5c4470a8f10bc215842d08ba21ac01343319952094e129833103fd148e17f8ab086630cc40ab848109123bec455436785fe2aca198c25303fe094c0ab8efb114e126c5f54253a126094c1988c11091a2f9a198c2d309f20d9c5ed8a4706620d9c32582d320462f7c2818ab1210633821b3c36705a60cfc8f48523091a30248118c0c8a471624246902f0fca1d8c55b436781362f24849852281574b945e384cd01561914a14425381360b4c4b2909304a62154b31425385a6094c84989650a8e519c17f868f091a0b4c28f867316aa2f8c1b38b7f17be0ff45948d5722e1151e849809b0a4712345e1425385a62594129809b09f2299454291e9067e14668498bda84a7123412944f989f214642918fcd060a4dd2295c5910b122732291c305284e2ada28cc247268113ee1ec83e101024e3a27cc2472265135e22e81f28977195c63a44a395c632fc5ca449f85a64e22243ceef112511d6711826288e733fc0fd8b6488e33e1c3db8683112a34aa237d04d04d111969b3846182ae033222ec0250a3608e41514435804e502ca86441587d6009a206cc27185e35349e343bb8326061a151c3bb0bbd06a60f28a8a8227044c15180210ce206a2180c2b106020344b27440b92964bea203c87d03a5101632394cc87e752c47b28cea87df070c8ca43ed87da15ec2c088fe87db23f42c6890487d7071c0e2939d1f810fa6227803f05110f8e698964e81df03bc84e87e914510f46395863508890f360f181df14cd0f2e0f1833f05621cc439987a30ef50ee61938c57091e30fa125c5130aa23ef42ec408b8496022c57c424b83c6092a08ec29b0cb61cdc3d4896d0576151c21080f71905001e0fd829b0cb6140c0f191ad0f3a1e9c39b87a90e2a1cd415b82bb0a8a48641138229270209f42f48287023a001a1d8c19908d90ebe9699168874707ec8a643738b8616fc2f991ea86df15d42bc8bbc82df05bc1b78fbf06de34840b7836f1df603341b98691269a0dcc00093631a4a) (ReplayFast.packedGroup 6 0x54415982e917c6206c3188db10fd60c2c358932905ce0a7c1428a4722260bd495e8be0850b4db40d5943304de0a141bdc3e70687186c18842bb8d1a2f94326868d17ca05441748be3020e369c1a1815115620ba45f182ff16fe0c5c8758be08123054415982e917c6140c2ba8ab106f62f941a2864d1652420c18287eb0d620aec04893590c1e02a4679826d1f650aee15d8be715620ba45f18151060a291c2f18be1062e4c9a1bdc3df05770ba45f1851f0a7219f41bd82bb0b8626fa1bdc2e917c6194c2f39185197a26fa15dc2e917c6179c2ba82bb06f6183a15dc2e917c6179c2ba82bb0c220dee3e6879f1562165c4df42bb87ce0544159881b04de02a42b387410a460c420ecc5e70cfa15d428182b30c6202440d58b291b621fac67987af0d621c2492b943307ca02a42f44151812a2f9434a82e917c602545f28b3d05722f7c32d81d9175e2f6c200932902a22f5c1bd84c90d9e0f7a0a8c1d9175e0ba45f18bdb08020aec5ee809517ca0ae45ef815107bd0dee97b81d9175e0ba45f18bdb08020aec5ee809517ca0ae45ef917917b20dec1efc68d17cd0dee26695f085770ae45ef8b3d057607ec4df42bb86f62f0c15c8bdf03b22ebc1748be307be2f9c52d87cf0f5a1cec59e865b07f61b3c26485e70afe16842a2854917ae18dc1a692dd05750f7e04a868d17c90deea24824992964bda04ac249012a2f72124c1d9175e0ba41248be28687526452342b985d22f8c1a18bdd03b22ebc15c8be50493165459e865101362f0c33a87eb04920b4a1a1c2b9012a2f9215cd44926ba2f7434a8bdb0d1a2f9c15c8be1167a195c0ec8baf05d22f8c200858b06f60d0c20b83df1e4a19e47b1437ba6ba2f7434a8bdb0d1a2f9c15c8be1167a195c0ec8baf05d22f8c200858b17b213347e185e12af24ca21a1c91d22ca3dfc63042b9967a195c0ec8baf05d22f8c200858b0a0a51cc2f28ce526ae13242678bd9075243845eb41d985d22f8c00381d917ca1a345f382b90bc217942f38be117be1434abe95b905190ae60ec8be5000e002c5eb868d17ce1a545ed89bf167a40343fc87ad057247045ef42b985d22f8c68c91b917c10766003809585a62ac417f8b7f0d465122003cbdd000e2f94169809517ce07645ef851305d22f8c2c48b3d0ca219d43f586b102ae026c5588305148e0bfc5bf92e50476497c651837a83b30ba45f18589167a194433a87eb0f5e342c4df4095800e2f9404a8bdc800f1a3459e8be70cae2f741748be3137e16340038bdf0d2a16bc0ec8ab10a46078c5bf944925ee4f145f382e917c616345ed8bd7099e28dc5f08513222e4b940d785e109d600d41fb8fc283b31a545ed88a503b2120c5eb41d98b5e2f9c34a8bdb167a0d7c0ec834316fe0c7414e840509920ae47e880f703ee4884a2e4405a72a3d541d8c4f11d190d0e33084051b563f620ecc66106163dfc2028dab07620bda003cbdd06da2cf41748be3156226fc14d85750cb607ec00381e30b2e407c0ec879d08b60d0a2bbc5e10a2b55e45f042e98d1e512434b8be717b6161426484cd17b20ba40eb86a117ba07b455882ff16fe3edc4a342e98d2e2f6c5f38585099e2f5c2668bd90d262f9428a82e906f22f72174c69d17ce41845f0869317ca1a5c5ef85550aee4ebc3f287e30f723e1c44a8f8905d229045bf4515a24e14547cc45858d262f945f3869d17be26fc2c2930b0fe61784830830b2ace4ca234fc69f0d411a9699486a395be4bda350c6a10d262f92350c69d16522f7a34fc1e315611a763478ab10d3a2f84994873d27811a762e28be715624edc5ee85050d261a747c98be48d3b078c4df469ba63e2a5231cca9703f62bea30ac69700a112a6664848583d6341a0d0c639053e4704285866f02de1a6c0d08a69038308ec1ab8a9f27a6389a0d0c69b0c72142c337829f0c9247040e081a123821a6c31c850b0cde0a7c32481c109524edc34e853503ae0d143f586b10e26041ca00816f090a3fec1158227071e07dc69486148d3b2ef42428a788d370c142544639895218e48e082ff26522e0423c8b7a8c731864285853503d612a41a287e50e5a075c664850b0cde1924323829923861132254d1c115661214556440b8816186205ad133016a18621a2c639068a193c2548ab28c7318c4254816f068a193c18282ff14920c5c5c04631895229741a244a9a12612a230fc67300a112a631c84a90c62187c31c8ca906be13a49af4659a65212345c246398d22187a318c61f0d22187c1a2864d0dd24bac8b34629892e2f6a30fc3450c9a041c8178c23020e40bca2181070c3e12548179387278a22da30fc107205e2f9a30dc7410acd06ce24a964e80db01b40d9461780da3f12303c06d1ff117f6036889e82e301b40b845f780da455a2f9c06d1fc917c603691988bd301b48c8401980da00622e6c06d0d3d159e03686d088cf01b43504203985a080c52c4373aafa0dca1e5c66f0bfe159a1b1d3bf254d0cee58a8ad086670cfc0f183cb0c6e18e429487a5088905e660d897f17cd05dea2e835f20b24a620b4c9df067630ca0a9c5b50a5e18f433d404d980a01340a9816902ee05e45d9837903d64d2456f82d30cd64704105917e82f34e140264177980a054c0b4869117f6351c129817917f205dc18b8b8282ef094c2468bd9212605da0bcc2ff0099)))) (q (q (ReplayFast.packedGroup 6 0x110632b94010d421e849ed8c5908824e02350c5010a0a2eec972957906ae2ecc2f083a926f11a760608bba8cd712c432fd35d02d118a626686288c6f31645db44b197720dbe93b86310c6e12c41b78bba896305a434a84b08cb31eec326c42527b516565dd8bb3176a2a045d644b18c62105c5de859502d2351c31b85390c622cbc2fd8f410cf23dec31884b117790dbe5de92af290e252c5db836f018118de9578631177a179ca43863726121fdc91c92770f3e2b7c5db92851aae1f4231bc631290e351c29c830b27be48e2318c69302d118a621291a08b2b2eb41fe8bb4896316044dd40ff81fe3aea0b4d48702d248e4a70927702d2521c91c8adf177e165425841698c5205a493b4629977e18a416983450fca1e7c6a38001136231c462c91b082d32efc31482d3068a1f943dc879f00022eec28291b103ae48e40b48f17293905a631b8bbf247218a416983450fc63e1c3f287b917760a7c5318acd0f3e00048ed864b0fd61ac456281692b3618c231bc629177e2eec282864b210626ea318c571177918a65dd927724722efc3148631176e01cc16986590c6e193232cc37903da07ac23285e90a1e3412326cbbf0c5205bc8498c388c6f2efc3148631176e01cc5de894b06f207b40f581d7137605ac000902f291a179413587e50fd60a1c962930b0e5a1e2c3dc86b106161324a2995491f6e0f9c6249093102a0cec4028837186a315c62793bf1f22516414c8ffd05610cee19d8ab68c634a047af4629955a2edc5df940105a649dc5df83450fc63e1c5dd8697177a1a444dd837903d607b45e092390c964524135829f06162ee4aa493bf0341186e2f285a08af308ec2bc45f981ca31122f4d30f08ca19ac8498535034207ac2e08f852a5e542a2e1c5c1162516863dd87f92965049e2d890c3024d16565db86970aa915de1ec95ec8a8b0a5c75244658522127c23282d30a8a4bec51e828b22fd119614886730aee11922c2c673062e1a3c028457785224bec2bb868f0522161454f82951259161614891328aef0a4411d91328acf17042974545852215142b385f9226645bc97d45678a8a0a4434882d3130e0a1497d44658a1611922a2c2910a8a0b4c1a287e50f724d3406692fb0a0a507c11685cb0bc2161c9b8454585221514285c50b22651516339829108c90cc61528a128523151434783310abe0a440ac82d3197219cc028856711ae32aa2b3c67300a20b4c286944e8523151434783310abe19cc02883791fba43f414881611f82235c01342918a8a1a3c198855f0ce6014416f82d32186319400282911e6e331c0fd8a108abf0b4c2acc1590ab10cc6198854505a6186434893830d49157617f8b3686631a442a28331147d152617f86588a8b1a44122938a8a8712443144523891a4ca228ad3c3155d142e18b92fa893f1a4432f86690cd6127c5058667184225d416f820f0125127e33481fe890b501478242e99f3a430a108d1f712ed049e039849e82374bec039c5b12a5a54cc2d880730a6d02f60cd80bc80e701cc0938d63023604447d241278b6254ba039c5b100e614ba08dc5b10a5d01ce31e8073024e142c321928302361a4c9b3411b82360b4a093c64500e60ba417b40738c8a142c31e8643065e1a3c2d88cf10d2e513434984bf0c060c54093821100e5116e98e8d48880b2a740fd89a086f71f8c7c387e50f720f249b18a6326990d8e0c69302864f1ddc2128b1d088a03243c58695184212544428cc70792459c6d681b502ba05340c5910528b201fc1d4855d15790ba60ae90c125190a16242850b053e068498786cc82a305440488bdf289207045f282490a1606841bc930f156207ac17f8b7f053e0d8a124c2e917c609245e1815103822f941a287eb0d621f943dc8107289202445ef8bdd25ee0b0c5ed87970bc22ac417f8b7f050a55e45f38be1283e4a7c1169203220d0b0e55882e917c605440e08be5068a1fac35881070566206c17f93290d222f9c14294350c1e36c4985826f057702a41bd4285a89202445ef82e917c617842f2851484935124142824917b90a1655882ff16fe4bdc1748be302a207045f283450fd61ac43f2879f020e51240488bdf245e37941fb81d70c1e46c42bb41c1a5ee0544a2489bf01222f7c0e082e917c60a148e0852316fe2f742c685af17561a340428be701822f849d2823b25a6157a142c09117be07042d7815117562294a2489bf0d2a2f6c1748be317861a345f3848317ae0b0c2918bd916fe2a0414f8be1277e144c92f41c182a22ebc0e082db114a1a5419341c18d1a1a540a88be72652512414f82e915622f8c4df8baf17b607045ee81e3162e218c5f041c181222a3c5ef4091a8920ba45f181c10bc62f8404886a517b90706994944902a20a7c1428be50cca0aec5f382e901222f745f18405230a1fdc3fc87fb0f721eb435881c117c2150c22d41c18a1a07022a1c27f01222f741428be505762f9c32982e90a7205445f185c50a122a6c2fd822d04c626fc2c08d9d0a862c3c10c854506ee2eba2a2cc8d0b6a42246cb440582a20a7c185911317c2151413784048a8b0ba45f18151053e0aec5f3845b8ada26fa202c15105660b9c1748be305762f9c14f830b22262f8428482f5045a172c3de87fb26a60c443a087b90f9a206c1ef860f0b0226fa1efc0a907ce159a142c2bb17ce) (q (ReplayFast.packedGroup 6 0x3f7492a822f92de3ec4214822e8b4b25bc1b445a188ca40bc5ac86748b2b46f40724493892605a424cc6970a85124e07282d309321694249850d0a6a3f741b2816920fa113c28691ef208e3614abe458582d20b8492a449981ca430c169449381ca19cc093448b8c9619445a740e582d203941ffc49102a10396189815707fe03940b4909319610ffe18981571df605a48978cb08627033418983e7a12605a477d88e2862705a42488bdc85774b9400f40b7923a02da0e0c313137101362498168803f01340b4801f1152161424c8bf8803f007c34a8bf9009a05a454182bb1f9a122c0e042bb803e1a545fc804d02d211fc5f4428d891605a2026c01f15060a342d0804d17fa16bc34a89db17562fe40e0848f1151013600f828d0d2630042ca8bfb138616341b6804d1042114432985e71b5e32f48c2909303820aec5e3833f19de15bc3cf83e707fe0ff43e693d50bed0aee541801f0b2a2fec2d089c306da01343498c010fe2292c2f38653197a4614185858d01820aec5ff45a1803e1a4c600859517f60db4026867d15062d0432b93dd0b4216fc5fe85e70aea03045ff922f07ee1f2c185830d27be2e0a2dfd3dd1506168400f828d0b2a2fec1b6804d0d2630042d789c30b1a03045ff8513274a3f84a2e45a1803e1a4c600859517f616842c689c28b43007c1468693180216545fd858517f22f1c1fe836d009a4f7484981c1067e15bc5fe85af1a6a2ffc289845d041251722cac01f00160a3600f828d14462fa40e0858508ee2fe2146c5850b2a2fec5f48bf9156a0a3424188a8851b007c146869318010a365f4836d009a2fe426786550cfa13ac00f836d009a2a0c4e181e30b1a36bc51b8bfd17fe16bc14685e11f8606bc665459597f60db4026801f0b2a0b6c3498be917f2348c4e18c01099e36bc5fe459591522fa42418bf88b0b1a5400f43dd893205a2067c085053e0f748e6846f02b20c540674291810a17e4927816906ea462c23785bf00d6188c437401f8522300c00f909317d21a5c2408bf885772ad4ab593848523300c00f8697264a05420d5cadf00e5007e0d58bff003e0aec600401f8b0a300c541801f03560b4c602804d05220db446185e88577300c0d582d3068a1f8c7c387eb0d620acc000864b291a2a448a49453156a0bfc1378821057516165fd8c030b0a3014325859503560b4c1a287eb0d621f943dc80010b421744585959b15b517462ca81ab157916866018595003e06ac16983450fca1ee43cf80011506432455e45858b2a007c60181ab05a60d143f287b90f3e2a0c33e804d157a161458381d70a0a3f5478b8ada8b2b007c60181ab05a60d143f287b90f3e000454185950cfa01345fd8bff1faa43245e345959802300c602864b03560b4c1a287e705fe2fec5ff8b830bca0a7c2d0401f956a007c602804d1806125c182869114f9007e0d58c0118061744000801f291916161a88b0683571a8c6008bfb0356007c6018585013615542c487250d2219d460287eb0f5e2d044e18d0b0c6e1a9c28985e11f1246cc1858b8321ba16520d5cc0317f61624601858517f615543928da70bc201443488c0503561a9e5fe9579257d16162c28bfb0d472a0c9ee8adf257d161628f80510b0a075c54193a50d4616140eb8a83274a152a351cc03068a1f9408386a303c62ad2351c99713c21d8c4f54585956a147c0288c03068a1f8c7c387e50f3e041c9c285270b0a08ecab588171809032e01c80c906da3bec226964f0a8e0f1406546a1853e0c54a1243fb87f605a2335c66b00a11a7619e81688cd74fdc9cc465f994a1434214902121c518de5a08d0b17f9007e00f8c008c6316ec43b4205840a113a314c58104ad185e0ab89f48b5708f4152939d0661167615984608b2b0b4c11d82f91b8e05647cc457d8afa36922b0c0c129390a3628989b905190e061c081688963010c99540cb81a2032c30b444b8d7605a2220c99b05fe22721dccb6b0bce2da215cc2b90bda178c68d436f9a1a112c68742b998e634520b4c1690d2a2ab41b78bb913760ae42588561176a351c0b48bc1176613341dc909317621a4c2204561a4ee158491c44b19a8e0ee40b4842908562ec462485950b5626ec220c65f176e2ef46a3844105722f0432a8a37177612c4a434595877210a45d88bb502d20ae45d58628888305a40eb95bb0c6d0ee66a38bc124ee16743188bbd290e26ec1dc8bb70882163434e85948b3b521c15c84b1a9c248e21dcc36f0cbe12c41dc88a089630dbc32f8acd14be05a415c82db08820dbc32f8acd0d2612c46a382ff172601bc894948f1ae912c60b4868d03d605a415c82db06de197c56684b12a320a7c6ee44b18cbe0dbc0b4869308822b346ba82ff00de2e4a220c1690d1a05a4220935d096111069328bb713762ab43188bbd1782250ca43923925ca1a8c2ce8bba857349dc258816905724d745db42b9a47212c422082b916722ab414d8d471782195c5da81690d262ef43358bbb0a0a17948498bb1099e24848ec87f707521f648d3940e8cd712c422082b9155a2ed4a00909310c62ec43238fcb0c53120c4504441955a2ce45da8d47178212c491c866b176e500414d86570c521cbc22046298d421e343dd86a3176618a49a291a306160ea40a682f9207608b45dd91a9247e2eb2351c1690d264b945de80d71775) (ReplayFast.packedGroup 6 0xdd407480250132314411e834906610266042817f0662074a038c01b1df65324227840f0da6038427d80990661006e00d844f040a111c36993ff085e1ab200dd1452126006c275810b00e2160c06f82e3207a06dc74140dfa7324ffc52b4071821601c2043c59d16c612045ae401b82161a4400d807185a616ac9cc810b04a6424c22482e3036e111c144864307d2159403891ef089d01c62ce88988037006c038817d02164eec8e08a7505c2308454f800512461012038c01b00e20d1c9dd40718036113ca1580871642436448f401b8a3e01c445a844f2856436406f801b00a1037e03884470c8e22d4321844f01ce037c28f8ae90bea19aa038c11f02320fa428f8070823f047c7fa8a56823f1a3c08c851f228a0a246f080508217451408582612265042e085817514460b9408f417584c2113c223864702ea05ec0c8831a82eb424c085826102ea103c208844f088e0ba4275806501d2018c32381f1131a34ec0ca819b06370bdc30c42e98d1a014208fd1c1088e047c8a1426182ea113c0858411047e0a2414a84b0847f02141ba8239852a11ba0e5d343090224a20bac17507c2020c917810b051105d60ba94c9130d01960f8829711be01941008eaa82eb111c0e583d9076a042c1f0909d2126190c0ba85da8397072c2274229862a08fa0e5c44707c2010c1ec85d70baa0ed4085909d21263e145ce81cb18da4fd2085cefb089e037c22380e70c7e191c11492ed021608f411c891a821708a408583e1089e039ca1580df1df6424c7be80db200e05d61cf9071074d042e22780df088e190c11480e70c7e191c9768efb021650641eb92a88217113ca158efb04c205d4114844f01be039c223863f0c8e4bb40e28f7d038610440f891c10216180418d82d884c308a4208844f01be111c32180e70c7e191c976853504c208e40e5810b00a20b6c7364261a5da075428b8e41052a1d7c13082db00a108a677d80db088e191c31f844f01ce4514a50832a83ff50ac80a41d9a856451477d9093133e31420bad0d925f5036ea15844f21b23bec97d4071a856424c8f18b9d082216ea00dc175210d0026339800905c9005e32190348013005c3398061028204fc09c844f03b2002403881ff003653840288103208e066406d401b89920a7c1a287e50f161a5c114837d2a96006c91091e50d9a108400f823d064d08a614f823b03320bea0ffc071089e018423682290d2e07fa114c1ff0ce613fc17494e100a101c6227807108da0bfc0a8847b170101c62278061099208a434b83450fca1e2c57b90232a96006c9108e1123ca108400f8071064f28c42564229889e1524264844f045211941a287e31f0e329c17f8b87172247049a98b88845319cc28f84650992014c19385bb0a2631dc33783450fd61c4c08381e304524e1c0fb903126150c9e27b839c8013076400b8141027e113c232813900c2014c1a287eb0e26041c3398399072e430c00484ff0d2e132402882751dca538463b832703c608a40fb938726164ee42f0830b2b32516c1b54327a18628fa004d0c3020e00240f8832723aa12344c188c4864f3b046fa8e6f1d8a110c27a8bda801353840838af70ce20d6c77280092002117c193400980424bd40048fa483b305041e181d887b727f49c543c387320e5c030816f06be0d6c4fe83c308be19c40cf8ee52506516a1e1c10709fe0c9e01a934283b305bcaa58431003e4d7c21984210992006c09f844f00c20d143f2878b03b224c4257814d130e10d49c541d989ee161c9c54071a33e2a9c93a4017802e0f0c0ec90792af604fc2278ab108f62acc6968041064e0614350818b00e2186482480851f7a42bc26b4327a2660926a7092fa83b355ec00b8103078619cc1248061028204fc09c8051089e076420793a509fe13846e38cb283b3040c3398051089e1a4455f8f991b5a0564a81814d02060d143f2878b003e117451f851526524e1c0ec8327084a483c67184ae8787092455b849b110a04fc227867308ca1a62124c0170786221409f92b70d2e113c55b848d04910f0e24d8697156d005eabd816f002e10a423283c3068a041c0878141157a0f6c23684c91586190c3f18f872b4648d42f0946115750f6e1cb845f09fe00d455b4017878605bc00986712af6552c0878061027e448c83f835b225e13242328ee50c9214740e7945b06160c5400b43c382de0e641e186432a9655ea1e1c3450fca1e2c1cd816f073213f42108429086255ec0a0813f021e11b42648433078611942a783db0a6a018433992110b0a081c2dd85770c4e27621edc01f07b63e649f084ae8b0b0e645538a6c8a9f3b44536830b27722b0a27ec67120ce19220a5c37309fa052a249d2cf01250dce709822f8b2a41f4117428f838a0a8a117c28f06e6165424980e50ce60b4c86185c1045e25047a78db6845f430c38190fd045e1612147c59501ca153c16985a5089e0a3c2d587c68b4b16541b980e5051e246a043d417010d153e2a78595088e4514321842d05a60a8c0e28c6e8a9f1f842ca43739df60394169850d0b7e165424986732186169400e8021004a07140e385c106e60a8c2a792508b4b039484982d32186169433982e30b2a05a42e18f85008249522e1c5c30b2a4f8c0f745c385a6152c2dfc0e50b2a124c33985c320fa0b7c072859505a62c4c4a5816921fa))) (q (ReplayFast.packedGroup 6 0x1e7c1a881d70f722af40ae8505020e3c5c3f581ff0d2e2afa0ffc6910d620b449b141fda9c205720c1c3450fc63e1c0838db11fae4c4c2f0818283b312fc00f418ba536007a0aec15d0a3e19cc30a415da682062c7df815d26d212249da415da266186434894b502ba007a0c5d09326d21204576415da6fa05740ec818b205d07662c481cb8d2e46720aed1330c32155457681d3020e0d1414f9313099a136c1858fe926d20bdc210867102ba4474800418b8c32424c1d593688197147c065416b85663dfc19f82b30945032e15981570aaa0b4c16086510ce61a5c02880cb05fe2afc0b581d722fa2abc19f854b265105ae15985550d2e19cc17f829d0ca2164433a87e30e6e0b7c18e8ac305520adc0fb816a81970acc2aa8697171a19442c882b30ce6055c2aa82d30d2e19d43f2879f00a203941608b7d10222a8490e91ad0ec6078c19a85072652032c319416b852a4a4a087ccbb03f627e2080c01b0fc231bc012851b051d038e232848b0ce900260048169039602e684985428013062c0e5810f0ce2424c2328009028602e407181010e1e0d7c83f920f1dca11b4218820719e904060e5909307b502e62c78f98801319cc0c581072126002408782b308a2046448990bb02d6038c14a8ac90b7638f47428f090202402c37c80b88397043c0c583450fca1ddc3cf8107212624c4270841b26be0d7c1cb89fd0286032451f932907a214520c5c1af25f6062c14f8362831706bc2304183950e007a0c0c33902d10036132800d030505f623c816882eb487c00f40cfac66033a0adc001261504865f1811f1a2e0a7c0f5823722524f6208fc29f0952456a085c693082d03a67938f2309563972073c35d1525037e09f91e081af35042558d7e80e335f41cf816880cb010c34990b715660bfc5c0809917da039c5f8850517e601c45e289c100ca16349a587cd0f3a1edc06f8bf70bca035c88d9141003d039e9b4807100861a545f58367170208ec972845d156602645f68bf326d201c45e289c126d601942c6827f0f9a439a04cd369013242dc56f8e60813342dc5f88bf300e22f14021809917d6398407385b501d2007c540868d17ed03a6516852e81cf39840388bc517e602645f583fd17e2010c0b4935d17de14242bf82ed0bc634043e69357003e1ee41d485cb018f08b40634071a6d201c45f6894b216d01c64e08ab301be2fdc02182ff060a0c1c0328b81149225243e680850d2a1a4c5f58bf30b1a03040388bf115de08ec8c18daf04fe2fbc30885e12c09037e346804281331a54021cab321022fd404c80431df6229a04cc09902d20ffc5fa409997ea010c45390b71df642dc5fa80e717da0264559815108ca2fdc182902f14921f943cf87b90ec62f1404d90c901bd039e5598bf50086229c0738bf708ca3bec84040e793824fec524808195662fd417f8307170225240d58adf17e62fc4169826b03422fba032c79f00ca165c5f74043823219cc02194d880e300548a78bf30ac22fc2021c07100862fb2038c071156642dc17f8b81023206845f78ab3068a1f8c7c387e50f7219cc1828a4915be0b945f88da9010101c6073807117d9039e08c867329b2010e339804280e304641b982d30ce6040c4e0811905c62cfc8e0849317dd010e5598bf5008613e42aa8a4900e2037e0738bf080e32fd40218555068a1f943cf810700e246c2040ca4117ed010e5fa808105a600045f883450fca1e7c02191b08103037c04040e7a9c254c206fd0b7060a29243028447047e151a04cc1070b12094c040c69717e501c60218ab280cb01945fa80710b1a1a4c5f9407180e22fac0f182ff17021e2c3cf91b1060a2fc4524873d0476144c7fa8bf30bbe2fdc8d683a90c6a0c1c8e882bb129101c6032869517e901960f182ff17021e7c28f859123620c145f88a490e7a08ec7fa957917e62fdc52e85e11f12369c185827f20f5010e0f189c08037006c032868d0085019634a801a8087042c0218efb05ba006c085804300e20c748498efb0892113c074914509d61a4c5118063047e01940fe8cc309064932038c099089d010e00d8447085a18fc227804301ce01c4691867b25f605f486c95390656056c0ec40718036113c02186932126111c21686470c8618fc09f807123c64bec0be939f21b24a442b440718cf2006a021c01b089e111c31f86432b96011c99f83e9036e042c84984490d26010c2d782dd1f45010e10582dd052a0c9200dd093003601c402181cb00e2006c181404380e2113c02181ff0102585410240818036103c03884ed0216424c21e836d02321a5c348831d0c620b7c29c93d71e323c4c30b84a50efa1e0c3a986b90242240478a8d6b0732110478e4043889e1b4c021828900e3006c08590931df61124038844f0da60b8c0c08691063a02049eb8e7b1c66048cb274081889e103c77d90932382403c5ce40719df6006c8a2810b2126037c275811f00e2020208fc0df228a424c275837502163bec224801b2382230c29a82e1038642245ce9097023e160c6108e3b1e5e11642e4411fac9e126c9a14081863a020206fc68f06ea037c042823881bf006c30c407180e2160a040c2e327ae3c6a038c25306fd006e8a2801b00e2037c8fe808123f6047c04281d31932065c198411f831631440c88c98810302040ac818881bf006c0388099a28a) (q (ReplayFast.packedGroup 6 0x3e1c03989cd029e19f40ad8a91005a047e4f991c1023e08ba0c1c083020e19f463b809b003e13340c1807302b600b424b91c102d1060e00f84cd22de178464e930a829f123404d4107813612340418379214231dc04d84ed0ce6060c484899303a60574551801f139a1334083936d02d2053c4ce418381060de463b809b09da19cc0ab890703a605746cd801f139a430c26685a926da262a0aec1610195055e0b48107892e026a051cca1003d026e18f890d0012271c4e28697139a026c50882470d2231dc56f83450fc63e1c3f586b1020e200c4e889cb0c96028a071c1ed03d6252c34384dd13d9032e46b8ff681472a448a4830f28a609bc2f9409b85a6020c508899118ee0c1c56f890c8107271c004c15d010600240658643085a10ac04d80a301c6041c1a287e50f3e020c04d8f9903ae099204dc15703ae032c0ae8009013618fc041842b0c8e151c1e080e3020e10a4321826304ce055c03f8f8503aa145c894868f0d2e189c31084eb03062af42048efc8307038c06581070842078c15589c92482272a04dc22d02ae026c07183450012032c215801f02ba020c2a387e50f721f8c2148421030614143b64183a3522af415580650c9e1aaa0abc0cb00120574041854701c60d143f2879f020e0d443b780c9089d038e00480cb01060574169854702ad032e22380088147497c97d409b8136092204ed13d003d026e041800902ba424c04d8589013a0b4c1a2829f0fca1fac3f3879f0f16028c8d881ff03ae3e645ea9423253e053400f91930bc24dc42648fcf178902ae9bd86488147020c5e7809d82ba002404181fd0a96055a04dc08317a2002484980830d2e2f242408064812b10ac1ac40098012155434b852b01460254004815702ba0b4c232808317aa40bc3f2878b01364b94724801f1f7a218c1d48403219a134c32384c908d62f1204dc0950106002459d8465019626f204ac009012a00242aa86970a5600240ab82d302ba026c972801f084a0cfc72483a9048e125407187e50ece1e2c3b1852507a60f3c259809d2159028e00480948137002404a800902ae155419f869708ca19cc9c38ca70c96162433a84950fca593c29281b50192219a004c08302ba147c08383450fca1e7c3bb809b02a202ac051818307a211ec86a8495055e5384b2780091549060e0518151030608fc124c0830a2908fe0ae83450fc63e1c3f2878b0f3e041c041829f2ad608ec895830b029a36c462a85e10bba0ea4882801f25ca47247cc40a38106026c1a2815101461f9c28a829f179e2f440c181ff8c96186a051c3450fca1e7c083872b0c5e028a0c1c46501360544041851f092a4a3c00488b68157026c33981510106147c23d84950086002495d40a3868a1f94083833f0ec6028a04dc697020e0d143f2879f0136075c041815121aa041c1a287e50f3e46c40ae938b29c22f3a04dc69702ba020c7cc83450fce4e2c173829f29c2060c04d8ab7157a02ac24681ff27da007a0ffc29f068a1f943dc8967266902ae3f287b915ae55c423b801f12ce2b6204dc64b068a0544670809b21061414055418388ca054404d8bd48157057434f8bc9179e02ac5be409b868a1f9408387632645020e11f81690106126404184650ce608fc0b4869909220b0a041c15d03fe092404d826102ba07fc04d824903060d143f281070512075c3b780c923fa44f42268c51085e020c20a428982ba07fc1348263010608dc6374261853e54e412d939e84a7485c11b837483ff092411f81690306026c1a287e5020e094c13082ff173e424c0ff8b9b067a556a130c183060e026c1a287e50f7214140ae81070f3e46c40eb8f17047e05a48ee825304c224f4849893e84c30bfc0c1425381360d143f2823f02d211e4129824903061e7c08382610192500c17f913d17350986130809b068a1f9412481830f721e7c083815d0ede0bfc0ff90c9232d0986183818284a7060c17f818301360d143f2810704c203243b781e304a6424c4d9828f04c2032404d8183020e0d143f285050ede007c3f1864f084e0a22147c18301360d143f2810704c203243b781e3049226da130c18304c2078c1298249089a26dc282818303c6424c4d984210306026c1a287e30c9e0a2615586aa84c3057404d8107068a1f940c1824904a60a243cf82608513021414491fd18a10a2604280c90ede075caa1802518a1094e04d83450fca08fc0b484910492060c3dc879f020e05745cd90c92311092604d81fd02ba060c124809b020e0d143f281d70ede032472392fa849309240ae93a502ba371c97d42498136057412982490c5648ba129c15d1a224a2497d423f84a6057411f82490135094e129823f01360d143f2879f020e09968d8934c84c346c44974253847e4b2c0c1423f82ba006c2328673267612d434c41ff83c626da0c1c18303fe026c0fe92fa8307057428f808503061a5c9d28e47047b0a54023904e830705740ff809b0ce62adc11e867d03061a64185956b0a46057428f8673047d08f655b815d03fe147c339848d047a1a64579823f8ae20a4211ec465003622320ffc09b157a057408381ff157e3494561820788ca0816849816e83ff1a3c0ff809b068a1f943cf835103ae1ee455e815d0a0a3c5c102801525f5081655b8345003e4bec14f93632ae2133497b943b1fd107fe04d83450fca) (ReplayFast.packedGroup 6 0x1864043846500020264067854a8133021c23280990012000434783e70ce614342f44099810e0004232801b0a9501460438001013e014418b855e80a302640008087013e1194347867300a2040c0ae8100813f021c000809f02062b7c0ac80ca813f02dc04c8087000208ec04f80c7273e4b942bc864506ae445c7de861d0c460e72063c23b239a4a2403e92e509ad027e3398013141e00242dd809f041e020c16f8c13238a0ee43008f46813f0004a7080b6813713345ed4099810e026435080e48133004c00086730a1a54fc2b340878136000497780012266004c04d8d2108ca01bc49d8009013e021c55f80c701322be2063c087157e1a5c2408ab68133424c9e58aea810f002404c809f1646004c58e8087226600042be830b2ad627d205cd35314b613244ea8168813f00049778099000244cc009806f25f50266043850b0001021e004808725f6000489980130ce6049c037801301323e6496780830ce6119484982df0d22001455b84810c710266899800101322a7c20540998012021e2ce8a98809729441418c1e8027012c00085130132038c05c8357076a027c00980090626371c43192d30c8e1904a0591e70c5a391c04340b98002038c289873d047653ac00480131946497c97280cc813f000407195790bc208ec28983570e7a027c009800901320c4c336835f0172031c6af8a6b054e11d42b9827f29d6479c651859f24be44e4108943512f502e6000851301c60d5c009800906260ed405c862d2816218a05cc00101c61cf404f9390816b2e941868b68813f0004009800901320c4c23287f500362d5c58291450495026604c829f01c50266009809f0c3e026400980010d2e19bc28986492bde1a3c1d48421068a1f943c58009016a0b1c05c801e813f004c04f8000818f19241ab80c72a3d038e0048013147d031e1ab823b27a502e61bf84ac816b0024506409980020264009809f8012538451f40998002144c00993f123ca19bc32484210ce6026430a8009237502660008513003e11941a280130012452c60d404b816e004e0008513276e004c0d0866f194a4704025837901324acc32491e51ac644c41518c41208e010420d80708133004c0d080012382144c323829f01323b941b0954b02d21274b274099853e4c3c30c404b8026068400080992382144c025809f003a4c3c29a80450082011c0eb83e1016a191c14c829f22f60d143f2872d0602221a05ad0c3022a470433780b52c0e155c38640b5845255f40cf812e813f000400981a102063294289809f05423b949c78dd2813f430c33785130c92316c0e2957d0aa204545538d7a8133004c0d091c1017205a2025c3090cbd004e8e08169045e150c04191c102d2166c00081c1276e19cc16f8013001e0a5442e4013a38208bc0b493b70002020c2cd84910b421fac389867305be004c0eb8295013255f42a88c6b0456012c8464099845e05a404184910ce60b7c0e2804b208e1f1c846804102963592025c22f02d21244352800080271ca42ca4001802619cc00080990096261c03993431546148a025c0130002026408d89868027081c9c880018026012c0008099040e252c9b1404b8002026410382d30026012c14293868097081c02582d300021a5c1a287e50f7230a46168c23239e2a6c9b193870752031a025c2d30132000434b8207009606845ea801f068a1f943dc8c2d184651d4614404b81320de400981ed03d60004025820726c5012e0008207013219cc9c3829f050a36d408980dd0b45004e000820726f9000600080132265000600992fb05a602640098001205e081c14f828506f5004e04c86970106027c05a82d3002605a40258ca709220482025c2d30002012c81787eb0d6209aca098bcd155e0a149e1404b85a6000481787eb0d622af417f8bcf14b630741428b8a802702d404c82d3013e0de4339816f03da07ac07180130a5a4bd46b183bf292d004e025952d00260b940da8f6d1b6902d604c86970106072c05a810727d61784169811f2066068208fd621269e4faa083ca53016a072c04c8001205e1fac358808304d6514c1fb82d314a206842d4801328c502d604f81cb000240bc3f586b1010605a40838a532826291204fc083013e02d4083d621205502d604f8099129602d40418001205e1f8c7c3810715225212083c10705a60acc00f84d514660c3c4038a27050e0a0417f8342820f000481787e31f0e192c8a48a32813f026434b809e819f006c11740998136081c0048c1b0c96026416983450fc63e1c3f586b1056600240008083182a209c60b830f28a64524548828107be1d041888009145d026634b8098816f00249e6409985a6081c0838099016e033c1a2829f0fc63e1c0a7811f003e49140b0830b225a24420a7c0091835047e3f38009099a136c9b09429023e424c63f83ad19b5047e65783ad18f1033e169829f019d041e0048a08816f0024603409b8012033204cc009147d020e508808318ee026c0838481016e430c2d985a900de11948498098816f041c63b808315be02dc1648465062e08ba083c2051752026a05bc08318ee026c083814f030602dc0008073205e27343f586b102b6047c3cb815703a613bca2941d393e6006c4f3411f820e31dc0418183016e01cc4e6814f0cfa00b42f2811e82b731dc0418107030602dc000902f0fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x9343b583ad04fe4ec4884409385be024a0aec15101c7424c032409383560b4c56f894b04ca1a4405c841d01960eb407290f7020101460f581ab05a61a444a58adf017205740da820b244e0b7c00b80510126038a0aec691048a0a5416f80170412470420b815d20fa1212028c2df000a06d40e08509049a024c10d8ba700a10ba61d680e5030643343c781010ed21f12170cadf01720bbc1d696151296099434881ab05d201fc20e82e102ba3d740c08c6f03050b868e082e103690ba61778adf1296099434881ab05da0ba2177c94b01950bb62c382de85d310746e642d3842209860b082610022007c321832d05a50936172824d0f721f34072861302010b8626484e905c20b962f180e485c3142442b806485a7358c29a426182c20982168c15903224aaa164c693001a46fc91f832f058f06640c992aa85874cb4955415782ae2302063d49b0faa514a04cc0c70bca0262160cd951b02351212acdd11e0a095475a42bd8aea272215dc0c901390ae671084ab1c7501761b6805c80b30db402c405f86da017a089c36d02250ade1b6835282d30ddc0b442ad870a05a2155c39102d10a8e1c4816885430e340b4429d8b2605a2148c38302d10a3e1c58168851310040b4428786e205a2142c38702d10a0e1c7816885030e4c0b4426f8b3205a2135c58b02d1099e253843a84cb129c1df401f8982007a130c4c3003d093e262801e8497131c00f4249876e007a0b2c165003d08fe25e801e845f12dc00f422b8766007a114c4df003d0846273801e840f12e400f420589ca007a0b3c167003d05860b0801e83ff10dc00f41fd8862007a0eec65b1f91072e94c82bc82df457497d415f8a720772016c67d0059055e28f88c6827711fc0b4412f87fa1e5c7e188f70f99049e8a2801e81571424329824d075a10943dd949f26b6249a04ac5730b02496c0da40138d1e1a5c0094091873a3d6c0b4407390de05a200ac4e3003d00363478073001a1a5c00a400d862a01cc048819f001a02549728c371c9102569d188cc801b01cc00680910f864e7c32282ef0bbe4a6c093910a812315e408f40738d1e01cc08f92e5001a01cca9d81b50122040c000850304ce025434b830b01f201fc544939f1f7a3a6c0554073801a0244133809500e604bc09d83bf023e01fc18a801f273e0b7c3228197033e502ca4b815b01d104ee9cf82ef033e2982097c00d025e4e7c0cf864705de0cbc263412f8d2e1a3c006830b00e602e40008505273e02ae14c829f0156027a048c68f0121033e1fc81688123025400686970616033c977809f2a7606d4000850303ae194c0658091067e14a408f879d25ca3e1c0978684819f01cc08f80cf02c23f0446b81f2819f02540eb80b900e6000400f80cf029a060c065811b884a3e2a067c11f001a064417d80cf00fe37f207cc2a72751033e03982a503e502ae00f8157029607548d040958322047c0cb92aa801b003412d82f1032202aa006c23b0d2e025433e800d023e004c99e40ab830e047a04ac11f0476003434b868f002630e2040c0331bdd003608f8081047601cc11b8191001a0c5464d82df2bca005a040c23b00e608dc0c8811f0102003612e81f3008e0032040c5ad233e06d411d807300021a3c18a860305be00140ff801703c63c3c1cc8b1a802b047c009d093002606cc00a84eb065e48fa021c15f003d004e0d990930026075405c811b0002141404f80c3016e019414d80430102007c0b792588103058496d953d0ab6067c0ce81fd05c60be407c825d1c69010e0328101099e15cc31390fb036a16b43e94013a12602e402181b3053e189404a801f077e055c27580cb0202072c53f80130369010e0d9811b01720004282804321260a7c04a801f077e055c27584270102027c065816f039619547da90d1036a1784156866f1c3a385c96880aa8103007c05c813b0102033c3c787910caa0eb43de87fd0d0a45542e74043a126010a08dcaa3023500060008c1883ff000420241fd800222d20eac00107e5074e000847083970004206413b800204ea0e0c001049d06d60008c20836700049c441a180022c920c1c00117c905be0008d4c82bb000456e415b8002310a0abc0010b05053e0008d1e82970004a53412f800253c2090c00127a1047e000936682270004250410780023352080c001181d03960008c2a81c700045a940cf80022b82065c00117a5031e0008c928187000456040b98002309a05bc0011699027e0008c2e8133000464b4087800233aa041c00116f102060008b3480a300045ba40178002273a009c5ad02d10046a79801e80130ae41b740018012027c05b837903d60004286930f18dd00260048051265100260088009068a1f8c7c387eb0d6202dc04f808712960de40f580010a1a4c3c04c8051002602045579167270e4db4264843919c6005c05c408180a206cc0288009068a1f943968087016e027c1bc81d700020264061825d002218140f5850d261e020c339892b01920374158847b270e0a646da80808023014465386972705002605b801306f23f7c33982df000a020c00481fb00a2157434d40098002027c05b8013010e0de47ef867305be001404c80c304ba0964028831d01060024af580f51dfe372c10d8f1d0b6217041cd83991e263c640088f14816f00240288a3e813f014430c409980a2) (ReplayFast.packedGroup 6 0x7c4ee85ff0f6903ee0008661018a16bc34a8e5f01ae569c04a81250d2606d40d282e705ee44ac17d81cb0c8615a4adc82cb056638e4058905101f5072e0cf801e834b0494b27412d824e2c0a062c0010d2604b4974907d15fa00040628a8f025a41f475a92e90d2a3e8c349829713023c1412a828d027629bc8498ffa818b04b40d280c51e5904b66b882a31e4903161438f24812b04940628094825313344e8404d809a0f745ed4125825204946b84129825a3a040918129038338e43738e00825b046404c87e9213a3dcc0db4125825a3a04092818f1c7106d61008c6683670a24a7741b180021a4c1018544835722bc7c688aa8343083c002405181da01420c4c419156d016e018805a830f09bc14e88fe81af1a3400040138026061c06b8189051e00346a141899eba12ac73240d785560a4406b4187830e0aac1488d82830f363c1478f6080270b0473382ad0025060e14483fb13c505ee00082ff170a271433195a7001616bc6038c0903c60bac8a6830b03ee07ec96c8b4282e74d74000415d82a201940adc4771389053e71f84571e89052e002922308ae38da097cbef16b6334c66b8e0913f5031606294fd11f5031626980c48243132c23b8b2d1e89047e6d78b4a821719fc78341099a7a35bc02a810788b22fba080c02d02be287207ccd6b1d5e087c77f40e582f606da070c6930001037e6b082a31e01032e00085af19d9031e2fd827506d5031626688e08187033c1448bd081730004511810a816f037c039409f853e593a04cc6950001025698c8f3c810f44c400b8e8f049d0006000811e8107132426680a28103108c138407f93d24daa028cbef09a6317a019c5d305ae212a00bc3bd049d005612483d8802739ac7bb84ab1ee100466e88e5f02e63802006cd8b0956363a000c0010365001e266812e80030484000824500190006006831900a20004008800d0d1e5374116801504b2096c34880170026001c2648033010201fc0b04081a9ba005412d80130776001a019c4c90022030c0288001212602040b083ba80275374116801504b2005c006868f0d22014400885c501861904333866905ee06d40b080130382020a003d4dd045a005412c8017001a001c3454017801a1a3c0288001002214140618253093e0b1c34585e10b961eec07287a1002d0056a6e8015001a021c019922e810f34440068085046e4aac66c82f32a923fcc63d8447093d00ce6888691010a056434782f703120a9c0d7841f003645a200ac011001a030c0288001000e00cc00a808302c20bdc3238211003d020e34780830d16199c17281b48107000426480818a0a02dc065806505360eb432e8f34802b1a3c84986912206132400a807f8196054419f82e88067014400080110a0a537411685cb0f761e8400680c30d1e039400bd34b002d001e028800100221414a6e822d0bc2172c3dc87cd0f7e1dac00680c30d1e1a44344801305ee191c00f810101ca02dc06583fd2c3e1e5ca4d806504d60cfc84980068027003434880510002004428285cb0f7e1e440a681610202032c81f945902b900460068559017100360ac800d0d2e0144000801100260be490482f7045a08ec14c80b90a0a0b0c01987bb0ef2020484981b100fe0612040c1d50f82109c032407f8192060c21284450195004e0cf80128067172c8d480988027004c1858011001a014400081b1062a066c95192ab11b601fc6ed940b086a49e417d933301c202e411682e30066027c074808102b61c140da407f801a236c95580110d2e0144012802300fe424c0e58f690c02056c11a85b9250e0994733407f8046032446d844703aa01440088001029600cc89592870532030c2f0809f0d061fdc39687770fb20ac4290954f030500ce008814b03aa003434b8051000202e4282803305321f643fb80e52292027a019c051000202e4282801102960754006869705f608b406180330b9622443dd808715a6020a019c0c70171004e185800d0d2e014431f86430c8e0bec895822d046e17fc0d8831525460b4446d80c525a221a421a801321ae1aba009c0b9000206d40a7810903a622443ce81a110a5004600680110362061a008c00d00fe08a4008801f03fe10d2006c09500a2000401980b90026058404f8699001a101c17c920905ee08b432386410c8a093c00f83a9274e13249e39107036a1ef405b86af0ff6195c89b40338026058411d82f9001a1a62009c03301f2004c11d82f9001a0392009c0950066027c02880010172041c006801303560eb406541ab81860be411692090a0a441c05b865902a1041e07280f98c0a1a62019c699029a0b24065800d013e01440008101006602e428280f90f1a1e3c3de91a9045a0bd40618013053e060c32680b680671334006873d2076559cab581b5075217840199377223d03e61d6911f19a2516428c8106813707f4102801e80fb08ec07c860f21ce178413f807d250d0256164869880a3026c02881ab15be02e44a5809503d5031e07285e5013d025606580e5013e005c8a98065238202541fd80c7212606040c141eb813601440d58adf0172252c0da814f0196142404f8fb50156057204dc05103560984114869881270eb4055809b278d014634881ab12962b7c16982e100a2024ca0f9371045a070491b81b48383178405c85090b96039408087bf0196)) (q (ReplayFast.packedGroup 6 0x1334666405989a6132c4e88cfd0b1a3422018c001002202bc1428e0c80072ac4000801100060b6c442848f0051000e014805900060184018815108ee2acc0008011051a0aa40058693012e01dc22180ad015f19e470d40ada68e2aea04bc00101960d7c2d78a6b074101de55f8abb0ade2ae2018c991012e114400180591c1601847218077110a004405680a51ea600c40a08e892ac21b947f7927f1e950296000809f8cf2004204bc0010052000c02c8e0b24ce025c2db85b50b5e054423b844315f22fbc2b78afe812f3d4c01880e1052a3c3410d8221143101860c7806100b22162030c00300b200a4276801121ea2ac40308119027206740ca89251d16264405784d1013e029404b40af9d2a38640b68e68814b13c474c8e731a96412c90d409f851a3a6410785530ac5000e0cd8002812f13c473c8deb1ce6352c06985fc8007065c02c8029012e2ac400184770322000433e801105b60c741858991152a01944928d0302864ba43498abf1c124f1455d4003812e016401484ed036e221424384ed1c9642746f58e510006068a04bc05925450256ae680b120a101660148059011b123c0a840778232018616e801080bb058417c405980020044442815100520a3409f8679074d00ee64c8076807340b40b040378cf20002018cd79050208740188fe11dc500c66bc80011d7a08541118ee31ea616bc107402981322ada008c001024a03140148eb5006216d4008888510ca078c45640118002031401885b50b5e03840148eb50d1a004401b80391e8201640f18d130076002202cc00100723d04062803100521a3401b80110b5e03845958b330bc62af401dc54d000a0d542a083991e5900de00080c50d1a00c42d780e1007600dc0e5403b8002031401885b50052263475a40378002038406280310b5e00a475a80110076078c51285e1231600dc00080c5006216bc105403b80020044062868d006216d42d780e100723d040048001018a00c407080290b5e153401bc037000900e600080c50d1a00c42d7802f81c21802008c00101c20314008868d13a200c42d78573005227240008665139a36f45088c77061644a496c4011934a000406280590d2a424c228868d13a203844e680310b6a16bc0148657142200e4123912901ee001400880710dce04d47928e011d02110c5ed89f113de13c4af8401180523ad40dd803100220534062812507323c946b8803b005e1acc35a86b90e021e0c0f381e902260a6c2908443066e10fc31d80b30be1016600080c50022065401885af0b6a03844e6868d13a238e401c89ad135226bc22b84591b3100e600080e1018a00c42d780290022284489481971b1100c600080e10052031479f80311a4619ec01c863d0a6100c607080291d6a0884030402980021a4c00080c51a460004346801100ba0234014819508d900a6000805d2126031433180291e7e16d4969801107323c946b8803103e63ea4231805901e2517c97940599c0201162218150806300c40628451024a01140238dd11c02025c221805922d6044a046c199002101760088195000203140148f3f0b6a328c71c805d011a115c032408d8002031479f85b503a604941b58f2d08b2239c5f795f111d5017600080c500523cfc2da805d259e00440a381f3038a072404681991e7902360028e3908ae18045f78f410bb602340fd815e811b02344268b5e80bb0004332805d028e41b40f981c31cd901760008665024a027c4384029800215cc3ab82d5002206549678e39000a00042b995a706d63cb429f81068023000406280291a460044ad38f3f1756017416a92cf000a01e4782821b06d63cb429f89c880f3428c000405d8002031401480110cf618f45d58f3f1a461a4c75a85310072085c0d04039939a006615e89c68023000406285b500223ad44c68001002203143468d230d26006477c919f000a00dc0e580011df2031434689d10d262734691802d0bce08ec4da403780723ad200cc00100223ad43498019006e001401cc21300c100de0008011018a348c3499128803300041238011018a348c34980192252001200cc001018a1a344e88693139a004475a81bd0ae6397c092804f00721acc37f802f1ae20e6404a8f251e5a00ec19081e90e0e006490995f0805f00bc02e4011800203142da85730d1a1a4c72f812519464b4c0f882470022009c0dc81c503863be400280371ae201e44e689d100721acc02f908b0142374412f8f0480731c5c7ff8231231a12ec7f34037800203142da92d31946004401381c3000a013c0e28ef9037207c41238e5f07323c947968321012a00dc23385cd0e361d541188feb015d00de72f802904e6091c092803700723744700825f02621fa47828e391d02029444d8fd3015f3c640cf8f3c812b02c405781c080f30004349940500c30a547824011818a00a472f8061008a011c6b88f251ba2004470080970db100a600080c5024a221443280d7034a02540da824701f616dc2da81d303c63ad47e081f3008200a402280471ae23744008809700f2410c02c41d3824a23fc48188fd0bce072e3008f40836b00040928693036903ee04a80fb1e7e0694092886522560bec8cf80050436085c78292ad1d6903ee0008f3f024a219432286930a5e0fb204ac001034a035c06281250d2a16bc34995a7036a025407d8647053e) (q (ReplayFast.packedGroup 6 0x26c0c9818f08da567c0c882f7059e03844e68005052a049406f8131026a0e6423980f5099a57ac81b8c53023d014e06789cc80574274228802b09ea014a015ce7d1bd239fc6e184430055040e60981fb1689033e5a581fb183d014e04c817b01bd00c60708125013225cc849805303e2010401881ee80a7424c0708099024a25cc00880cf25d20f8419d8183020616f429c8052819f033c0d1c3fb1819014e02983cd07023ac20c1c099130d05ee0bd8ab681f7132426684ef03fa00441ca80fa830313bcace40df80f2035c06f80d3014a0264007909318220a345f340df81ae037c611415588b2330a06fc0d701be2764105820f1fbe073c0598099013a03840998e4104063c2c75280d9013e003c6089093051a2cb206fc0d713a200140fd80df013a02cc5a740df81ae037c07081810736004404c8c1103060ff404f815501ae2f546f893628307035c6164181a5d2060406b826926f9060697480d701c24044008809907c201820b4c099001d037e06f80e10265037e06b89d110ba001403d805501c205a406f83950022035c04c8c1109ea13bc73b81931e0d05a606b800513a2086404c816900220e5420f41698c16342427a84ef1a92064c6b94055800a01ec02a85412429055606b81f101b206c2073c3a90bc21774002800f0262035c07080e702aa182c7798f010b8e463438f824082ab324464a85ed191d039e1e38f011dee182c2e38c2481533d1478380d7233e27647ef92710bba080c75b8a25005a077c073405b8a7a15047a182b707361d746b98f270d7a086402d402181c2107406b800f01c204c4089813b02d2004405483e503020084002826d034618040c9818302aa067471f41a38c023d12010c131233e0384105801d004200940998f7d077a3cea0c0c01101ae003c0708131022604ec0b4860b139a068c00289d90302012a0d1c60b0a82307a0c0c00f0262004405483e50302060c30580e10a76150400281a303263d0c04f81f1149e079475b41a3801e04c44ec41839d0606640cf8e4f1cf6067409c8e25041e11643ed800483030384305816d89ea30320b4cf07083a064c300819f002239dc7858eff033a09f40aa8e308277044c094c45500c9044e0708113083a0042089cf03001e038406b81130c1a182c7988f33014a1802089c11309ea13bc73f81931e5d044e0708c0c801f06040708113082e0044150800f02d20e049748f211e02426c85e8dcd0252182c640813b1911044e070818125d2060c0b681128307426c43a416d82d205b2089c1811e420e041428011001e01ac7ce801d007e4e646ff811308862f5a0c0c0e102fb02b40b6c41f0021056e22a8ffa8013027c00440c7818e0da2099c0d70c0104a61c08f2a816f064c23640ad87020a0c6b6409781ae3c7c0a78cc280cf049406b8147198611dc7bf4031826600941b28129003a019c28880e1015a026406b8cf1052e26642988acf038e056c17a80b7204a025c0188f52816f035c05b415ba73e0c72094c01d00ce1444012802101663b940b681290a662664324815b285e4d5416c8191062a0f8a0b6c025026602b41b2415b826600941b2413d85522b0a099c01d0247019c038411382fa04ec5ed40f7812a4a4a05bc0951ab5025e4e68289138902560a3828d1efd01860d98c1080a727344e981831bae3c4477386091d7d00c61408d7880330c749268dc5025d003634e81811795000e0068011006e02dc001400d8022014c018800d00c2026401b8d9102ba518c00c4061801a000c04b8010801b000c0088f830036014c0018061001a34fa030c053212600c40018061012a590c6c9815f014a03844e682951ad1025600880370749018604c9093002235740308d4b0246219406589a5056a35e404a819f1b1d025622b84f113f5018607b8011027a0b744af947d03220b62018c05300060184018815b0036003469f80950226352a006d093002204ccad782bf032a06744af8d43031600348f98dda82273574849843d0226057c05283a682bf424ca15836a8227048c6c383a508b202940898bef0efa07ec3719012812b424c008813d12be038414a947d012a0294a26839e82b700447c180028063000c00880970061018600180111f06000c0298061002257dc6a980791ace088401b8d90800352b4000415382a600020a3c1ad0001002e0058000827f2a3c000413990c2000209bca23000104d68c080008263348c000412997560002092d5a7000103ee9a8800081e3454400040d39f460002065c2db0001031633b80008167199400040b18cc60002057c661000102b62d38000814b16bc000409f8b6a000204ec67b0001018600085b500c1025e09f80ee812b36446ae821b1acd01860088f83074d016607082968033000434989cd00160062029c053006302941d340038002027c000869300021a5402c81510006386c14a8dfb00c2056a001c0011c36000c03090a31bf5000e000800301c22734018868d13a2019400589c72be24f3c4e4400380021a4c70d800300c20a546fd4061843608941108df91a6e3b446f9400380021a344e8800301322712001c05900060544008848f09e2133417f88651bd604dc6f18095060e379c63b81611219016600080312126288c04e8693014a386c34a868d2632386402c8061012e163409489fa812f1b24674406199be) (ReplayFast.packedGroup 6 0x3c123801d01ae00cc00f836b0c0200fa019c0e101ae40946b58eff1dea09b405081bf00be1acc38b82330b8a17ec019403d806200bc00a800900560384007802501ae1804082803c807f001407a80552bd500f608c80e1000a013c0b18295031e00f4787801f273500f607080df01ae27348128d6b1e3e3bfc73d85eb02e2028435b805e806300bc00e8015032a002401580e1004a0bdc3238641054a027404c8163013e0a549cc95c91e1e0572017c19b002b002401580e1001e009406b80150c020a540568005003a007c1b5805502122fbc10c91f4802b035c007802f0029008606b8865052603d200ac09901c20a5400e8015001e0dac0af8009005600940ae801f90ba3c3c04f8ca2802b026403c8025001e00ac00c9567000a005400480e1003a035c084801f2632064c4d18199008e052422d812d00aa069a00fc0df003e01ec10c810a803f007406f802d029e0192004c0e1052a002200cc0e1000a007406f80d7002a330caf5902501da052c0fd809f0992047c81b4015803a38ccabb81071e29002604c802b00a20e6c0088399003a035c01f80090042044c1d48019213a00f40448067003e005498c824e802b0ea400e824b01d20ae41e38014803f006484e803d0012022403386e7204e061200cc04104d1005622c8bc4801300ac028839b07c200ac0288df1007e00c400e839b00220e640708041004a001400780d7007a011402b80092512005400c9307003a035c277812124462fba00cc165003d005698c819f07b2066411594388013007400880d7063a006498c80150011006606b831d003a037ca9a809701fe00642778f2f1c763c1c22c82cc80af0384007813280a713d42778e828013002402b4045807a427401f8031005601441cd809f00821b9c0228641032a066c17b80f0808b038400780d704c60f640e89581008a19242eb9316808b007406f80d7017e066c013938f04560674a9a930d08862f6c0908bd6807f00c40158051073600441cc80e10082003c01280df01ae18fc321864704c609a484e803d007e0f646f891f32b02014c18e807f012a0674022409581ae0c7400e80e101be05140c9953500324c34277844318a62cf203fd4e301e5014e131864701d608dc1b180bd0176051201fc04104d200f484e82630c8e00c400e802b01c2035c028839b00220e640128005001e044c044803f251208dc2fd805300ce0bf4981830b033636e46ec84f508b204ba033c19524fa05fc0a2403f803a00841d481130c86035c59380d7063a037c2fd803300124a4c373819d204e051c6f694f680630074015805107360e640708041001e009412380d70036111c093844f022618fc3218647085a4c643f486e7007e45d48229135063a00c42fd800880a30104012801d013a0264af2863f088e0572020c0e1001e009400e80d70082027404c863f0c7a01fc3ad84472b7a071423795950bbe0fac9c985fb063a019c0ec80511e3501fe020801d013a18f400780910a5e328c1b54041808200ac070800f003a037c06b809f07320e6c65192d303e607240e28099018a11d4237908900fe006c1ec8df1234a099c11f822f049210d42fd831d008b0114a9a407f802203840128005001e091c00e80d7004202241d48efb0bbe099c2fd80e700a63cac09d83c71e8a01fc10394de808b0114986407f863a128c8424031803a004406b81cd09ea0062015c01d01c20a540b4400f81c20a5404c80d3014a00740074025804a00acadc807900fe04fc018407f805601e4adc92cf04c5015e01980df01ae3ccc7818eb31e2a289410f81e31ade40dc04f92e8801300cc00e80df01ae015c512807f1d5e03e40f1800925d101feaf58cc3069e179c2f68453013e02d48748b7080af007406b8f1f02aa38fa019c0df01ae00b4088403187de098a015c0e1052a009401580b3013a026400e807f013e003a015c0b301c2027404c801d233e4014052800e804b00740fc80b3013202740708243233e029414a800e803b00ac07080d70132049405880df052a00c400e80330aae47e4162965f0c02467c9418cf70a6a00948e992e303fa16f402b934301f602a2019c01d006202c455385ee803b00ac092809901c2083c10480a50aae007420f8122806300ac092809901c2043408a820f014a155c20f806b089500ae09280e1013202540198973002200c41cc809b021a063c373802a8137035c07080310262180404a8033024a0e64553809912e60a5404d9085002211b470880b72a6636e427a8146806703840928099006602940be4033819e00cc00240cf81ae038430080ad019e03dc09c804703260634acf82f70223409478f40f78132424c086818f032a04444328b031aaa3a1a067c09501be179c4e440ad8322066c023c56502922192019c0d701c2180404a82952126037c0188f0f00f604d40f885e70bca30748c5936b03e6097411d80472caa02b40c892a3032e066c01940ad81c20a5406b80f52bd6045409c409581c20a540928099139a001404a8031015a116c0b68011072a02b406b80e1139a00c40988601052a015460f40ad81c200c40988005024a0e64029809b954e0454536403181c20a5404c841f002202b4974803120fa09a204ac0e1139a001414a909301ae064c0c8818f031a567c16782f7013603dc04a907d01e9026e04c80d7031a)))) (q (q (ReplayFast.packedGroup 6 0x304403084171dd60a34087402581ae4d8a011c0d7236d005600280d7005a2d3a002c023006e035c00180251166593c45b889710ca0a7c43188b10bca0264455801500ca496c0058005115e17ec13780691de215b410c8d96802b006c00a403780064ed2012c003276a006c0288037004a391a028c01b0006014401b80d7110a21940a888b7115a228c2c687630f9a593c9da8053013222aa029c3fd28ae01f44584051800622ca01bc003110a0c1c42580038036000c04c803702a100f600d81508007006c0018099011a2ada019c47700c9000e04c801b02a2123c576801b02a200f45a182ff170a27146068051260a000c60383330b1a2f2406094e11815000e00d930502a2252c23e8065001600cc20b800280a3006c06b809902a2123c608404f81b22c62026c42500b9008e15980228067030c0d18bc88037006c019801b01b6008a019cfbf0045006e015809901c200b4019801b00d6107c0394033809a00cc070909317e5013602680e1006602642418c0c809b00cc15980e1008900ce02880e3013200cc24189c480670144071848300660fdc016802b01322f241fd941500c600ac1d340338066035c04c80e12126107498c82bb000500ce027858d01c600cc32a8051009a00ac04c8483156e2f240f1959d1816049c26983231f863b1c60493430bc255e40f8403380a2038c06b80990065014601680d7116e013c01688650b1a0d0407180990caa22ac45181ab099e0ff47e18a372c9e4ed42f095791161013e026909317da00b445680990906301a026c02d0056026409b8069017201ca025c0e10096157454a404b8bc22d2c2f28f37169201068c5823b0081011e2668248808b2d2c01688b2807f00fc2f380e1157d010614a936a807f0c142f685e70bc203846128a5504f2329a01ec2b30232008a01bc48f031100ce2418c10800b0a2c0024031a14a0012017c141000900b60658004805700dc0024009800a00dc004401384760be2004c0130056002411d93a080130024070802b01ae17fc3da836280574bec0d7800500120b72012c3af2749002600280130132038406581b7004a00249d2894b010a0ebc7224009800a00ac04c80cb036e009400480e12c5500ae0b980050026032c04c80e1052a06dc20f802d004a013443281571172061c7b14025800a026406581b701c20a540098025083e00ac016c94b082500ae070937f01ae111c84980af0c8e151c50083ca804b001400980af01c2026406581b726fe035c00d947d083a1924a0a8f850a8e17fc70e40138132038401280130036107422787e9074d004e01580251f7e01ac009402b800a00947df82dc804b51247678025091e4ed2012c09915d9004e00280990196424c0c980e1083e113c072818b0122426c009401980322aba011c2dd000900864928151128a253c486801f004202644a6401d803a4d32010c94f067e24341e4801d12a645dc3cf87cd01c24bc42c69456803f0a6c32b857b0b2e140c0fd80810f3a0194058811c803b4bec899823b01c255e443192f10bc209442c6827f254900661fe8abe802f019400ac47702a100460b08016801f56e47f094ea801342740778f72800b00ac0708021001e00440048005013e0e541cd81f10266284400a80fd00320074759845908aa38ac0ce8eb6803b2c7c0d44019801e002406f85e7198d001601580e1001e035c04e86410166008c00e834d08aa0094002801f033e1804a99819d0031007e0708021001e00242b5801f1e0d009604e80b3001e083a00ec09d0166003c107801d001200140128f3104362842012c021001e0044004875b10ba284200ec09d016618f40708021001e004400e80df01ae0092011c09d016618f40708021001e0044004801d01be035c5f78ffb1e12008c012cf0324d6083c3ad80c70bb221740168f0a8047003c29f81a08043002402c401f80962722008c009003a004407080d3014a0a5c0b44011805602640084015801207c414b801d01163fec75240118022007c0a980210012038400a8a110012467400481f1279a002414b80df1b5e012c75281e1123100860708009052e0074107836b1fba2844af283991e1d007e00f801d0132038400480d706d609d44c3401f801202cc04e809f03e202640708011002a007c4c68eb6803f067c0ce8138802b00240f8801d052e13bc4c08eb302b63a92004c0e1052a0024059809d0056008400a839500ae007c09880e1004a001406f8023005e3ccc7818d6f0cfe086478a831518ed00be00e8009004a00140158131016602740108015072a015c070801f0252008e7978f451ae63c9c783832107ea028402d402180ae007c004802b016602741cd8011001200ac059809d073204c400e8099004a00140108cf71cda36cc01192231e5e041c71d402389de4d0a010c009005602cc04e839902620094002804f003a02640c786e7089e014c55b8bdb0042110c06880d51e423cac73e8f2707e209ec05386068043380c7038dff08aa15045f7401f80120094988401580f201c4015813101c20264012801d01be035c93580c706d60ca400f82752726271401681d9099a3d12004c02f003a00540ca800901c20094002800f01be035c018819d022e56b401180bf052a0dac17b8601007e00849869025025500c60708295007a00c408c802f001200ac0708025000a) (q (ReplayFast.packedGroup 6 0x4c06b802d063a02649a1801d206e163417f8b3726520c1400180090046128c0b58333002e42c474940238012001400080132ca224ec0428889047207ca00ec01b05fe00b459b8c772652594449d8e091cb600240b98b870b1a007401392aa803b2e1c5be833f1e990066997934d079218a49604013803200a2007c01b000a000496992b903e2328c01680d70012003c00e8023028606540cd82f700262e62011c0af2aba0e5c7ba401d874e0fac26c4019801600040eb8015000a00b4012913325f64b0454a8657003200cc1e4804f0d061fdc3cf8173019a16348d887cb0a4e4d341fb82890a0216acb164019804a4bec8998001061600640f6802f2a5e50e200cc30b002a00140168025152a195c96092fb2266002c00081d7019a163400c801d00464d342778a36804708ec0119112803b4bec899959d269a05bc81d80471f85006600d80252582002c066858d002a4bdc00081d720ba006419f959d003a01da017c025061600140168a95002a002c000952f003644cc0f6814d25f64bdc6b1944b02ce08ec26691a3269a1e443fe9468804b13b4000802503e2430c4c340258016000400a8005005a035c0128c77063a04f40199167001200bc14a8fe1030a00c46ad40339c122a52017c00902e6001401680d7004a04f418e8c77001628fc2c68027876206647aa4025802a002c002802d007a00940a68161234613343c887fd26a62aec02786810cae2a52012c001000a0d2c00fcfc111ae0046013954901ba0644234400b80162afa006c14d0071002e00d8be3001a00148ce800b0002147c978801117a206bc0294011994e4bc400a89cd233a002c00f8333183e032400481590309003600180448017000c022800b25e2305c00d8005005a00040b992cf03da273400a80d7194e2b7c5e88c1f0bf6309401f81fb1de22c4400680ab17c50036021808680170044978400180024674978800b001a00464a58c16801b006c005800125e246746538025002a305c91b8531013230945e88c1f0c86143c01f80930021002e00d800125e246746538025000a27345f18015005a002c0f18b4b184a195c14d8505274a2f4400f8333256a307c064879d001236340ba400b957e000600d8049002a001401681510016147c2c6800d052e263430c9133005e0c14000803301322bb423b828d00ca020c6d78ec714a200dc0cf82768067006c28f898d060a0544522833f1d81003600693a5003605440058005005a0054024800d006600d419f858d29d608b49148abd03c63b02026d48121a900d600d858d02a22abc28a8b3b179e078c9a58657053617942828dcf0f46263c36a822d06160132019c033004a1452019c01b01320124005858d02a2001401680d7067e0a549448269063a01d47a680178b1a04f492681e307a9003600d800b02a2012400a92fb001a417400b934d004b0a549444017867e16342f293ef23361e7c11687cd2395003697d80490016163400a8005005a02646e38025269a494c3fd800d002e078c99793051cde56742799468802f035c2fd934d002a00140168a95156e51a449080650992133401a81fd2792107a006c5e5005a3a7476492cb152a2adc2789468801700340058033002e14dc0664033947e102c28a4017801a002c0248015000a00b400b93a51795005e88a9237129614c45e78bcd16761914314400da79a186489991150001002e0248015000a00b406b800b019a4bec88a92370a6217ec9a6820f079219142f28581172e15b2005c0050092005401680d7001628fc18e9115246e14c42fd903922ce427c2f2858101ba3d5c7648e1f055e04f2005c049001600342c08099181248dc603400d80920054002802d0132301c5a19115246e14c46058c090c8a095a005c01b078a054427683fd001600cc00b800d1ecd005e00280150092002c01680d7002e003c01b8c13020600fc028c6011de1005e00d80168067006c002804900160544016826f0b02304c00780370065002e00d815108ee002c0324049802a4b045088c770092271c88a894b0132272c4de89c5150205840434049803600145088247002a00b40a889a5100601244e4857500da014419f89bc8093006c00292c1142200b404c89c500aa09ac007804902ee057202ac01b1322054463b92c11422005402889bd067e1d8c1fe87cd1a6a01f44e5405194224e94960404f8bc217949584037800a05dc1af8d9e805f2634513808f1d59002e005828c804b00140168009052a00bc5c74015802a035c5614023852a094200ac01b02a2035c61680d70132008c00a829b000a27440168037184602bc004804f00a216340128c111ef24e1c02b8e6f00aa2cc44448dc7001e03740fa4055803616340bc805517a9015e00d80d70132274402893871ef23044011858d004a00dc6118009002a0a6c029817917aa3a4c02ac1db243a0ff406487cd02ea01f427887ef1851014e59880850479014606b80231835013e06b89d10046013a01bc023002a035c4e88581004a00dc027c1e3183500de4e881fb0b0200dc38887390f56089c0ee8d1904fe0c2c61493870476094488940378f3e4a1460d402581ae080c02740238132035c4e8817300462e84616402380360094011800b02a2035c23b8bf6804b035c6084023804600540b98cf1000a00b410680371296009201bc01b01ae) (ReplayFast.packedGroup 4 0x40eb80150016001c0a8829b0cae00240018005001a07c4651800f180e1634983801f00a605840a68bc9084a046c19f8fed181614046ed8356801f006c009800103ae0054005800702a2195c002800d194607c40018017019a16341838021001e132426784cd00ca028c0c0934c801f006c0038001001a001400a800b000607c4651865702a2005c066858d1f86003c1444017803e05840a684cd26ee468a003c009000a00b400a800d0096000c00081f119460264009800b03ae2d145a1858d265e007c0298161000e2cea006c1730036000c04c8013002a002c06b801700320c14704815114a230240378c1d060e2544006894b179a2a0404340198046005c0018099002600540058001000a00b406b8581007e4c243fd8b430d6252443cb8a39167601bc0f6834b1296502c00c4017800a00b418580171e6e001401680990006004c00081ed060e00744994023800a00b45a340178616000c04c801300020c1400b8a5103da0c1c4a8801daa5e00ea00bc005005a000496780150016035c00b40038132004c00a800b0002001401680d7063a0bfc63b9343166e00740018173259e57ac00bc581007e07ec0284003800a0054000800b0026035c016831d0132075c9a1801d05fe2cdc63b903700060e8caf540038036001463b800b002a))) (q (ReplayFast.packedGroup 3 0x5a008c01b0cae054400b89c4801f001400080072582000c0068cf103da54bc008400d800e2842004c0070006035c004806f14210026001800101ae003c0f840078006000406b800d03e2001c004800f8c020102004c01b001200140168001000e4b3c0068ca303e2000c04c8013002a002c06b85fb001e0f240a88b471812195c00b400f803600b42c086531de207ec0a88b43002e4cba004c007000200340f88003001600542f0803f0bca010460e40078036000c0008005001a07c465180990016075c00a802d0012054400385e10bca55e46058c15269a163400f805302c2053401a804d2345001e00d80990026) (q (ReplayFast.packedGroup 1 0x328c00885e10bca55e44e5400d800a001c01689a48013006c0038003013200540008005005a035c0048101001a4b040078ca3002226ac4d789a70ca6) (ReplayFast.packedGroup 0 0x70802b000e4b0400480070006026400a800b000200140068a1102e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36180 : (runProg 6 (evenMask 217) (s36180,get4 s36180 0) p36180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h79 h84 h90 h96 h98 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s36180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4071 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,(R Z5162 u84 84),Z940,Z940⟩,⟨Z2047,(R (R Z5629 u32 32) u96 96),Z2047,Z2047⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7132 u28 28),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨Z291,Z4782,Z291,Z291⟩,⟨Z1189,Z5289,Z1189,Z1189⟩,⟨(R u44 Z2248 44),Z5722,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4892,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5388 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2507,Z5845,Z2507,Z2507⟩,⟨Z3489,(R (R Z7689 u28 28) u98 98),Z3489,Z3489⟩⟩,⟨⟨Z689,(R Z5061 u84 84),Z689,Z689⟩,⟨(R u44 Z1829 44),(R (R Z5512 u32 32) u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2673,(R Z6858 u98 98),Z2673,Z2673⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4437 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R Z5189 u84 84),Z983,Z983⟩,⟨Z2083,(R (R Z5645 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u128 Z2913 128),(R Z7178 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4826 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2266 44),Z5759,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z551,Z4932,Z551,Z551⟩,⟨(R u1 Z1663 1),(R Z5406 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,Z5865,Z2570,Z2570⟩,⟨Z3525,(R (R Z7741 u28 28) u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5086 u84 84) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1867 u98 98),Z5556,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2690,Z6888,Z2690,Z2690⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5230,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2145,Z5669,Z2145,Z2145⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4843,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),Z5786,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3373,(R Z7544 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z589,Z4975,Z589,Z589⟩,⟨Z1733,(R (R Z5435 u32 32) u96 96),Z1733,Z1733⟩,⟨Z2632,(R Z6771 u98 98),Z2632,Z2632⟩,⟨Z3611,(R Z7762 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1922 u69 69),(R (R Z5597 u32 32) u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2717 u84 84),Z6927,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3818⟩⟩,⟨⟨⟨Z182,(R (R Z4752 u84 84) u90 90),Z182,Z182⟩,⟨(R Z1123 u94 94),Z5254,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2228,Z5695,Z2228,Z2228⟩,⟨(R u121 Z3046 121),(R Z7359 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4869,Z473,Z473⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5371 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u79 Z2434 79),Z5809,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3420,(R Z7596 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z635,Z5014,Z635,Z635⟩,⟨Z1805,Z5479,Z1805,Z1805⟩,⟨Z2657,(R Z6829 u28 28),Z2657,Z2657⟩,⟨Z3663,(R Z7809 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z877,(R Z5140 u84 84),Z877,Z877⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R Z5613 u32 32) u96 96),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2825,(R Z7043 u28 28),Z2825,Z2825⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4203 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5173 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2054,(R (R Z5633 u32 32) u96 96),Z2054,Z2054⟩,⟨Z2885,(R Z7137 u98 98),Z2885,Z2885⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4789 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1203 u32 32),Z5297,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u44 Z2252 44),Z5735,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u128 Z3245 128),Z7456,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z523,(R (R Z4905 u84 84) u90 90),Z523,Z523⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5393 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2518 57),Z5851,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z7695 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5067 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u44 Z1833 44),(R (R Z5516 u32 32) u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2677,Z6867,Z2677,Z2677⟩,Z3733⟩⟩,⟨⟨⟨Z35,(R (R Z4447 u32 32) u96 96),Z35,Z35⟩,⟨(R Z994 u28 28),(R Z5198 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2112 121),(R (R Z5649 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2923,Z7204,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4830 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R Z5335 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2306,Z5772,Z2306,Z2306⟩,⟨Z3326,Z7515,Z3326,Z3326⟩⟩,⟨⟨(R u44 Z559 44),(R Z4943 u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1700 65),(R Z5410 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5869,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3547,(R (R Z7746 u28 28) u98 98),Z3547,Z3547⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5093 u84 84),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1871,Z5584,Z1871,Z1871⟩,⟨Z2695,Z6892,Z2695,Z2695⟩,Z3784⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4727,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1077,(R (R Z5238 u32 32) u96 96),Z1077,Z1077⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5673,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7270 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,Z4852,Z440,Z440⟩,⟨Z1381,(R Z5354 u90 90),Z1381,Z1381⟩,⟨Z2401,Z5793,Z2401,Z2401⟩,⟨Z3382,Z7566,Z3382,Z3382⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4982 u32 32) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1737,(R (R Z5439 u32 32) u96 96),Z1737,Z1737⟩,⟨Z2638,(R Z6783 u28 28),Z2638,Z2638⟩,⟨Z3633,(R Z7770 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R (R Z5601 u32 32) u96 96),Z1928,Z1928⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4759 u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5268,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2235,Z5700,Z2235,Z2235⟩,⟨(R u121 Z3056 121),Z7389,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z484,Z4874,Z484,Z484⟩,⟨(R u30 Z1449 30),(R Z5375 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u79 Z2446 79),Z5815,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩,⟨⟨(R Z650 u69 69),Z5018,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5496,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2661,Z6837,Z2661,Z2661⟩,⟨Z3675,Z7825,Z3675,Z3675⟩⟩,⟨⟨Z887,(R Z5148 u84 84),Z887,Z887⟩,⟨(R u7 Z1987 7),(R (R Z5617 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2831,(R Z7072 u28 28),Z2831,Z2831⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4369 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5180 u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2068,(R (R Z5637 u32 32) u96 96),Z2068,Z2068⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7150 u98 98),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4796 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5304,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u44 Z2256 44),Z5747,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7465 u98 98),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4914 u84 84),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5397 u90 90),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3509,(R Z7707 u98 98),Z3509,Z3509⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1837,(R (R Z5520 u32 32) u96 96),Z1837,Z1837⟩,⟨Z2681,Z6876,Z2681,Z2681⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4463 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R Z5203 u90 90),Z1044,Z1044⟩,⟨(R u121 Z2121 121),Z5653,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),(R Z7238 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4834 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5342 u32 32) u90 90) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5776,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3335,(R (R Z7523 u28 28) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z574,(R Z4951 u90 90),Z574,Z574⟩,⟨(R Z1706 u98 98),(R Z5415 u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6731,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3568,(R Z7752 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,(R (R Z5589 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2703,Z6896,Z2703,Z2703⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4742,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z5242 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2189,Z5684,Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z7302,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,Z4860,Z456,Z456⟩,⟨Z1389,(R Z5360 u90 90),Z1389,Z1389⟩,⟨Z2409,Z5798,Z2409,Z2409⟩,⟨Z3388,Z7586,Z3388,Z3388⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4986 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1787,Z5447,Z1787,Z1787⟩,⟨Z2645,(R Z6796 u28 28),Z2645,Z2645⟩,⟨Z3641,Z7788,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5605 u32 32) u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2745 u61 61),(R Z6996 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4768 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2239 u108 108),Z5704,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3060 121),(R Z7413 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4882,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1487,(R Z5380 u90 90),Z1487,Z1487⟩,⟨(R u44 Z2461 44),Z5821,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3443,Z7632,Z3443,Z3443⟩⟩,⟨⟨(R u30 Z655 30),Z5027,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u44 Z1820 44),Z5503,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2665,(R Z6843 u28 28),Z2665,Z2665⟩,⟨Z3691,Z7835,Z3691,Z3691⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5152 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5621 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,(R Z7085 u28 28),Z2850,Z2850⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4427 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z5184 u84 84),Z976,Z976⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5641 u32 32) u96 96),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u128 Z2909 128),Z7164,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4807,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5321 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2260 44),Z5754,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7482,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨Z546,(R Z4920 u84 84),Z546,Z546⟩,⟨(R u79 Z1595 79),(R Z5401 u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 Z2550 121),Z5860,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3519,(R Z7736 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5081 u84 84) u90 90),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1854,Z5544,Z1854,Z1854⟩,⟨Z2685,Z6884,Z2685,Z2685⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4523,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,(R (R Z5209 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u121 Z2128 121),Z5663,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),(R Z7252 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4838,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5346 u32 32) u90 90) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z5781,Z2334,Z2334⟩,⟨Z3355,(R Z7529 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z580,Z4964,Z580,Z580⟩,⟨Z1723,(R (R Z5431 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2613,Z6749,Z2613,Z2613⟩,⟨Z3574,(R Z7757 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z811,(R Z5113 u84 84),Z811,Z811⟩,⟨Z1914,(R (R Z5593 u32 32) u96 96),Z1914,Z1914⟩,⟨Z2713,(R Z6907 u28 28),Z2713,Z2713⟩,Z3803⟩⟩,⟨⟨⟨Z163,Z4747,Z163,Z163⟩,⟨Z1103,(R (R Z5246 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u44 Z2198 44),Z5689,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3032 57),Z7340,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z462,Z4865,Z462,Z462⟩,⟨Z1393,(R Z5364 u90 90),Z1393,Z1393⟩,⟨(R Z2425 u15 15),Z5802,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3413,(R Z7591 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z4990 u32 32) u96 96),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1791,Z5472,Z1791,Z1791⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩,⟨Z3647,(R Z7798 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z866,(R Z5133 u84 84),Z866,Z866⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R Z5609 u32 32) u96 96),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7013 u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3835⟩⟩,⟨⟨⟨Z268,Z4775,Z268,Z268⟩,⟨(R u7 Z1146 7),Z5282,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2244 44),Z5711,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u128 Z3115 128),Z7439,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z503,Z4887,Z503,Z503⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5384 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2489,Z5837,Z2489,Z2489⟩,⟨Z3471,(R Z7647 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u30 Z669 30),Z5045,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1825,Z5508,Z1825,Z1825⟩,⟨Z2669,Z6851,Z2669,Z2669⟩,⟨Z3710,Z7847,Z3710,Z3710⟩⟩,⟨⟨Z924,(R Z5156 u84 84),Z924,Z924⟩,⟨Z2041,(R (R Z5625 u32 32) u96 96),Z2041,Z2041⟩,⟨Z2862,Z7102,Z2862,Z2862⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R Z5163 u84 84),Z942,Z942⟩,⟨Z2051,(R (R Z5630 u32 32) u96 96),Z2051,Z2051⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7134 u28 28),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨Z292,Z4783,Z292,Z292⟩,⟨Z1195,Z5292,Z1195,Z1195⟩,⟨(R u44 Z2249 44),Z5729,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),Z4893,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5389 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2509 57),Z5846,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3493,(R Z7690 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R Z699 u94 94),(R Z5063 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1830,(R (R Z5513 u32 32) u96 96),Z1830,Z1830⟩,⟨Z2674,(R Z6860 u98 98),Z2674,Z2674⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4439 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R Z5190 u84 84),Z986,Z986⟩,⟨(R u57 Z2086 57),(R (R Z5646 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,Z7188,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4827 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5330 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2267 44),Z5768,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3322,Z7499,Z3322,Z3322⟩⟩,⟨⟨(R u44 Z553 44),Z4935,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u1 Z1666 1),(R Z5407 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z5866,Z2576,Z2576⟩,⟨Z3534,(R (R Z7742 u28 28) u98 98),Z3534,Z3534⟩⟩,⟨⟨Z758,(R (R Z5087 u84 84) u90 90),Z758,Z758⟩,⟨(R (R Z1868 u98 98) u108 108),Z5563,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2692,Z6889,Z2692,Z2692⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u69 69),(R (R Z5235 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u44 Z2151 44),Z5670,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z2961 121),Z7260,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4845,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1375,Z1375⟩,⟨(R (R Z2345 u110 110) u125 125),Z5787,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3375,Z7555,Z3375,Z3375⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4979 u32 32) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1734,(R (R Z5436 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2634,Z6774,Z2634,Z2634⟩,⟨Z3613,(R Z7766 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5598 u32 32) u96 96),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R Z2718 u84 84),(R Z6936 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3822⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z4754 u84 84),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5255,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2230,Z5696,Z2230,Z2230⟩,⟨(R u121 Z3047 121),(R Z7360 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z477,Z4870,Z477,Z477⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5372 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2439,Z5810,Z2439,Z2439⟩,⟨Z3422,Z7600,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z637 79),Z5015,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5488,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2658,Z6830,Z2658,Z2658⟩,⟨Z3668,(R Z7810 u98 98),Z3668,Z3668⟩⟩,⟨⟨Z879,(R Z5141 u84 84),Z879,Z879⟩,⟨(R u7 Z1981 7),(R (R Z5614 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,Z7048,Z2826,Z2826⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5176 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2055,(R (R Z5634 u32 32) u96 96),Z2055,Z2055⟩,⟨Z2888,Z7140,Z2888,Z2888⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4790 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1205,Z5300,Z1205,Z1205⟩,⟨(R u44 Z2253 44),Z5736,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3263 u125 125),Z7458,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4907 u84 84),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1553,(R Z5394 u90 90),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z5852,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,(R Z7696 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5068 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1834,(R (R Z5517 u32 32) u96 96),Z1834,Z1834⟩,⟨Z2678,Z6869,Z2678,Z2678⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4451 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z996 u28 28),(R Z5199 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2115 121),(R (R Z5650 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 Z2924 128),(R Z7205 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z387,(R (R Z4831 u32 32) u96 96),Z387,Z387⟩,⟨(R u30 Z1293 30),(R Z5336 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2310,Z5773,Z2310,Z2310⟩,⟨Z3327,Z7519,Z3327,Z3327⟩⟩,⟨⟨(R u44 Z561 44),(R Z4946 u90 90),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1701 65),(R Z5411 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5871,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3550,(R (R Z7747 u28 28) u98 98),Z3550,Z3550⟩⟩,⟨⟨(R Z780 u15 15),(R Z5095 u84 84),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1873,Z5585,Z1873,Z1873⟩,⟨Z2697,(R Z6893 u98 98),Z2697,Z2697⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4738 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1078 30),(R (R Z5239 u32 32) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z5678,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R u57 Z3019 57),Z7290,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z443,Z4853,Z443,Z443⟩,⟨Z1384,(R Z5356 u90 90),Z1384,Z1384⟩,⟨Z2402,Z5794,Z2402,Z2402⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4983 u32 32) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1738,(R (R Z5440 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2642,Z6788,Z2642,Z2642⟩,⟨Z3635,(R Z7771 u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R (R Z5602 u32 32) u96 96),Z1931,Z1931⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6992 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R Z4761 u84 84),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2236 u108 108),Z5701,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3057 121),Z7390,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z487 u90 90),Z4875,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1458,(R Z5376 u90 90),Z1458,Z1458⟩,⟨(R Z2448 u103 103),Z5816,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3428,Z7625,Z3428,Z3428⟩⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨(R (R Z1817 u67 67) u103 103),Z5498,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2662,(R Z6839 u28 28),Z2662,Z2662⟩,⟨Z3677,Z7830,Z3677,Z3677⟩⟩,⟨⟨Z897,(R Z5149 u84 84),Z897,Z897⟩,⟨(R u7 Z1990 7),(R (R Z5618 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2833,Z7077,Z2833,Z2833⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4371 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R Z5181 u84 84),Z971,Z971⟩,⟨Z2070,(R (R Z5638 u32 32) u96 96),Z2070,Z2070⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7151 u98 98),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4797 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5307,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u44 Z2257 44),Z5750,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7466 u98 98),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z535,(R Z4915 u84 84),Z535,Z535⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5398 u90 90),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u121 Z2544 121),Z5856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3512,(R (R Z7733 u28 28) u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5078 u84 84) u90 90),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u44 Z1838 44),Z5527,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2682,Z6877,Z2682,Z2682⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4467 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R Z5204 u90 90),Z1046,Z1046⟩,⟨(R u121 Z2123 121),Z5655,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),(R Z7248 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z410,(R (R Z4835 u32 32) u96 96),Z410,Z410⟩,⟨Z1341,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z5777,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,(R Z7524 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z575,(R (R Z4953 u32 32) u96 96),Z575,Z575⟩,⟨Z1715,(R Z5416 u90 90),Z1715,Z1715⟩,⟨(R (R Z2610 u98 98) u122 122),Z6733,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3569,(R Z7753 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z791 79),(R Z5106 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1902,(R (R Z5590 u32 32) u96 96),Z1902,Z1902⟩,⟨Z2704,Z6898,Z2704,Z2704⟩,Z3799⟩⟩,⟨⟨⟨Z141,Z4743,Z141,Z141⟩,⟨(R u30 Z1087 30),(R (R Z5243 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u44 Z2191 44),Z5686,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u57 Z3029 57),(R Z7310 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z458,Z4861,Z458,Z458⟩,⟨Z1390,(R Z5361 u90 90),Z1390,Z1390⟩,⟨Z2413,Z5799,Z2413,Z2413⟩,⟨Z3390,(R Z7588 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4987 u32 32) u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1788,Z5462,Z1788,Z1788⟩,⟨Z2646,Z6801,Z2646,Z2646⟩,⟨Z3642,Z7789,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R Z5127 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5606 u32 32) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2757,(R Z6998 u28 28),Z2757,Z2757⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4771 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5277,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2240 u108 108),Z5705,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,Z7418,Z3071,Z3071⟩⟩,⟨⟨(R Z491 u90 90),Z4883,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,(R Z5381 u90 90),Z1490,Z1490⟩,⟨Z2463,Z5827,Z2463,Z2463⟩,⟨Z3445,(R Z7633 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z657,Z5037,Z657,Z657⟩,⟨Z1821,Z5505,Z1821,Z1821⟩,⟨Z2666,(R Z6845 u28 28),Z2666,Z2666⟩,⟨Z3692,Z7836,Z3692,Z3692⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5153 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5622 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z7090,Z2852,Z2852⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4429 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,(R Z5185 u84 84),Z977,Z977⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5642 u32 32) u96 96),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2910,Z7165,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4813 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5324 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2261 44),Z5755,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3317,Z7486,Z3317,Z3317⟩⟩,⟨⟨Z547,(R (R Z4924 u32 32) u96 96),Z547,Z547⟩,⟨(R u79 Z1598 79),(R Z5402 u90 90),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 Z2551 121),Z5861,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3521,(R Z7738 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5082 u84 84) u90 90),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1863,Z5547,Z1863,Z1863⟩,⟨Z2686,Z6885,Z2686,Z2686⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4539,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,(R (R Z5222 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2131,Z5665,Z2131,Z2131⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7254 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4839,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z5782,Z2336,Z2336⟩,⟨Z3357,(R Z7530 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z583,(R (R Z4966 u32 32) u96 96),Z583,Z583⟩,⟨Z1724,(R (R Z5432 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2619,Z6750,Z2619,Z2619⟩,⟨Z3575,(R Z7758 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5115 u32 32) u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5594 u32 32) u96 96),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R Z2714 u84 84),Z6920,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3805⟩⟩,⟨⟨⟨Z164,Z4749,Z164,Z164⟩,⟨Z1105,Z5248,Z1105,Z1105⟩,⟨Z2204,Z5691,Z2204,Z2204⟩,⟨(R u57 Z3033 57),(R Z7353 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z464,Z4866,Z464,Z464⟩,⟨Z1430,(R Z5365 u90 90),Z1430,Z1430⟩,⟨(R Z2426 u15 15),Z5803,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3415,(R Z7592 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z629 79),Z4992,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1793,Z5474,Z1793,Z1793⟩,⟨Z2652,Z6809,Z2652,Z2652⟩,⟨Z3649,(R Z7801 u98 98),Z3649,Z3649⟩⟩,⟨⟨Z868,(R Z5135 u84 84),Z868,Z868⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z5610 u32 32) u96 96),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7014 u98 98),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3837⟩⟩,⟨⟨⟨Z269,Z4776,Z269,Z269⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2245 44),Z5715,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7444 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z514 u15 15),Z4888,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5385 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u128 Z2490 128),Z5838,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3472,(R Z7649 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z679,Z5046,Z679,Z679⟩,⟨(R u44 Z1826 44),(R (R Z5509 u32 32) u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2670,Z6854,Z2670,Z2670⟩,⟨Z3713,Z7848,Z3713,Z3713⟩⟩,⟨⟨Z926,(R Z5158 u84 84),Z926,Z926⟩,⟨Z2042,(R (R Z5626 u32 32) u96 96),Z2042,Z2042⟩,⟨(R Z2872 u103 103),Z7123,(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4187 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R Z5164 u84 84),Z943,Z943⟩,⟨Z2052,(R (R Z5631 u32 32) u96 96),Z2052,Z2052⟩,⟨Z2878,(R Z7135 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z293,(R (R (R Z4786 u32 32) u90 90) u96 96),Z293,Z293⟩,⟨Z1198,Z5293,Z1198,Z1198⟩,⟨(R u44 Z2250 44),Z5732,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7451 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z520 79),Z4895,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5390 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2512 57),Z5848,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,(R Z7692 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5064 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1831,(R (R Z5514 u32 32) u96 96),Z1831,Z1831⟩,⟨Z2675,(R Z6861 u98 98),Z2675,Z2675⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4443 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R Z5191 u84 84),Z989,Z989⟩,⟨(R u57 Z2089 57),(R (R Z5647 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2921 128),(R Z7192 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4828 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5331 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2268 44),Z5769,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3323,(R Z7512 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u1 Z1672 1),(R Z5408 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5867,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3545,(R (R Z7743 u28 28) u98 98),Z3545,Z3545⟩⟩,⟨⟨Z769,(R (R (R Z5089 u32 32) u84 84) u96 96),Z769,Z769⟩,⟨(R Z1869 u108 108),Z5574,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2693,Z6890,Z2693,Z2693⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5236 u32 32) u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5671,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7262,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4846,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R Z5352 u90 90),Z1376,Z1376⟩,⟨(R (R Z2346 u110 110) u125 125),Z5788,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3376,Z7559,Z3376,Z3376⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4980 u32 32) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1735,(R (R Z5437 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2635,Z6777,Z2635,Z2635⟩,⟨Z3620,(R Z7767 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R (R Z5599 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2719,Z6941,Z2719,Z2719⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R (R Z4755 u32 32) u84 84) u96 96),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5261,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2232,Z5698,Z2232,Z2232⟩,⟨(R u121 Z3048 121),(R Z7372 u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z479,Z4871,Z479,Z479⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5373 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u79 Z2440 79),Z5812,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3424,Z7603,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z641 79),Z5016,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5491,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2659,(R Z6831 u98 98),Z2659,Z2659⟩,⟨Z3671,(R Z7811 u98 98),Z3671,Z3671⟩⟩,⟨⟨Z882,(R Z5142 u84 84),Z882,Z882⟩,⟨(R u7 Z1984 7),(R (R Z5615 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,(R Z7058 u28 28),Z2827,Z2827⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4311 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5177 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2056,(R (R Z5635 u32 32) u96 96),Z2056,Z2056⟩,⟨Z2897,(R Z7147 u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z305 7),(R Z4792 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u32 32),Z5302,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u44 Z2254 44),Z5741,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7459,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1566,(R Z5395 u90 90),Z1566,Z1566⟩,⟨(R u121 Z2538 121),Z5853,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,Z7700,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5070 u84 84),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u44 Z1835 44),(R (R Z5518 u32 32) u96 96),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2679,Z6872,Z2679,Z2679⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4455 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5201 u90 90),Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R (R Z5651 u32 32) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2927 u118 118),Z7213,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4832 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1294 30),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5774,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,Z7520,Z3328,Z3328⟩⟩,⟨⟨(R u44 Z564 44),(R Z4947 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1703 65),(R Z5412 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z5872,Z2590,Z2590⟩,⟨Z3564,(R Z7749 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5096 u84 84),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1879,(R (R Z5587 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2698,Z6894,Z2698,Z2698⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4740,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5240 u32 32) u96 96),Z1079,Z1079⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5679,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u57 Z3020 57),Z7295,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z452,Z4856,Z452,Z452⟩,⟨Z1385,(R Z5358 u90 90),Z1385,Z1385⟩,⟨Z2404,Z5796,Z2404,Z2404⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R Z4984 u32 32) u96 96),Z599,Z599⟩,⟨Z1765,(R (R Z5441 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2643,Z6793,Z2643,Z2643⟩,⟨Z3637,(R Z7774 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R (R Z5603 u32 32) u96 96),Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6993 u28 28) u98 98),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5271,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2237 u108 108),Z5702,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3058 121),(R Z7401 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z488,Z4876,Z488,Z488⟩,⟨Z1461,(R Z5377 u90 90),Z1461,Z1461⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3430,Z7630,Z3430,Z3430⟩⟩,⟨⟨Z653,Z5020,Z653,Z653⟩,⟨Z1818,Z5500,Z1818,Z1818⟩,⟨Z2663,(R (R Z6840 u28 28) u98 98),Z2663,Z2663⟩,⟨Z3689,Z7831,Z3689,Z3689⟩⟩,⟨⟨Z909,(R Z5150 u84 84),Z909,Z909⟩,⟨(R u7 Z1992 7),(R (R Z5619 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,Z7079,Z2836,Z2836⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4421 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R Z5182 u84 84),Z973,Z973⟩,⟨Z2073,(R (R Z5639 u32 32) u96 96),Z2073,Z2073⟩,⟨(R Z2903 u64 64),Z7158,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4798 u90 90),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R Z5314 u32 32) u90 90) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u44 Z2258 44),Z5751,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7480,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4916 u84 84),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u79 Z1591 79),(R Z5399 u90 90),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 Z2547 121),Z5857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3515,(R Z7734 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5079 u84 84) u90 90),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1850,Z5541,Z1850,Z1850⟩,⟨Z2683,Z6881,Z2683,Z2683⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4473,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R Z5205 u90 90),Z1049,Z1049⟩,⟨(R u121 Z2125 121),Z5656,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),(R (R Z7249 u28 28) u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4836 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1358,Z1358⟩,⟨(R Z2321 u61 61),Z5779,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,(R Z7526 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z577,Z4959,Z577,Z577⟩,⟨Z1718,(R Z5417 u90 90),Z1718,Z1718⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6738 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3570,(R Z7754 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z797,(R Z5110 u84 84),Z797,Z797⟩,⟨Z1903,(R (R Z5591 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2706,Z6899,Z2706,Z2706⟩,Z3800⟩⟩,⟨⟨⟨Z160,Z4744,Z160,Z160⟩,⟨Z1088,(R (R Z5244 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u44 Z2194 44),Z5687,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3030 57),(R Z7322 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,Z4862,Z459,Z459⟩,⟨Z1391,(R Z5362 u90 90),Z1391,Z1391⟩,⟨Z2415,Z5800,Z2415,Z2415⟩,⟨Z3410,(R (R Z7589 u28 28) u98 98),Z3410,Z3410⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4988 u32 32) u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1789,Z5468,Z1789,Z1789⟩,⟨Z2647,Z6804,Z2647,Z2647⟩,⟨Z3644,Z7794,Z3644,Z3644⟩⟩,⟨⟨Z859,(R Z5128 u84 84),Z859,Z859⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5607 u32 32) u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2761,(R Z6999 u28 28),Z2761,Z2761⟩,Z3831⟩⟩,⟨⟨⟨Z247,Z4772,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5278,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2241,Z5706,Z2241,Z2241⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7424 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z492 u90 90),Z4884,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5382 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2472 44),Z5830,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3469,(R Z7643 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z663,Z5040,Z663,Z663⟩,⟨Z1822,Z5506,Z1822,Z1822⟩,⟨Z2667,(R Z6846 u28 28),Z2667,Z2667⟩,⟨Z3696,Z7840,Z3696,Z3696⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5154 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5623 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2853,Z7093,Z2853,Z2853⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4431 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R Z5186 u84 84),Z980,Z980⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5643 u32 32) u96 96),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2911,Z7170,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z338 7),Z4817,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5325 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2262 44),Z5756,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3318,Z7488,Z3318,Z3318⟩⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5403 u90 90),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2556,Z5862,Z2556,Z2556⟩,⟨Z3522,(R Z7739 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5083 u84 84) u90 90),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5552,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2687,Z6886,Z2687,Z2687⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4551,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,Z5225,Z1067,Z1067⟩,⟨Z2136,Z5666,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z7255 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4840,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1369,Z1369⟩,⟨Z2339,Z5783,Z2339,Z2339⟩,⟨Z3359,Z7534,Z3359,Z3359⟩⟩,⟨⟨Z584,Z4969,Z584,Z584⟩,⟨Z1726,(R (R Z5433 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2620,(R Z6754 u28 28),Z2620,Z2620⟩,⟨Z3606,(R Z7760 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5595 u32 32) u96 96),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R Z2715 u84 84),(R Z6922 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3806⟩⟩,⟨⟨⟨Z165,Z4750,Z165,Z165⟩,⟨Z1108,Z5249,Z1108,Z1108⟩,⟨Z2207,Z5692,Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R (R Z7354 u28 28) u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z467,Z4867,Z467,Z467⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5366 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2428,Z5805,Z2428,Z2428⟩,⟨Z3417,(R Z7594 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z631,Z4995,Z631,Z631⟩,⟨Z1794,Z5475,Z1794,Z1794⟩,⟨Z2655,Z6813,Z2655,Z2655⟩,⟨Z3651,(R Z7803 u98 98),Z3651,Z3651⟩⟩,⟨⟨Z873,(R Z5136 u84 84),Z873,Z873⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5611 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7034,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3839⟩⟩,⟨⟨⟨Z270,Z4777,Z270,Z270⟩,⟨(R u7 Z1149 7),Z5285,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2246 44),Z5718,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3211,(R (R Z7445 u28 28) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z515 u15 15),Z4889,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1499 u125 125),(R Z5386 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u128 Z2500 128),Z5842,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3475,Z7685,Z3475,Z3475⟩⟩,⟨⟨Z680,(R Z5059 u84 84),Z680,Z680⟩,⟨(R u44 Z1827 44),(R (R Z5510 u32 32) u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2671,(R Z6856 u98 98),Z2671,Z2671⟩,⟨Z3725,Z7852,Z3725,Z3725⟩⟩,⟨⟨Z935,(R Z5159 u84 84),Z935,Z935⟩,⟨Z2044,(R (R Z5627 u32 32) u96 96),Z2044,Z2044⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7128 u28 28),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4201 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R Z5172 u84 84),Z958,Z958⟩,⟨Z2053,(R (R Z5632 u32 32) u96 96),Z2053,Z2053⟩,⟨Z2884,(R Z7136 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4787 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1201,Z5296,Z1201,Z1201⟩,⟨(R u44 Z2251 44),Z5733,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7452 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z522,(R Z4904 u84 84),Z522,Z522⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5391 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2516 57),Z5850,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,(R Z7694 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5066 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u44 Z1832 44),(R (R Z5515 u32 32) u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2676,Z6864,Z2676,Z2676⟩,Z3732⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4445 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z992 u28 28),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2095 57),(R (R Z5648 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2922 128),Z7197,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4829 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5334 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z5771,Z2295,Z2295⟩,⟨Z3325,(R Z7514 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z557,(R Z4942 u90 90),Z557,Z557⟩,⟨(R u65 Z1698 65),(R Z5409 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5868,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3546,(R (R Z7745 u28 28) u98 98),Z3546,Z3546⟩⟩,⟨⟨Z771,(R Z5092 u84 84),Z771,Z771⟩,⟨(R (R Z1870 u98 98) u108 108),Z5575,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2694,(R Z6891 u28 28),Z2694,Z2694⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5237 u32 32) u96 96),Z1076,Z1076⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z5672,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2963 121),(R Z7269 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4849,Z436,Z436⟩,⟨Z1378,(R Z5353 u90 90),Z1378,Z1378⟩,⟨(R Z2347 u125 125),Z5790,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3380,Z7564,Z3380,Z3380⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4981 u32 32) u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1736,(R (R Z5438 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2637,Z6779,Z2637,Z2637⟩,⟨Z3632,(R Z7768 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R (R Z5600 u32 32) u96 96),Z1925,Z1925⟩,⟨Z2735,Z6957,Z2735,Z2735⟩,Z3824⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4758 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5262,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2233,Z5699,Z2233,Z2233⟩,⟨(R u121 Z3055 121),(R Z7375 u98 98),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z481,Z4873,Z481,Z481⟩,⟨Z1447,(R Z5374 u90 90),Z1447,Z1447⟩,⟨(R u79 Z2443 79),Z5814,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3425,(R Z7607 u98 98),Z3425,Z3425⟩⟩,⟨⟨Z644,Z5017,Z644,Z644⟩,⟨(R Z1815 u67 67),Z5492,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2660,Z6834,Z2660,Z2660⟩,⟨Z3672,(R Z7815 u98 98),Z3672,Z3672⟩⟩,⟨⟨Z885,(R Z5144 u84 84),Z885,Z885⟩,⟨(R u7 Z1986 7),(R (R Z5616 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2830,Z7063,Z2830,Z2830⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4319 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5178 u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2067,(R (R Z5636 u32 32) u96 96),Z2067,Z2067⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7149 u98 98),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4793 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5303,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u44 Z2255 44),Z5744,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7463 u98 98),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z529,(R Z4911 u84 84),Z529,Z529⟩,⟨Z1571,(R Z5396 u90 90),Z1571,Z1571⟩,⟨(R u121 Z2541 121),Z5854,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,Z7703,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5072 u84 84),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u44 Z1836 44),(R (R Z5519 u32 32) u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2680,Z6875,Z2680,Z2680⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4459 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R Z5202 u90 90),Z1028,Z1028⟩,⟨(R u121 Z2119 121),(R (R Z5652 u32 32) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),(R Z7217 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4833 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5775,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3333,(R Z7522 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z573,(R Z4948 u90 90),Z573,Z573⟩,⟨(R u65 Z1704 65),(R Z5414 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z6713,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3566,(R Z7751 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z785 79),(R Z5097 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1893,(R (R Z5588 u32 32) u96 96),Z1893,Z1893⟩,⟨Z2700,Z6895,Z2700,Z2700⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4741,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1081 30),(R (R Z5241 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z5680,(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3021 57),(R Z7297 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z453,Z4859,Z453,Z453⟩,⟨Z1388,(R Z5359 u90 90),Z1388,Z1388⟩,⟨Z2407,Z5797,Z2407,Z2407⟩,⟨Z3386,Z7579,Z3386,Z3386⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4985 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1773,(R (R Z5442 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2644,Z6795,Z2644,Z2644⟩,⟨Z3639,Z7779,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5604 u32 32) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6995 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4766 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5274,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2238 u108 108),Z5703,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3059 121),Z7409,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z489 u90 90),Z4877,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1485,(R Z5378 u90 90),Z1485,Z1485⟩,⟨(R u44 Z2459 44),Z5820,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3441,Z7631,Z3441,Z3441⟩⟩,⟨⟨Z654,Z5022,Z654,Z654⟩,⟨Z1819,Z5502,Z1819,Z1819⟩,⟨Z2664,(R Z6841 u28 28),Z2664,Z2664⟩,⟨Z3690,Z7834,Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5151 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5620 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z7080,Z2848,Z2848⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4423 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z974,(R Z5183 u84 84),Z974,Z974⟩,⟨(R Z2077 u103 103),(R (R Z5640 u32 32) u96 96),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7160,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4800 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5318 u90 90),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u44 Z2259 44),Z5752,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7481,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4918 u84 84),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1592,(R Z5400 u90 90),Z1592,Z1592⟩,⟨(R u121 Z2548 121),Z5859,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,(R Z7735 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5080 u84 84) u90 90),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1851,Z5542,Z1851,Z1851⟩,⟨Z2684,Z6883,Z2684,Z2684⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4485,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R Z5207 u90 90),Z1054,Z1054⟩,⟨(R u121 Z2126 121),Z5661,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),(R Z7250 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4837 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5345 u32 32) u90 90) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,Z5780,Z2332,Z2332⟩,⟨Z3353,(R Z7528 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z578,Z4962,Z578,Z578⟩,⟨Z1720,(R (R Z5418 u32 32) u96 96),Z1720,Z1720⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6743,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3572,(R Z7756 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5111 u84 84),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1905,(R (R Z5592 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2709,Z6900,Z2709,Z2709⟩,Z3801⟩⟩,⟨⟨⟨Z162,Z4745,Z162,Z162⟩,⟨(R Z1099 u54 54),(R (R Z5245 u32 32) u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u44 Z2196 44),Z5688,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3031 57),Z7338,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z461,Z4863,Z461,Z461⟩,⟨Z1392,(R Z5363 u90 90),Z1392,Z1392⟩,⟨(R Z2423 u15 15),Z5801,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3412,(R Z7590 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z4989 u32 32) u96 96),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1790,Z5471,Z1790,Z1790⟩,⟨Z2649,Z6807,Z2649,Z2649⟩,⟨Z3645,Z7796,Z3645,Z3645⟩⟩,⟨⟨Z864,(R Z5132 u84 84),Z864,Z864⟩,⟨Z1954,(R (R Z5608 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2764,(R Z7011 u98 98),Z2764,Z2764⟩,Z3833⟩⟩,⟨⟨⟨Z267,Z4774,Z267,Z267⟩,⟨(R u7 Z1145 7),Z5279,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2243 44),Z5707,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u128 Z3102 128),(R Z7434 u28 28),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z493,Z4886,Z493,Z493⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5383 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u128 Z2488 128),Z5836,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3470,(R (R Z7644 u28 28) u98 98),Z3470,Z3470⟩⟩,⟨⟨(R u30 Z666 30),Z5044,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u44 Z1823 44),Z5507,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2668,(R Z6847 u28 28),Z2668,Z2668⟩,⟨Z3708,Z7846,Z3708,Z3708⟩⟩,⟨⟨Z917,(R Z5155 u84 84),Z917,Z917⟩,⟨Z2030,(R (R Z5624 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2856,(R Z7097 u28 28),Z2856,Z2856⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4435 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z5187 u84 84),Z982,Z982⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5644 u32 32) u96 96),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u128 Z2912 128),Z7172,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4819,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z5326 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2264 44),Z5758,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3319,Z7490,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z550 44),Z4931,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1659,(R Z5405 u90 90),Z1659,Z1659⟩,⟨Z2560,Z5864,Z2560,Z2560⟩,⟨Z3524,(R Z7740 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5085 u84 84) u90 90),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5555,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2689,Z6887,Z2689,Z2689⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4587,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5229,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u44 Z2138 44),Z5667,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u121 Z2956 121),(R Z7256 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4842,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1370,Z1370⟩,⟨(R (R Z2342 u110 110) u125 125),Z5785,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3372,(R Z7541 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z586,Z4970,Z586,Z586⟩,⟨Z1729,(R (R Z5434 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2623,Z6759,Z2623,Z2623⟩,⟨Z3610,(R Z7761 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u69 69) u103 103),(R (R Z5596 u32 32) u96 96),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R Z2716 u84 84),Z6926,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3808⟩⟩,⟨⟨⟨Z166,(R Z4751 u84 84),Z166,Z166⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z2226,Z5693,Z2226,Z2226⟩,⟨(R u121 Z3045 121),(R Z7357 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z470,Z4868,Z470,Z470⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5370 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u79 Z2431 79),Z5806,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3418,(R Z7595 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z632,Z5012,Z632,Z632⟩,⟨Z1799,Z5477,Z1799,Z1799⟩,⟨Z2656,Z6816,Z2656,Z2656⟩,⟨Z3661,(R Z7806 u98 98),Z3661,Z3661⟩⟩,⟨⟨Z875,(R Z5138 u84 84),Z875,Z875⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z5612 u32 32) u96 96),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7038,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3841⟩⟩,⟨⟨⟨Z290,Z4778,Z290,Z290⟩,⟨Z1182,Z5288,Z1182,Z1182⟩,⟨(R u44 Z2247 44),Z5719,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3231,(R Z7446 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z517,Z4891,Z517,Z517⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5844,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3488,(R Z7688 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z683,(R (R (R Z5060 u32 32) u84 84) u96 96),Z683,Z683⟩,⟨Z1828,(R (R Z5511 u32 32) u96 96),Z1828,Z1828⟩,⟨Z2672,(R Z6857 u98 98),Z2672,Z2672⟩,Z3726⟩,⟨⟨Z938,(R Z5160 u84 84),Z938,Z938⟩,⟨Z2046,(R (R Z5628 u32 32) u96 96),Z2046,Z2046⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7130 u28 28),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R (R Z3999 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36180 ok36180)
