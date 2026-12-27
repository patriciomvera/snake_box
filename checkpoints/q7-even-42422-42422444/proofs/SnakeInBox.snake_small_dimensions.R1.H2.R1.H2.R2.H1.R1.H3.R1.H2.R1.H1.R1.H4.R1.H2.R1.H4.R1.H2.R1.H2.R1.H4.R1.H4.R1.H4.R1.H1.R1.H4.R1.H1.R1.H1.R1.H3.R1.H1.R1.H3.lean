import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27698 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 88521223381137) (lf 8855464061865049227292) (lf 88521223381137) (lf 88521223381137)) (node (lf 7896134315035445444742) (lf 134701583761450) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 765696602806763546) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 837768496066019380) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 963869284760207412) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 720650714149552136) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 5906235440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 119856096591962) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574676) (lf 9150539933640156676168) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804653068439) (lf 8191048000041778364428) (lf 135804653068439) (lf 135804653068439)) (lf 69826438225983)) (node (node (lf 84628054144109948558278664) (lf 8855392002071987912728) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12819325103) (lf 1008923972731666518) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 8191120062033862934548) (lf 69825364418639) (lf 69825364418639)) (lf 3260721))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 9150485875051465343020) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 134703462613062) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 999883785980543002) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 1008906381418037302) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 9150422830154240180278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 882780300735184904) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 130849266335800) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235077) (lf 131949851967499) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322647) (lf 9150611991234194735176) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106505241) (lf 765688909446594572) (lf 48934106505241) (lf 48934106505241)) (lf 3227913)) (node (node (lf 50031738724379) (lf 8855446045267516456984) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 1026943868799320160) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 891794095985967124) (lf 53332287299617) (lf 53332287299617)) (lf 3309881))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 1026915281496997932) (lf 12148121765) (lf 12148121765)) (node (lf 13490503816) (lf 7231754255613330292744) (lf 13490503816) (lf 13490503816)) (node (lf 129757540335786) (lf 90165859450916) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433745) (lf 1117002667811340360) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 9150566945342316298294) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 6124985642184786214924) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 108858631192646) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 8855211858086892765208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814629418) (lf 1026932873683042380) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 855760900920426508) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326231)) (node (node (lf 18143888187405) (lf 8855211860285916020764) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747322053) (lf 1103458883646619656) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892579) (lf 765694407004733462) (lf 1892579) (lf 1892579)) (lf 3293511))) (node (node (node (lf 1122313) (lf 963856091224653852) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 7822320306140008218676) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 675614714654539784) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 93462246850602) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436088337) (lf 1008922871206674443) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 954865384040333370) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 675616913140924428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121032793)) (node (node (lf 13745439023113) (lf 819738703521300504) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 8855446078252865290324) (lf 12685107357) (lf 12685107357)) (node (lf 15101305051) (lf 693635712381304852) (lf 15101305051) (lf 15101305051)) (lf 3211559)) (node (node (lf 2214846491) (lf 9150485866255372320796) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 1103475377126588436) (lf 47833655337027) (lf 47833655337027)) (node (lf 9003074083391570215076) (lf 82469278318614) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 9150620974244193681436) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 16442327088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 84666153828378) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 1026919680415924276) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 9150593965840568942644) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8781397851398063046664) (lf 6375989323) (lf 6375989323)) (node (lf 16175186156) (lf 104459510726712) (lf 16175186156) (lf 16175186156))) (node (node (lf 29139004497941) (lf 1117015860944044043) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638441930775) (lf 8412679177889687191624) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951382) (lf 7010483400919983849484) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040481)) (node (node (lf 88520954929301) (lf 8265105198911463276568) (lf 88520954929301) (lf 88520954929301)) (node (lf 1556668) (lf 1080981566769725526) (lf 1556668) (lf 1556668)) (node (lf 123710025162959) (lf 999880487445331988) (lf 123710025162959) (lf 123710025162959)) (lf 3391797))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 918828890439909420) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 134703731245130) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860028488) (lf 87967910002720) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7527046286980976582794) (lf 954865384912748602) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877763625100) (lf 9150485880549023481910) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 101553310987325458780586000) (lf 8191246156226359771144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 130849266532408) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 136348771008632) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161174) (lf 1035937873914544200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332377) (lf 76972793659404) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 120407060603027) (lf 8855464059666025971736) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 1080987064327864416) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095008) (lf 81370840498196) (lf 123709958095008) (lf 123709958095008)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 954846693215076376) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 1116987274044571692) (lf 15369412773) (lf 15369412773)) (node (lf 12175202411205714526218) (lf 630578720528236552) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1941709) (lf 90165859516452) (lf 1941709) (lf 1941709))) (node (node (lf 1695879) (lf 981896878281670732) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1008906380545622070) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 7010429357724455305228) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 6980042832) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 8412526029114077249560) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559979) (lf 1117004866230616140) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350219) (lf 909804096448970764) (lf 122610379350219) (lf 122610379350219)) (lf 3195163)) (node (node (lf 1279039888305586188) (lf 8412526031313100505116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111478853765) (lf 1103489669972656136) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859747) (lf 82468741251094) (lf 1859747) (lf 1859747)) (lf 3195211))) (node (node (node (lf 9740205143287027277830) (lf 1116978477548142603) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8486322024707295297670) (lf 900818889976905780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 675614716265152520) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194287) (lf 999892582073237546) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 116557561708628) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 9150620990736868098106) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 7453160222693544607756) (lf 52232775720983) (lf 52232775720983)) (lf 13872496543862660726840)) (node (node (lf 31338296188951) (lf 7896107267041817853976) (lf 31338296188951) (lf 31338296188951)) (node (lf 12685058221) (lf 8855464092651374805076) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 738671705970737172) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 2080595991) (lf 8855392004271011168284) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 1103490770289606676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 1071939182068957206) (lf 61029942616135) (lf 61029942616135)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 15100813465) (lf 1116978477951549468) (lf 15100813465) (lf 15100813465)) (node (lf 57729259987013) (lf 134703462531128) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 909811792090693658) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42334217805837) (lf 1116991672963498036) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 891787497708126216) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 107758045659192) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1117018059967332363) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 8265123239698251857992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 738667310608580620) (lf 53332287348821) (lf 53332287348821)) (lf 3187075)) (node (node (lf 720660063086346376) (lf 9150548914451132366872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1540256) (lf 1026940570264436826) (lf 1540256) (lf 1540256)) (node (lf 123160269373646) (lf 81369229623316) (lf 123160269373646) (lf 123160269373646)) (lf 3522869))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 9150539918246993887276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 134705073340504) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906463915) (lf 7453250307880231714852) (lf 15906463915) (lf 15906463915))) (node (node (lf 647185) (lf 1116994971498381370) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 918834387998048310) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 74772696924168) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 107758045757508) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7822230220957885309074) (lf 8412417942723020161048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 66524279136309) (lf 8855392030659290234956) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 909804095509299212) (lf 66526963769417) (lf 66526963769417)) (lf 3244303)) (node (node (lf 981870491076804746) (lf 9150620972045170425880) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042054213) (lf 1035953267077333092) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 720658410730946582) (lf 1859683) (lf 1859683)) (lf 3309887))) (node (node (node (lf 73735) (lf 1026904287253135384) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 8264961099116549947444) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 7231790284410349322248) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 8191246171619522560036) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 1080976068271767563) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 9150620988537844842550) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522515988) (lf 666609716033650700) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 1071978764487688286) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 810731504266543128) (lf 118209782145171) (lf 118209782145171)) (node (lf 855787295844221098) (lf 8855401042256591503444) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066955) (lf 7305586274501646270484) (lf 122610245066955) (lf 122610245066955)) (lf 3490077)) (node (node (lf 103914654638221) (lf 810733703289798684) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182341) (lf 134699302060040) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 8191210135125922136086) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490125))) (node (node (node (lf 13490004101) (lf 1008900880973791243) (lf 13490004101) (lf 13490004101)) (node (lf 11141415048) (lf 8412670159695316156468) (lf 11141415048) (lf 11141415048)) (node (lf 112713566560397) (lf 8781325793804024987656) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 93464394399786) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 117657073336406) (lf 1812127763) (lf 1812127763)) (node (lf 31339638579237) (lf 8265060189303468556360) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 675616916899020812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007261)) (node (node (lf 48932092846103) (lf 900803496814116888) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638576148527) (lf 9150621005030519259220) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 8191093040436098662420) (lf 14832803997) (lf 14832803997)) (lf 3375405)) (node (node (lf 6375596055) (lf 9150548916650155622428) (lf 6375596055) (lf 6375596055)) (node (lf 118210990497987) (lf 1103512760522489876) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029808136231) (lf 7231844337501482516506) (lf 61029808136231) (lf 61029808136231)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 8855256905078282829868) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 134706147213368) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243913) (lf 84669375119386) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 86321394720901) (lf 918834388870463542) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460059301) (lf 1035926878798266420) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 7305793433487435923464) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 111056043720760) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 1117019160754192486) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 9150593976835685220424) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 765688906225369100) (lf 53332287348809) (lf 53332287348809)) (lf 3318163)) (node (node (lf 87971199107208) (lf 9150566928849641881624) (lf 87971199107208) (lf 87971199107208)) (node (lf 5033746499) (lf 1080983765792981082) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 855765298966937620) (lf 53332690018385) (lf 53332690018385)) (lf 3178809))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 963864886713696300) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490503876) (lf 5460866824533992112136) (lf 13490503876) (lf 13490503876)) (node (lf 15235375275) (lf 765702103586127908) (lf 15235375275) (lf 15235375275))) (node (node (lf 647215) (lf 1008916274136809483) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 9150539923744552026166) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 5534689831825006821388) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 108857557385286) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 702645113209454616) (lf 1237015) (lf 1237015)) (node (lf 1405189058262908952) (lf 9150593979034708475980) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 103972048106303450790821912) (lf 76972793724940) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162391)) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 9150666050922397696102) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 747680005273993238) (lf 15504023779) (lf 15504023779)) (lf 3162439))) (node (node (node (lf 1122439) (lf 819740903416971292) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 9150404814656219037748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 666607518621007880) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 8191210143922015158310) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 112158642372619) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 9150485882748046737466) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 8781316788803793485836) (lf 117112149942421) (lf 117112149942421)) (lf 16577781943)) (node (node (lf 963870386017198214) (lf 8264961083723387158552) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 855786745484361882) (lf 9150566961834990714964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 6051225691885624573972) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)) (node (node (lf 8117414157133615939732) (lf 819740902544556060) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670170696942895236) (lf 134699570036748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 882787997316579350) (lf 130307497435301) (lf 130307497435301)) (lf 3293521))) (node (node (node (lf 13490135177) (lf 1116987274916986924) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 954862085505450036) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 7305604282303086018568) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913457) (lf 5369167920) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1080983766665396314) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 7896161336625625464904) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631447) (lf 7010456379322219577356) (lf 122609976631447) (lf 122609976631447)) (lf 1810621)) (node (node (lf 31338296188937) (lf 7896161310237346398232) (lf 31338296188937) (lf 31338296188937)) (node (lf 11732696719070832541726) (lf 1117009264277127252) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825498701915) (lf 765693304271880212) (lf 69825498701915) (lf 69825498701915)) (lf 3522861)) (node (node (lf 18143888220177) (lf 8855446047466539712540) (lf 18143888220177) (lf 18143888220177)) (node (lf 127008023060679) (lf 134701180911652) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 738675005042491418) (lf 131407143526567) (lf 131407143526567)) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 9150611967044938924060) (lf 10805813401) (lf 10805813401)) (node (lf 8486430125394151096454) (lf 16442130480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 7010528444612839030810) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 954862086377865268) (lf 352267) (lf 352267)) (node (lf 12550774955) (lf 8265123228703135580212) (lf 12550774955) (lf 12550774955)) (node (lf 6376005711) (lf 8191093033839028895752) (lf 6376005711) (lf 6376005711)) (node (lf 7583965233) (lf 122052099637296) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161240211) (lf 1026943867054456843) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319459988) (lf 954873080621727816) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116066455) (lf 693631315408535564) (lf 135804116066455) (lf 135804116066455)) (lf 14093884494345342271550)) (node (node (lf 84628054252200188107210772) (lf 9150539907251877609496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 1026938371241181270) (lf 12819292335) (lf 12819292335)) (node (lf 105785658228184424395685918) (lf 8781415872393642328084) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 900814491930394668) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 134703462678598) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 84669375381530) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6346382602072256233604) (lf 1026920779927552054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674276) (lf 7822320307239519846454) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388905489) (lf 7453376393276635529224) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007219) (lf 122052099637304) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 131950724497520) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 1026930674659786824) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882073) (lf 76969572433932) (lf 66526426882073) (lf 66526426882073)) (lf 3260681)) (node (node (lf 50031738740763) (lf 9150593950447406153752) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 9150621011627589025888) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 891794097059708948) (lf 6510223393) (lf 6510223393)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 9150620983040286703660) (lf 11611185285) (lf 11611185285)) (node (lf 13490487432) (lf 7305541231908302716936) (lf 13490487432) (lf 13490487432)) (node (lf 130857051963562) (lf 999889283538354212) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695889) (lf 1117002668079775816) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 981884782781349942) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 6272559594774731063308) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 999907975907491910) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 9150359763266782461976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414164371814629402) (lf 9150621000632472748108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 882782498684698636) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408153)) (node (node (lf 1279039888305635348) (lf 9150359765465805717532) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840344261) (lf 1103472077786349576) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 82470351798294) (lf 15504007363) (lf 15504007363)) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 981870490002604060) (lf 40133852209157) (lf 40133852209157)) (node (lf 15503646887) (lf 7896107282434980642868) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 7231799291609604079624) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 882798990016774186) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436219409) (lf 1008922874092453972) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 9150593969139103825978) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 675616913677795340) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121032761)) (node (node (lf 31337759301653) (lf 8855274908481676066840) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548469) (lf 9150593983432754987092) (lf 1548469) (lf 1548469)) (node (lf 14832853205) (lf 6051252713483388846100) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 2214846487) (lf 900805695837372444) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 134700106907668) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 82470352060438) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 15100813469) (lf 1035913684658733084) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 16442392624) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 84668301312026) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1400971) (lf 1080962874132037643) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 1008905281033994292) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 7453250292487068925960) (lf 7449731147) (lf 7449731147)) (node (lf 1974510) (lf 999903577189630008) (lf 1974510) (lf 1974510))) (node (node (lf 46731190542357) (lf 1117015862219309152) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 8855401035659521736776) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 7231844329804901122060) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 991345)) (node (node (lf 84122774184073) (lf 8412679151501408124952) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752224416) (lf 1117010363788755030) (lf 12752224416) (lf 12752224416)) (node (lf 122610245099727) (lf 855765297222058004) (lf 122610245099727) (lf 122610245099727)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 7896161321232462676012) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 16442392656) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960203) (lf 891800693055733792) (lf 16040960203) (lf 16040960203))) (node (node (lf 7527046286980775231620) (lf 1008908580441292858) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 900819989488533558) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 891787499989942280) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 891820483728162884) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 6346382606463792283672) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 9150666034429723279432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426865737) (lf 855760899175546892) (lf 66526426865737) (lf 66526426865737)) (lf 3326221)) (node (node (lf 120409073885339) (lf 9150611964845915668504) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 1117015861346893920) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 1071938082557329428) (lf 123709958095008) (lf 123709958095008)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 1008889885857349639) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 7379517383576880857140) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500821782538) (lf 8190984947447971807240) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1941677) (lf 90166933258276) (lf 1941677) (lf 1941677))) (node (node (lf 1695919) (lf 1008918476045942860) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 8855464076158700388406) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 7231790286609372577804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 130849266401360) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615582834835) (lf 8486313005409049673752) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916399583387) (lf 8043744303011894837332) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 8781559983183671934988) (lf 122610379350171) (lf 122610379350171)) (lf 3277083)) (node (node (lf 88521223397525) (lf 8486313007608072929308) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907571875973) (lf 1103490769484300296) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 82469278122006) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 9731907717) (lf 1116978478823964700) (lf 9731907717) (lf 9731907717)) (node (lf 11208532105) (lf 9150503893848021368884) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920055308) (lf 675614716802023432) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058063) (lf 93465468076074) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 87970662154376) (lf 1008923973604081750) (lf 87970662154376) (lf 87970662154376)) (node (lf 12550824099) (lf 9150666026733141884986) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 675616915288408076) (lf 48934106488855) (lf 48934106488855)) (lf 16712122612)) (node (node (lf 48930482233367) (lf 8265042148516679974936) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685058205) (lf 9150611997831264501844) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 738671706507608084) (lf 15101305037) (lf 15101305037)) (lf 3162411)) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 134700107169812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 6051252716781923729434) (lf 61029942616103) (lf 61029942616103)) (lf 3408215)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 6715425585324827770924) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 16442327096) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 84667764506650) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 98964502642699) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1026919679543509044) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 74772159856648) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 108857020432440) (lf 974899) (lf 974899))) (node (node (lf 99516071190675) (lf 1117018061242564708) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 9150566955237920948296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 8191093036038052151308) (lf 48934106603593) (lf 48934106603593)) (lf 3195139)) (node (node (lf 720660063086346376) (lf 963853891597418520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1597507) (lf 9150621008329054142554) (lf 1597507) (lf 1597507)) (node (lf 123160269340878) (lf 81369766494228) (lf 123160269340878) (lf 123160269340878)) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 954857687458938924) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 16442523736) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040878283) (lf 765702101975515172) (lf 16040878283) (lf 16040878283))) (node (node (lf 647179) (lf 102263910547514) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 7896161326730020814902) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 74773770665992) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 107759119499332) (lf 2040053) (lf 2040053))) (node (node (lf 7822230218758660702340) (lf 8486204919017992585240) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 66524279136281) (lf 9150539935839179931724) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287234073) (lf 76971183112204) (lf 53332287234073) (lf 53332287234073)) (lf 3260687)) (node (node (lf 981886983818403978) (lf 9150666008041444212760) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 55531042086981) (lf 9150666049822886068324) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 6272631657866327261206) (lf 6913040483) (lf 6913040483)) (lf 3350935))) (node (node (node (lf 188423) (lf 1116976279800709144) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 8412535051706494795828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698520779) (lf 7305577260705321746440) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 8781559996377811468324) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 1080976070084001868) (lf 2214731789) (lf 2214731789)) (node (lf 1369155862660497424) (lf 9150666024534118629430) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12544182333624451366932) (lf 666609716570521612) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16712130775)) (node (node (lf 819738705199775878) (lf 7379517368183718068248) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 855787295844221082) (lf 9150548947436481200212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 675621313334919188) (lf 122610245066907) (lf 122610245066907)) (lf 3522845)) (node (node (lf 121506840682637) (lf 8264961085922410414108) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172896167502018) (lf 1103512759717183496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727339044) (lf 7453367393773962166294) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178833))) (node (node (node (lf 10268844169) (lf 1008900883859898412) (lf 10268844169) (lf 10268844169)) (node (lf 11141415048) (lf 8486457135990288580660) (lf 11141415048) (lf 11141415048)) (node (lf 1062970472097464516) (lf 6125012661583527231496) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317645164718) (lf 93465468141610) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 1008926169741606923) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 8855355999663247949896) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 6051225687487578062860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007229)) (node (node (lf 31337759285257) (lf 8855355973274968883224) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148511) (lf 1035944470984310868) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832738461) (lf 747678905762365460) (lf 14832738461) (lf 14832738461)) (lf 3440941)) (node (node (lf 6375858207) (lf 963856090620674076) (lf 6375858207) (lf 6375858207)) (node (lf 127007083520195) (lf 134700241453078) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798918) (lf 720660608680460314) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 9150404810258172526636) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 134703328395332) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 7305766421785276301338) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293082253) (lf 954863185889493046) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 9150666023434607001652) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 7453367386077380771848) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 111056580591672) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283283) (lf 126452293746699) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 1008916276150272072) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 7453250294686092181516) (lf 66526963769431) (lf 66526963769431)) (lf 3514795)) (node (node (lf 87971199090824) (lf 981868290106933272) (lf 87971199090824) (lf 87971199090824)) (node (lf 13356277955) (lf 1117012562812010586) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7453367392674450538516) (lf 53332690018337) (lf 53332690018337)) (lf 3211577))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 981879285223211052) (lf 11611185315) (lf 11611185315)) (node (lf 110514207752328) (lf 5534653800828964536328) (lf 110514207752328) (lf 110514207752328)) (node (lf 130857723248842) (lf 90163711967268) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 81605370723245044590002182) (lf 1026930675532202056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 954863185017077814) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 5682263784414951669772) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 108858631127110) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 6641602569237720039448) (lf 30238247673875) (lf 30238247673875)) (node (lf 1405189058262892568) (lf 1008918475173527628) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1794139) (lf 1071933684510556172) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 18143888236565) (lf 7527046286976412385308) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 1080990362862747750) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876195) (lf 747680007421476886) (lf 1876195) (lf 1876195)) (lf 3211591))) (node (node (node (lf 1237127) (lf 837755301926486044) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 819754096684089396) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 5682272789415183171592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574823) (lf 999890383050309670) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473609) (lf 112159515197516) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 900822188511789114) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 5682272791614206427148) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871)) (node (node (lf 963870385950048390) (lf 8412535036313332006936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548475) (lf 981901275455766612) (lf 1548475) (lf 1548475)) (node (lf 999920078253801626) (lf 693635710233821204) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293473)) (node (node (lf 8117414157133615939724) (lf 9150422815860589019164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670172895966150788) (lf 134699570102284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 891795195497594902) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342673))) (node (node (node (lf 7379382255801213173892) (lf 94566456066059) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90067113590792198824411146) (lf 8043744285419708792884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097415308) (lf 7453178234893030866952) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210993) (lf 5906038832) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112755220) (lf 8265096218100487585864) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 118211661586583) (lf 7231817308207136849932) (lf 118211661586583) (lf 118211661586583)) (lf 134156258083004)) (node (node (lf 48930482233353) (lf 8265096191712208519192) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732696719070832476190) (lf 9150566962934502342742) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825498701911) (lf 7231889370199221420052) (lf 69825498701911) (lf 69825498701911)) (lf 3178801)) (node (node (lf 53328528777241) (lf 9150593952646429409308) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007486173379) (lf 134701180977188) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 7453223280784909303834) (lf 127008828350631) (lf 127008828350631)) (lf 3539291))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 1026906485403975708) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486466154191170060422) (lf 134703462531120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846534) (lf 7453250302382673575962) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 614411) (lf 963869285364187188) (lf 614411) (lf 614411)) (node (lf 11745452195) (lf 9150566944242804670516) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 7453232278088559411208) (lf 7449747535) (lf 7449747535)) (node (lf 16175186156) (lf 6980042800) (lf 16175186156) (lf 16175186156))) (node (node (lf 7748434236364146507923) (lf 1026943869671735392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8043744296414825070664) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 6051252709085342334988) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040505)) (node (node (lf 84628054252196339615170568) (lf 954846692342661144) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015844192430) (lf 9150621006130030886998) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025195735) (lf 81367618945044) (lf 123710025195735) (lf 123710025195735)) (lf 3326257))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 7822338316140471222316) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 134703462809670) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 855771894291824672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7526974222789667537028) (lf 1116992772475125814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 8265042165009354391606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 891787498379329544) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 6980042808) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626117) (lf 136347898544135) (lf 99516339626117) (lf 99516339626117)) (node (lf 855784546461073558) (lf 8855473093253559795784) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 76971719917580) (lf 53332287332425) (lf 53332287332425)) (lf 3293449)) (node (node (lf 85232590957989897410068490) (lf 1008889887871205400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1035951068054077536) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 909808493958610964) (lf 123710025212065) (lf 123710025212065)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 702645114081869848) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 9150666019036560490540) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 7453115184498247565320) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 90166933192740) (lf 1974509) (lf 1974509))) (node (node (lf 1433739) (lf 109960223506504) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 8855446061760190873654) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 666609713886167052) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 8781650087062056714310) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 774702707247513624) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371814563866) (lf 9150666036628746534988) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 882782499758440460) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490073)) (node (node (lf 1279039888305635340) (lf 774704906270769180) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 112713432342661) (lf 134699301601288) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 891795194289520662) (lf 15504007331) (lf 15504007331)) (lf 3408201))) (node (node (node (lf 9739988966106397196292) (lf 1008892087766876188) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 8265042163909842763828) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 7305586267904576503816) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 93463857463338) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 1117009263874179083) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 1008908579568877626) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 7231799293808627335180) (lf 1761367) (lf 1761367)) (lf 8120901689)) (node (node (lf 48929945346069) (lf 9150422813661565763608) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548461) (lf 1008922873220038740) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 7010483405318030360596) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 134700106973204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 999881586957287446) (lf 1892455) (lf 1892455)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 10805780625) (lf 9150666010240467468316) (lf 10805780625) (lf 10805780625)) (node (lf 44535120453701) (lf 16442523696) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 855768595756941338) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1663115) (lf 1080962875944468532) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 8486529193584326639668) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 8191120055436793167880) (lf 6375989319) (lf 6375989319)) (node (lf 1974508) (lf 909834881834975288) (lf 1974508) (lf 1974508))) (node (node (lf 46732801155093) (lf 123154631475296) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 9150548940839411433544) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553853078) (lf 738667308461096972) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991329)) (node (node (lf 88520954929289) (lf 8486466127796380549144) (lf 88520954929289) (lf 88520954929289)) (node (lf 12752224416) (lf 9150593986731289870426) (lf 12752224416) (lf 12752224416)) (node (lf 1008928926708973774) (lf 891794094777892884) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473717))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 8486457131592242069548) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 16442523728) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960171) (lf 765702100364902436) (lf 16040960171) (lf 16040960171))) (node (node (lf 253969) (lf 1080966172666970123) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 8855355989767643299894) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 909801896888844296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 891820484265033796) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 6641530511643681980440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220062870) (lf 1080973870188331080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48933972287513) (lf 882782497342423052) (lf 48933972287513) (lf 48933972287513)) (lf 3162383)) (node (node (lf 120409073868947) (lf 1026904286380720152) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 8855473108646722584676) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313184) (lf 693636809745448982) (lf 15101313184) (lf 15101313184)) (lf 3162431))) (node (node (node (lf 13221666949) (lf 1008889885857349643) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 7527091336166825705524) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 5534689829625983565832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 7453340379872779288612) (lf 16175177957) (lf 16175177957))) (node (node (lf 927837190414745734) (lf 1026932871938015243) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1369121227842879504) (lf 9150611981338590085174) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972254741) (lf 7305577262904345001996) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 122052770775128) (lf 7986798647) (lf 7986798647))) (node (node (lf 118207768879251) (lf 8855247886883911794712) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276715) (lf 8265105231896812109908) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 76972793987084) (lf 121510733439179) (lf 121510733439179)) (lf 3375389)) (node (node (lf 88521223348365) (lf 8855247889082935050268) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377247941) (lf 134699301863432) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139264581) (lf 82470351863830) (lf 57731139264581) (lf 57731139264581)) (lf 3342667))) (node (node (node (lf 10268778629) (lf 85771236130844) (lf 10268778629) (lf 10268778629)) (node (lf 11141415048) (lf 918833288486420532) (lf 11141415048) (lf 11141415048)) (node (lf 121509793849541) (lf 8191029983444245594120) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058031) (lf 891806189405798442) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 1117010364661170262) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1080966173606936634) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907527) (lf 675616915825278988) (lf 65427317907527) (lf 65427317907527)) (lf 2040052)) (node (node (lf 31337759301641) (lf 8855337958876459368472) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 1026937271729553492) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 7231862348601457147924) (lf 15101304989) (lf 15101304989)) (lf 3195179)) (node (node (lf 6375596059) (lf 954848891365916700) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 134700107235348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 720660606532976666) (lf 57731273252903) (lf 57731273252903)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 1008894837687255184) (lf 7822230229749414133804) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 48933703852103) (lf 16442392632) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 84668301377562) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000833945388945089052676) (lf 98965375664180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 8855473082258443518004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 74772696727560) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 108857557303352) (lf 811091) (lf 811091))) (node (node (lf 117108257235091) (lf 125352782102539) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 981894678385999944) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 738667311682322444) (lf 66526426882133) (lf 66526426882133)) (lf 3252619)) (node (node (lf 87971199107220) (lf 8265123213309972791320) (lf 87971199107220) (lf 87971199107220)) (node (lf 4765294659) (lf 1035947769519194202) (lf 4765294659) (lf 4765294659)) (node (lf 122610177982670) (lf 81370840236052) (lf 122610177982670) (lf 122610177982670)) (lf 3408183))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 8855401020266358947884) (lf 29140078338083) (lf 29140078338083)) (node (lf 99135754527527676485877828) (lf 134706147213400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040878251) (lf 765702102512386084) (lf 16040878251) (lf 16040878251))) (node (node (lf 385055) (lf 954873077803057159) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8265096208204882935862) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 999873890375893000) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 999906875724726340) (lf 2007269) (lf 2007269))) (node (node (lf 7822230220957683957892) (lf 8855139800492854706200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119897) (lf 9150548943038434689100) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769369) (lf 76971719983116) (lf 66526963769369) (lf 66526963769369)) (lf 3293455)) (node (node (lf 8043618171440365453450) (lf 1080947481909264408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926090784102505085681668) (lf 1080989263351119972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024067) (lf 738672805482364950) (lf 6913024067) (lf 6913024067)) (lf 3547567))) (node (node (node (lf 319495) (lf 83572212875288) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 8486322028001467220020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198019) (lf 666607517010395144) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 91264834273318) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 1117004865827602443) (lf 3288473613) (lf 3288473613)) (node (lf 1369155862660481040) (lf 1080963974583681078) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1531270608053633044) (lf 8191020978444014092300) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712130743)) (node (node (lf 963853893275631750) (lf 7822239225953552613400) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855787295844155546) (lf 963886876946251860) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 675621313871790100) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)) (node (node (lf 6936696433977169445004) (lf 8855256896282189807644) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7822338331541218279556) (lf 1103463281961631756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603336999258325028) (lf 882787995705966614) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601))) (node (node (node (lf 110511187435657) (lf 1080958476085461003) (lf 110511187435657) (lf 110511187435657)) (node (lf 1360008) (lf 8855392017465150701620) (lf 1360008) (lf 1360008)) (node (lf 990904631520952460) (lf 6272586614173472079880) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 93465468403754) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869924) (lf 9150503904843137646664) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511405016791359471638) (lf 6272586616372495335436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1941725)) (node (node (lf 48929945329673) (lf 9150503878454858579992) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705591) (lf 9150666041026793046100) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 747678907909849108) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 1318945) (lf 981870489130188828) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 134700912541728) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 6272631660065350516762) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3260783) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 819749698637578284) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 134703328460868) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642341) (lf 855768597501820954) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479126669) (lf 963870385144250422) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 1080962875072053300) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 882780299124572168) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 5906235448) (lf 2023669) (lf 2023669))) (node (node (lf 117108525703317) (lf 1117024657037197319) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 8486529204579442917448) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 765688908372852748) (lf 53332287348761) (lf 53332287348761)) (lf 3178761)) (node (node (lf 1269787) (lf 8412724187497681911832) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8855464099248444571744) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 882786896194338836) (lf 6510338129) (lf 6510338129)) (lf 3227961))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 9150593961442522431532) (lf 12148056227) (lf 12148056227)) (node (lf 110514207752328) (lf 5682227753418909384712) (lf 110514207752328) (lf 110514207752328)) (node (lf 130857723248810) (lf 882795691481890852) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187979) (lf 1035937874786959432) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 9150548930943806783542) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 5903624713299868942348) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1071965570347958342) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 7822194189957278826520) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 8855464088253328293964) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7231979437793722482700) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 18143888236557) (lf 7822194192156302082076) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 1117019159881777254) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 765694403246637078) (lf 15369789635) (lf 15369789635)) (lf 3227975))) (node (node (node (lf 1368199) (lf 918820095219302428) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 9150422829054728552500) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 6124994647185017716744) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 91266445148198) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 963886877550231636) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 8855355991966666555450) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 6051207673089068548108) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1117028512710705334)) (node (node (lf 1253401) (lf 8855256894083166552088) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 8412724220483030745172) (lf 12685107381) (lf 12685107381)) (node (lf 990912328639266970) (lf 7010456383720266088468) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326241)) (node (node (lf 8117414155484147122316) (lf 837755301054070812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172896167501956) (lf 134699570298892) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820260004) (lf 891795196571336726) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375445))) (node (node (node (lf 1138699) (lf 94567329153068) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 8265105214304626065460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 693629115311538184) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 6979780656) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 8412670170690432434248) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 7453178237092054122508) (lf 135804653068487) (lf 135804653068487)) (lf 8523735103)) (node (node (lf 48932092911641) (lf 8412670144302153367576) (lf 48932092911641) (lf 48932092911641)) (node (lf 11732696719070564040734) (lf 8855446079352376918102) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 52232909938767) (lf 765693305882492948) (lf 52232909938767) (lf 52232909938767)) (lf 3211569)) (node (node (lf 10625473221738958618640) (lf 1008892086894460956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 134701181108260) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 747682206444732442) (lf 135805726941383) (lf 135805726941383)) (lf 3277151))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 8855473069064303984668) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093574) (lf 134703730999344) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846502) (lf 765696604954247194) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 1008905281906409524) (lf 1155211) (lf 1155211)) (node (lf 12550758563) (lf 981883683269722164) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 8191102041038283653128) (lf 5302214727) (lf 5302214727)) (node (lf 16175186156) (lf 130849266401328) (lf 16175186156) (lf 16175186156))) (node (node (lf 1220629) (lf 1080987065200279648) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 8265105225299742343240) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917328870719638) (lf 720652909951582220) (lf 999917328870719638) (lf 999917328870719638)) (lf 1040497)) (node (node (lf 84628054252200188107210760) (lf 8043744270026546003992) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819341473) (lf 9150666042126304673878) (lf 12819341473) (lf 12819341473)) (node (lf 123710025195727) (lf 882786895388868628) (lf 123710025195727) (lf 123710025195727)) (lf 3375413))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 9150503889449974857772) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 134703731048522) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044872) (lf 87966836260896) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7527046280383705464964) (lf 100064887291958) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 8855337975369133785142) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192777) (lf 891787498916200456) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 130849266401336) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670533) (lf 136347898544139) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220161190) (lf 9150620998433449492552) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 999876089398820876) (lf 66526963769429) (lf 66526963769429)) (lf 3326217)) (node (node (lf 102814874558611) (lf 8486529178191163850776) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 9150666047623862812768) (lf 15235342531) (lf 15235342531)) (node (lf 15101313244) (lf 999880487445659668) (lf 15101313244) (lf 15101313244)) (lf 3440955))) (node (node (node (lf 11074117765) (lf 810731505138958360) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 1080958477025542188) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 630578719991365640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941733) (lf 882795691481956388) (lf 1941733) (lf 1941733))) (node (node (lf 1695883) (lf 109960491941960) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 9150593966940080570422) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 666609714423037964) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 122052099637328) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 7379508360984463310872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414162721943142426) (lf 1080976069211586636) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350227) (lf 891789697939456012) (lf 122610379350227) (lf 122610379350227)) (lf 3522841)) (node (node (lf 1279038238836817932) (lf 6715425576528734748700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 134699301666824) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859779) (lf 909809593067438102) (lf 1859779) (lf 1859779)) (lf 3162443))) (node (node (node (lf 9740205138888510980100) (lf 1080949679992307723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 9150485879449511854132) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104460) (lf 7453160220494521352200) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194319) (lf 93464394334250) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 1117009265149542484) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1026922978078392378) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 7305586270103599759372) (lf 52232775721031) (lf 52232775721031)) (lf 66527500640313)) (node (node (lf 18143619768329) (lf 7822320290746845429784) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548445) (lf 8486529211176512684116) (lf 1548445) (lf 1548445)) (node (lf 14832853149) (lf 7231844334202947633172) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1103489670777962516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273482311) (lf 82470352125974) (lf 57731273482311) (lf 57731273482311)) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 1080949680932519964) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964805) (lf 134703328297016) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 891797393312776218) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 1116991671687872523) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 882780298319167496) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 107757508788280) (lf 974947) (lf 974947))) (node (node (lf 46731190509573) (lf 1080989262411497483) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407855654) (lf 963880279876485192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 7231862344203410636812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 925793)) (node (node (lf 88520954912905) (lf 8855401009271242670104) (lf 88520954912905) (lf 88520954912905)) (node (lf 1556640) (lf 1008926171754922074) (lf 1556640) (lf 1556640)) (node (lf 123160269373654) (lf 909808493555810324) (lf 123160269373654) (lf 123160269373654)) (lf 3506485))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 8855392013067104190508) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 134706147213392) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906660555) (lf 7231889378995314442276) (lf 15906660555) (lf 15906660555))) (node (node (lf 385041) (lf 1116994970222805003) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 9150503894947532996662) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461164236816) (lf 8191264170624869285896) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1728691) (lf 909834882774548548) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 7822122132363240767512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 1117002667207360584) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426865689) (lf 891789696731381772) (lf 66526426865689) (lf 66526426865689)) (lf 3211535)) (node (node (lf 837755303000948874) (lf 8855473066865280729112) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55530505183301) (lf 9150621013826612281444) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101296800) (lf 8191048005539336503318) (lf 15101296800) (lf 15101296800)) (lf 3211583))) (node (node (node (lf 13221798021) (lf 1008889888743620632) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 7822239241346715402292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 666607515399782408) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 882795692824231972) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 1080976068271767559) (lf 1187857) (lf 1187857)) (node (lf 1369155862660497452) (lf 1026920779055136822) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1531272257522516036) (lf 7453151215494289850380) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 130849266532440) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 9150395792063801491480) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911211163) (lf 8412679184486756958292) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 675621311724306452) (lf 121510733373595) (lf 121510733373595)) (lf 3440925)) (node (node (lf 121506840682645) (lf 9150395794262824747036) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311429) (lf 134699301928968) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1071939182068695062) (lf 57731139018789) (lf 57731139018789)) (lf 3457357))) (node (node (node (lf 110511187370117) (lf 819749699509993516) (lf 110511187370117) (lf 110511187370117)) (node (lf 1360036) (lf 8265096207105371308084) (lf 1360036) (lf 1360036)) (node (lf 130305886871749) (lf 675614717875765256) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 93463857528874) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 117656200593419) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1116994970625966138) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 8191029985643268849676) (lf 52232641372183) (lf 52232641372183)) (lf 2007277)) (node (node (lf 48929945346057) (lf 9150485864056349065240) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 8855473099850629562452) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 738671708655091732) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 4228112407) (lf 8265105201110486532124) (lf 4228112407) (lf 4228112407)) (node (lf 113812943986883) (lf 134700107366420) (lf 113812943986883) (lf 113812943986883)) (node (lf 56631493189671) (lf 7010483408616565243930) (lf 56631493189671) (lf 56631493189671)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 16442523704) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 999883785980280858) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 837769595577647158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 9150620987438333214772) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 74773770469384) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 108858631045176) (lf 811059) (lf 811059))) (node (node (lf 99516339626131) (lf 1117019159478976523) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841255) (lf 8855446071655795523656) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603545) (lf 8191102043237306908684) (lf 48934106603545) (lf 48934106603545)) (lf 3293443)) (node (node (lf 84122707067016) (lf 8855419023669752184856) (lf 84122707067016) (lf 84122707067016)) (node (lf 5033730115) (lf 9150666044325327929434) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 1071938082557067284) (lf 1843297) (lf 1843297)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338053) (lf 9150548925446248644652) (lf 29140078338053) (lf 29140078338053)) (node (lf 110514274869385) (lf 134706147213416) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040681643) (lf 8191120070829955956772) (lf 16040681643) (lf 16040681643))) (node (node (lf 647199) (lf 1008916274136809479) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 8855392018564662329398) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 74773770731528) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 107759119564868) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957885309060) (lf 9150287705672744402968) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405154423445291032) (lf 8855446073854818779212) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 66526426767385) (lf 999876089398886412) (lf 66526426767385) (lf 66526426767385)) (lf 3326223)) (node (node (lf 981886983751221386) (lf 1116976278928293912) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111478853827) (lf 1117018060370149476) (lf 117111478853827) (lf 117111478853827)) (node (lf 13060754226330580041762) (lf 738672809240461334) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3195205))) (node (node (node (lf 581639) (lf 810733704162213916) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 8855256909476329340980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698537163) (lf 666607517547266056) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 91265371144230) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 1117004867103031372) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1116992771602710582) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 666609717644263436) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577781975)) (node (node (lf 7896026202252887867526) (lf 7896026202248525037592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846779546229620890) (lf 8265123246295321624660) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 675621314945531924) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244321)) (node (node (lf 8117288054694580748428) (lf 9150404801462079504412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412634141899923931268) (lf 1103475376589717516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727093284) (lf 882787996242837526) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244369))) (node (node (node (lf 13490069641) (lf 1116987273641295883) (lf 13490069641) (lf 13490069641)) (node (lf 1343624) (lf 9150539922645040398388) (lf 1343624) (lf 1343624)) (node (lf 1062962225558880396) (lf 7010456377123196321800) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 108856349229104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1080983764853276683) (lf 12013707411) (lf 12013707411)) (node (lf 1387139475112869908) (lf 918844283602698312) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631495) (lf 693631312187310092) (lf 122609976631495) (lf 122609976631495)) (lf 1941693)) (node (node (lf 48932092846101) (lf 918817895323631640) (lf 48932092846101) (lf 48932092846101)) (node (lf 11732412989545260630046) (lf 1080980467258097748) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 765693303735009300) (lf 53332690034775) (lf 53332690034775)) (lf 3506477)) (node (node (lf 18144022470681) (lf 8486511165991677591580) (lf 18144022470681) (lf 18144022470681)) (node (lf 127007486189767) (lf 1103503965234642976) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 738675004505620506) (lf 131407143526599) (lf 131407143526599)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 7822320301741961707564) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 134703328591940) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 8191246166121964421146) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552868493) (lf 981884783653765174) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 1116991672091082804) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 882780299661443080) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 6979977272) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190661) (lf 1117024658312331376) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322663) (lf 8855464086054305038408) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 8191120057635816423436) (lf 66526426882121) (lf 66526426882121)) (lf 3211529)) (node (node (lf 50029859676187) (lf 8486511163792654336024) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161584323) (lf 9150612004428334268512) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 882786896731209748) (lf 53332689952801) (lf 53332689952801)) (lf 3277113))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 15369281699) (lf 1008900882987483180) (lf 15369281699) (lf 15369281699)) (node (lf 110514207752328) (lf 630578718380752904) (lf 110514207752328) (lf 110514207752328)) (node (lf 130857723052202) (lf 90165322580004) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1187975) (lf 1080973871060746312) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 963870384271835190) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 999907975236354118) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832446984211) (lf 7895981166252251250712) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576050203) (lf 9150611993433217990732) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 7453340366678639755276) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293463)) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1117024657439916144) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 8191120063133374562326) (lf 15369789603) (lf 15369789603)) (lf 3260743))) (node (node (node (lf 1630343) (lf 954848892238331932) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 837768495193604148) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 6272568599774962565128) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584177088541343790) (lf 999890383721447462) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 3288604689) (lf 981901276328181844) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 9150539925943575281722) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653364884) (lf 6272568601973985820684) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2039929)) (node (node (lf 18143619768341) (lf 9150404799263056248856) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685107373) (lf 8486511196778003169364) (lf 12685107373) (lf 12685107373)) (node (lf 999919527894007962) (lf 7231817312605183361044) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162407)) (node (node (lf 8117414157133615890572) (lf 7822320292945868685340) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 134699570495500) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 909809593470238742) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829))) (node (node (node (lf 106507) (lf 819754097556504628) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 9150548929844295155764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 7305631303900850290696) (lf 5436465227) (lf 5436465227)) (node (lf 7584161841) (lf 130849266139184) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161207443) (lf 119855223881735) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 8855392028460266979400) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122609976533143) (lf 693631314334793740) (lf 122609976533143) (lf 122609976533143)) (lf 8523604031)) (node (node (lf 48932092846089) (lf 8486457120597125791768) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819325111) (lf 9150593984532266614870) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 765693306419363860) (lf 69825364451415) (lf 69825364451415)) (lf 3244337)) (node (node (lf 10625756950164884619280) (lf 8486529180390187106332) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127008023109831) (lf 134701315194918) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 8191102050933888303130) (lf 135805726941351) (lf 135805726941351)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p27698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x292051c087014502a604380a882af016c0ab415580b605522edc6b50bb5178e35a85e28bbf1ad42ef45e18d6a1782271c6b709c5137635b84dc89c31adc27043018d720c02181c6b906050bfe35c82fe9daf022476b41b1811206c20d7c089035d06d604481b4880b017c202440780be101a200c05f08013fd63688f2e9df71ae477d4ef787463bda769c05d1da53fce15680831ee13ebe7d780649ed3016c0c48f6880d3168421780689fe3171c0154fef81e6054e02d81529fdb192437d4775904a1dd27f5c6450d190a7e0738087014a028c14f86571fd51bae32986fa853f039c04380a50146085432b829f1db9075e02d818d02a507560eb86f903a91b4e36986ea9f6f0a3c7b84f818ca60f0c239476d9f021db23d7c08103d60cfc15d821d061a09fc3b6883d0f5e3eda7f5c36505453fa638781fe8813017c2044fe78b22164c7f2c4c10ab91ec63ff87b08ecf036c0b687669fc71be41c44fe186161d9a3e6c7b30f993f7e01383da9fbb00a41ed4f5787f2142a397c72f04fd02ee05d867d1ead3f6e24c860e9fb303547ac425580aa0952399c73301753f5e3858b989fab1ee438e4fd389ca16527e8c39908993dee7bd80ba9eb70ad47ad4fcf8f761f2641e87c88e5b014405d872d10761c740338005107d3df605d8f7d02853e6618e838480d301a47cc81fe9f9b014400380669f97165c2564fc9861a1d9a7e3c02f012d3f1633e82d28edf3e5c3b7471581b6121c38a4fc380a210641f347218e4220c47e0c77f05a53efe3e984aa8e6f1cdc05d4fbd81761cb441d871d00cd3eee028816702853ee62cf8ee68e2b107c02887149f4f059c7d34f5d8e5a02ea7abcf5705a520fe7ae8254905320fc414869a9f0b01447c24fb7867e0dda7dacf970efd3ece02880689f0b00cc0324f678b3e12b23b3c0511f0a1ffc3b38253001e00147b34f8580a21c9439f8f849ef73dec12b4fb18e020df27b5c0bb1ed607fa3e1c7b30f853b9e05d84ad1dce1cb27d7cf9903f93eb63828bb484f70cfc13d4fab8e1a2c6a7d4c08304f51e9641f87a49f4f014406c81e303fa05047bf87568e571f6c3d9872a9f4b08442d747f5907e1fd239ac73501751f7e41f87de9f470b6417b4fa185b20d0a7cfc2d905e93e767a983909f370b6c1ba83429ea7039c7a9475f81ca1d7a7c9c2d91f251cbe05d872f0ed91dae41d876a8ec720c43b14f998eae3e5e41887209f2b014c05d8f7d02913e4e17a822b06851e8e42187a29ee309f47b8876a9f231db47c082d09dff00fc77f4f8f8cf20b4a394c83d0e513d862e9869b1ec220127c4c08300aa08747c4827d0ec23e3641e876c9ef73dec3b14f7780aa3e223dec0d505260b423afc087007a028a38cc03d007e0772388c75f0ece1c4438c871d0f823dda398c73101751c5605d872d0e621c4438a871d0f7a3dde7bb80669f1720c43de4f89843a09527c3c0f11ef11cee02980db02da02ec39687310e221c5438e873b1f0b019400181408127024c1668f838e523e0641e877c9ef33de405d4f7f90621cea7bec73b1ef720c43984f798e663bf40a047838e321e0a7bbc00707cd3d4e04381cd1ea51ce641d87389eab019405d8f550e391d2e40f874a9ec73d8c3af4f7583d205027b9c2c706553dc6388877b05993dbe41d875e8e9320f43a447b990761ee27b6c0bb0e921cbe41e872e9ed73d543aa41b3811206ca7b4c0f302a51cf639e881f0ec93d9e0a080651ecb1ce47b1c83b0e393d8642188269ebf1c643b34f5d8ece02ec38c87349eb708741294f59859a02ec7abc77b1eab20ec3964f53808a028a7a8c0c107093d3e5248707148906de04481b69e9b12642ca4f3d8d6e0f042b784dc84573cf43d14229845208ac3584f4b80e606627a4c14f06553d1e0d081c28f1320fc3c44f438d723d0a7a2c6cb07c613c27a1c2dd06011b5636a8f2e9e830894015479390861e4a79fc6b7097215c408e84de9e7b210c3c34f3b896a134275ec65b07c63af279cc13d062120ae415869a9e6f1d3c3f0c8350fc11fce3f988430e991d1608086b08e371c6c3a24f358a820d0c799c7f910021eaa798c8430fe53cbe35986ea9e5b082c2d74f2b89e23ca63ee87e990861fa2793c2f71e4b1d3c3c5c8350f153b9634f8ee49e470d9c37d4f2185860a2278fc6490aca114c2394f1d8a263c6e25984ce9e33005c01383d48447088c11083568533088414c82889e2f13fc27b81049e2b15a410a4f1385fa03dc096450d87461432788c6b906c60bfa787c0f302593c367868cb1082e329a786cf031966106c6524f0b8ebe20ec3bd4f0986be0d5a3d6c83b0f593c1e1b286fa9e0b030c10a4f03885a10546554f0180be100c36b84009dff0164074818f00f51efe3df8efd903e1cf277dc35d05be0bfa77cc0c7019200aa112c223044a1ac277bc05f0926100277ac05f0dd61b4436984089de712740664ef18ad611e2777c6a50d561422776c0e9031a0852775c0f3025d3ba62b5847a8ddb1acc3764ee790761f4a286c08d0926116a283c50d0d4e141a772c3671dc715cc37d4ee1844e0a22403c83f100d3b7e35086571dbb15ac37d4edb8d5e1a9c131832a9db3180476948419086210276bc10303612df676b8b610a2a2df276bc51b0a4e2d4276ac4bd097e00aa769c227058209a229fc4b70a7d129e25084a71671) (ReplayFast.packedGroup 6 0x362a712cd2b037a389288bcd931c2a06fc69a51159eca0502889c68f0d2a13c2116c22d045e1ac2888c083055a1cd2887c5f107d544360788f7ca217021424488008b0716642c15109869e06ba883c49b080d44161108288a207010403d4b258c4218745924b1f8c2e186c3098b1ea2031c2c87fc705165943f63828984a1f70fc401550f9a1d603340448356a1ef118422f8ccaa1eb334c0b78cb8a1e7190c324845aa1e3039c66850ef8902106483683ea9baf10bc2128dd6a1db180413450eb81160b0c06650e981b60192389c7130e3d3df60298f7ca1cf013c01550e586ca195c04f82a69f530ab4166876d1f5109f6156821b051a09f2871c48f0bd20f9a48dc4931235438616e836b0601437e1a78f2086a30dfc1728350a1bb084486dc5690b5d43662d985d2a1af17d486ac81110093d862d98f60a1a715b42d450d182460c02867c5690df543362b484dca19713042ac413781ea06ba098c137002e04c2864c6ab0bb5431e25d8f3ca18b12ec26e50c3858a0a62860c6450df5246e1d18402922f246c3768916a17f1a5c2ea43dd8c9a1a321e9c3d300360f7285ec79105e942ee0fa85a8a173158c25d84dea16f114c82a50b585be0d5a859c7df100e174434a84cea16312ec27050af8db6143a856c6db065142ae1b18249060542a625c84dea14f0d8c37d50a586c60c02851c3cd0bc1428636d814f0651427e1418f08a13b1f843d3509b8b7618ea84cc20b0715425e2b284530aad425603c8442a1271b6c0a785088fab1edc3ea50918b7e16f4015420984120332847c11d09bd423608881c6a1171e8c3a650898d3e18f2843c2830c7942161418350a1070b641a3491b8e0a246a840c4b50a8941fe161834f070941f602a87c11f163d7c398800b04a941ee042848b100141e604380e7019941de2b2855ca0eb01240525073a09a36ba838c399083e41be1f3906d9faa019a82ec49909ee41742a982090b190dde1588376a0d700d406d842b00cd41a62e0863aa0cf0354231803b012d41962b681dea0c700f4052506181f6075a82fc0fb035d41762a98ed6a0b719dc2f4865ca0b30c240a0505783ca036282ac4c10ac216142ab50538336054a828c0f5039606ba808c39b09fe4042827c42d0dce189a80cc647203141360d781b30206155a825c28d04363e427f8c5c91fe141262fb85fd0d61411e2b886fa874f0e9c1d286b0a08b0dac17f472f81060adc19f872ea0873d8c12a5041860a054a81fc2dd05fd40f624c8408a0771c3c48f50398e4e1f6c25650378c92190281ac5bb0bb540ce02d80cca06316cc2ea502f81a200bc032502d825e04dc07b82fea05719cc814c5c10c81409e25c8f3ca04b199c066502381e6056a810c30b1ee9407e12a801107cd407624e9006a0370abc2f586790cb93bce1658ef2a03316ec32050178b82182a80ac73d04ad404e32286409fe70a3c06a8ff2a0231264200500f85b20d02806c4ef02913efe4008fbea01700941275009822e08f40155007859619ca802c68105a5400e3c182d2a00319042dd85c9049d3ffe1cd84089f6f0ab40418fb69ffb17942044ffb8ade1bea7fcc225049d3f467cb80669f8f032c1c242a589360332150c2a50dee0a827e1c0f91e793e461568f9104f93b961e186531dca176a7ddc30b1eb61cf47ba4faf859603323f7c7ef10053e261cd83d89ef7192c15341d381060a340e94f718e4a1e0c1664f679eca01923b7c76f00cd20fe06a828f0106074e10d883e83a307440e986fa9ebb0e841cf86b09e2b0ab41664f038f261e1a77ac2af01aa00e41498092853f01140e6829e865b055436d8326864b0c94354832c90871b9c19c406980a201a241fc2ad1ee1024e03f8092907b015441f483b80aa3dea38ac0850e291c4602b871084f7020c13d483589063d9a418c2b105a520be0428fd0905b1acc77a482b8ae23c52413c1e31f7520962408fc2904701fc7e34821856a3e2240dc42f1e05019e028806680cb0144032425380aa094a04bc07f012d09f6041827c834b02040d243e980ae0fa21f3c05707cd1126042844887cb015c1f243ed80ae0fb21f5c05707d5096602a825884af015412b414980a605220a1c053028505160298144828f014c0a3414180a60502223c085088d112e042844a812b01fc04a427f810609fa226c08508991b4e35986d2903320d441547ed906a1fb23cbc8350f2d202641a8808902b20c440a479d90621e72400c83b1eb91f1e41d881a8f6b20ec3e347918f6a1e423bcc7b50ef11d4e3da87528e8f1ed43a347f990021fe23f7c8010fdd1f9640087e48fa320043e8475190021d423e7c8250f9d202e412880a8e2f210c38b4811908620423d9c7b310451ffe3d988188fb71ecc3ed45b78ffe16da40fc7ff1041205e3ff88168f431ffc3d047fd903e1ff23f8c81f0fe11e7e40f879e8eb3207c3ac4713907a1c4a3dbc83d0f6d1a6e417869a900720b434d4717904e1a6a2dbc8030b6d004e38b80128e271c4c00940d981b201447d74ff7867e07ac15b83769eb701547ad4f7581e2014c7ba4f2181163c82789c04b1e250a66045829888b7023422d40ab810e02aa053c087014d177635a85dc9db3017476c426980ba09a2144c08b05113b860458ee089bf1adc26f440380be100a0acc05b02b1056e02d815a80f7016403d40a5810e)) (q (ReplayFast.packedGroup 6 0x21ce7398d39051e39f2436c18f072115ce2b988599e5e031c062808d01161a943688e028b1b042c43245738b1a211c42c857310f221ac436886f8ad62412436c037018a0234043808b0112235c048901910de21b447e486f9226235c06280870046005408788e707b60e1449483b306ea34f2436c1a119b633dc184838519f12156448811110d516362b98d650da61634475870911e116362c688550aea21cc04680890ace156a42dc85b19d6117c672485b88c2118c6ea48558b1a21641b384e510b600dc06380c5070a164c1c5820310a9216e06280211fea09a242ac08b011221bc4468375067e215409e8dbe8b1b139442c8037018e0314010808910b6163479786d104d20e14439886f111a0dd468481a110d922367458dd106163962439c87311ea15ec48048738aee15fc486486f9c2e36bc1858dfe90c734dc677830b1a2d216e2728f2f018e023404486a70b26157a42cc85911421c2445348598ae6229401b80c7011a008c044884710b2216c29d81a10da6227443185691e5e1b4420488a70b2a15fc8398e2109d6387a431c84710b20684437808d010e008c00a808b0112226c431856b1132024480c88a307b6232a431c6d3108e216443788a7034214ec0638087011222742ca857f1a020244482889890b70234044889f0ac2157442bc6a71e5d15ce2b988a8909f15ac6cc457390fa1c3442d857310e61c1408786b7109e215c2b4890c90af15cc42b86fa909f1c2c08780870112191447c81a10c92234c048884e90af1bdc1b187050e16021c0448857111a366446d809110c6213e4278cf6911b023404380150116022447c888d03420cc48008cf7052237e242bc7050e16022c044885711f222340d083311c01215e6cc88570662225242bc087011602247008d190122215a42dc87d0e1a15cc46f88730e0a23a44868705018a0234045808910b641542ad855d11e20e142ba84b10d561fc442a821107161bdc320485b8e0a241448088db0342216a681c36311c5216e043808910b523a638288e8920f08440974905811a021c324847891c708441c848cb876633ea431c1a11201216e0488def109f1b8c68148038e0a24322b9c367120e216c42388e311420b6c361884f0a5e218c37a85730ace232c47a84b5011a022c80c8641120a16c41d984cf90061f942674863908e0d9c043801f002a02240ee81330d721bec32288629c131f944014907908e0d9c35b85710e1643044834e038c82190c32286729bef01e41fc843e9be719943434def811a021c0448cf71c221184709487d8e0a21f26ccc64f1091362e2e98d6190161e326aec3651a83021c0458d6098ef0b5c08482f691930b5c17b484786ce021c044884691671b5c7ab48878e0a22ca441c5692151217e6b181bd197d21761b7838c90af21740d088c8909302340438478908f15b410581da821f02340448563021d21164228857108e04444244857821604244414845908a215c086885e91031b3c79c48658966145c26847f18d9e04f428b810b09e63ca4268479789a214e617b83158f221f9a0eac087011602246798df5051e37da087c4bb0ab900de06281d51102043c6a08385003e056c369886b114a0b6c4438d8b06861e9c3cb911f0112229400f815302ba056c272813910ca35740eb8e1d18ee00dc18a86c9125100de043808919f2034401b808b1c06031c01182b5043a019438e87231ede1e7c3f88255067617940888539081610742018e1a9b17007c0ad808d034223f482a8d6592161c244944887810e02244438e0d1ed238926a0c1d5003e056c0878d409ac319441534d5ba076242a6a0c6d3114a0dd44944d2b90161742684c90106ea227a63ec02f090e41c2087c10f11bf03141c28fe2910f021c0448d2a90cb021c0448c7d10c9218e386870b120d043e00f815b1fca22040ea80c52246043c4318385003e056c7f2889f2152054c8908087110e31f410888df1b3206fc6a04c7da23235940df8d08910f021c0448e1d1aba33e446f81c1042237ba087c01f02a63e9408748738e0a21b2432d11b1bdd043e00f815b224642a444081d502a605740438089110e075c88e81a110ca226c6c591171ac233fc63e8111021e034419b80650f421c92432c01f02b642a488e81a10e1a21941b1830106061ab46ad86e50112022c700808719ee0d8c181824110e60a3c7044d5b811a021c045808919fe09044398091206e232a443c01f02b6448c854888103aa221c42c8d8b0342356a443c139110d356e04380891be63582443d12706de0e3a432c08910ca238c44381a102220cc46ad51278d860b6c386886503420d0c3d3879706220cc4443912586c60e42853c6b9214d37ce6f981c119fd448e0628385223d44861ba8900a23f3da41c7511d8e1a21927f2c08d01123f92781cf030621237e46f852711e9362e44d8527114122a638288a691030d9c00f815310b7080c1c841d5803e056c6c5888110b607547b48087011222a40ed856d223922a6440836710b5075600f81531102216c043808904060752440c0c5070a220244bc6f90721220644b801f02b61b4c45888a906622204455c363071122a61c7801f02b6054c36988b1010e02241088f691156445c29388a909723f8c26f511d8e1a22aa88dcd5d038233e288cc1bb037a33226c5c6d3116134ae7068d2b037e) (ReplayFast.packedGroup 6 0x2a7a7efcfdf09ad3f8653c870514ed3b9e3828a0e9dc32a743828a9a9ca71494293851116193936292851112d138c628d89789c0b27b438289ea9bf7090c1544df596c61c145b249fd8e0a27f25fbc70515152fd65fa85990b422fda42ec1f510b9352e382895097eb2fd42cf8c309a7f14942938a669a37091c804472f83d61cba034c0dd00d1024e06a80928fab18443ea4cfd81c63f122c1c4830b052c9606e90ee922b123c82d4767855e1d9a487c03120a923de3258ee6807300e47f048db8dee236a0d2c1ed034923ae35b88ea91e7123c88748ad8c262c923f8c4b30fe1222e0f7905890eb193c346427b856e09ea41ac0e1106921c606f88309013121c417477386c643423b8c61121b11bf616490ec8b3b191c84d429985860a62111c2c11dc107164458081010a01fc04188090c8a192c3238875121e08e414a87710f46240c4568223038a346c67e862d069e352c2ce8d3e838b088c32288090c8e243c445877300fe0214041864b10ea08e414a87710f46240c4568f3108ba020437e8e051c62071402385750156150c0d588f68dfb088c32288090c8e243c445807f010a020c325887504720a543b887a3120622b4040862d050e219c7298dfb069e39342cec6fd1241088e32288090c8e243c445877300fe0214041864b10ea08e414a87770fa2119c3b88f31010218c41118cf50b3a15d42aa854311ed167603f808311e6347c2ce8870844718c432288090c8e243c445807f010a020c325887504720a543b887a3120622b479886f7010207142ba854311ee15546fa822310cf011c12741c5810a01fc3b9808310ea0a543bb87d108ce1dc43d18903115a1d44798845d010223cc43881c5122a23dc2ce8542838b020403f808310ce02ac0e280470b3e38da869c5f10e21245637b86f503561564357835692070204041908291e71bd42d348e1893a234616280cc8e431c8403348cd84720a52438c7730dea021403f80830c96191c438890304720a543b887771e621f4423483ab0766238426e8081010a12c425d854511e521ee10590d290131c2c38386ed124d1dce3b9864d0ca6202446847738ee62334327890f0e0e24523b9c7730c92191446847738ee621ea404c6ed0e1623523b9c7730b66245c385911e8ee7020c03f8239052a1dcc40485d30c22187448b911f9fea192446a511d85ca0c9a88dc10d10c923660fa839090f71c1c43d865711b1224e1d590cc91171914445870711254466356860aa22716ec32385dca1e743cc31e510d81b61c42811c6af0655387e0ac902303351c4670f87109263087449850e9809604d286bc56909bd3dde36586c10d8e2ef2626c177189925ce4d4897307662602786c61f0c32188c5d74ebb9d763c3240dcebb1966206c65b4ebb9eee3aea831cb7107662d0a58fc6110c3e18745934b1d96422c7c58e4f4d89ee3d322a9c1030aa51cf639e8146937f039483149bb937626fc1d989bca18712ec2ac50bd8b8a00aa839c96112a20cc44db5071870a0d6c1ab506f85760c1c41d505582e60192821c6490b8e114431d503b806243a2814c21f04d13b9e14182a28fab16cc86c865b21ad1eee3408ee68f6f012405143b598ae05b46aa403b8842119401d80d709020e543ea8d3d0f763e2c3db87d7076a14a425447d58842119401d80d70a2e14741da87d50951400628b851d0a462d8a69bc5f11a6d3f962aa81b085330d2414c40d983c6036214fc5ed055e037c83e83ed001a00446d7429d9ea60a7414f4fe18526025a7efc7e70f220bea7a2c0db055e20047be871d00060192411c45d104532ae6558f771e893f4610e883c9f9f08e417d8f999ac2175a7bbc41d083e10647644f459e8a32aa7abc2b51eed3d1602f8eba9957017c02c8f0d1956017c02c8f0d196e017c02c8f0d082a32ca79cc36505513ca60b581e303fd311e6568463188d3b4688985f29d773aec21784311d813aee75c84331d753b162dc85dc9d871aac352850a8c1b0aec7e446098c1a1a943044e8b8cae3c1a72cc4530c75086610c8dae888f3f3c2234e2583d24432710c2390bad387e008800520dd38761b283909c37195437d48999132436270bcfb505a1384e25c850a9c1b096439e81489c03380476185eb1d8938062f685f11da137fe1ad838c9bf304347d1878f0fca21926f7c3151f45374602f805d1b7f16e430547ef8d961fbc7a2437783ca0dda6d7c2af107936660b68fe08e231c4412a4d3d872a103c1f24d37857a095268bcfd10fad342601e80e500f5340677c840299f3126c2014cef858e3e62675c39d08b5154e2a981b699cb0d8477141a58a7a0692538c1e901e205224f2c05303e21cd20c4c18902a927262aa850c92630ad412c490d809a11041eb490581fe13ec0ad490183de05221a8c35b06a117363c387910e2e20e42e686e891f323e44808931021a2792480c109022225f247cc9491392042c53848f580b6055400f80cc9147024445148f186b61bea475c4b911d31b6c35846938db61422348c6910d261e5a46fc1db03b2011405348db8b764064861863a91a716e42ed48cb8fa22032454c6db0a09229e1dc83cb0055228e0e48f3709a9228600b8fde913f0124055489d811a022c814489b8e1e242a44cd0bd101d2256043808b04820a82446d04300cd221e03c82768ae715cc37688871161))) (q (q (ReplayFast.packedGroup 6 0x1547a24b4b8af62dea4c4cb4b131146be2bb8b54a35b46bc8d691c516c534fe36d84c505d21ac25abc5711daa00ac08c84de932b2d5c4ca8d3ea487053c1924e4d8d5e0c9a537ca6f15712d5e5978b790a4a2eaa4cac52b0a4e2c6a4c4cb4d0afe2d5a4c3c987132a15fc4c449799c9a25e2920c99b0aee264a91fc6dd0d6103de07b80f90d6148f632586faa3df1af48f7523b85d20c9a100c20101993b8e1b6864b1dc51cbe10e872ea47313242ac52378ada1bea91ac381019948ce325856d1e0d48c691992310a5a144c4c9523396aa26142908b02a4632c3c28b8970a45f2614916c707130148ae24c8440a443148c4c0521fa442487c2968517161948a65ba89b3244f145c5c351fb803e47ea49fd2270a2a14bc49f52279456148c49e52258dae181a911c96d0e0e25c2910cb5313061484580521f92de144c4c8521d946228dc28b89429f333e6417a521b8e0a296a90cc70b15a9296e52d833312a1485e0a9850aa42b1af43608b88a4271af43618ad4952b184c30e8a94a4231b145c2520f948608e454b520d840a16ba905c39b0809482613a910304dd481e30a8bb8918332ac460520590661ba2901c13d1b9548061ed8438a3ff01e40cd51fda3c20bfa8f4c3b323d147ee00a8133235147e65228239153547de5978707165547c68f88b9aa37746ec51751f58c9e1a1a8f9c707170d47c63838b968b5315d42d451ef8d8e1b2455e47ed896e1fb28f6c56d1e5947ae0618594a3d30ec457a495b896a12dc5a9494992b6294c1998948a3cf1b5c35890bd8b8642f28f2c5c504ba182a34cc6990a811d763ed875ca3c70dfc1c451e1847a091c01551df8db2098c2e183f30c1547761fc8438a3b70ffc30751d98db63d22347c68f0ba5475e297851513111fb636787eca3ab0c5426a51d3a37e1e1a3f6c13d0fd947461d983b115e51fb63f685409c13382426a49878af215ec4c35121a24215728e7c2391c420a543bc880ea39b1e243a147ed8fda13ca8e5c23922dd46661d38408a25f44bc2eb4b8f971e1c148cc4eaf8a12142c24c85909a870eb47588eaf08c2350a3cbc2d7096a1e5a29cc10d0a7147263658af98966133a4bcc97915f214744b351bda37a2c1c28b896aa38f030c2c951c58a662c028e1c2490bbd470626186b0a37f3cc42a051bd8a2614b44c449798a3214cc4bc51bb8e0e28ca88dc10d223546e61d68f1ca36f0fe4220514987f245228dac6d907f2182a1eac7cf0fc507660ec81dd01ce029a00cc01900520f528d9c24b0bc546be8d791aca363149c295852f12d516fe2df823f0bc146be294852d163134fe5b28531160529be5638525155129965328a671512149453b4a6594ca34fc2988a6094cb29942958a6e956b2ad42958aa4a35b268c4b785251305448624a85929ca746bc7299121235946be8d991b1235d46ce5a68b630a3e2bea8d8c5150a562c1a8d7cb190a262dfa8d6cb530a322c028d5c6230c322a5a53dca7b150e15dc5404a7b8af615e453d496986a60d5404582ea8a3714d428d853112d10bb617685230a6e2c1a176c96b0a3e2622175c2eb05da00aa8d4c089010e07728d3c24b0bbd469619a90729f0f014c7c3411d8ae204728d1c60b0c0e126c20048d38ca6234a75ec4a11d791fde3af843c8fdb1fb43fb411d823a138a8d0c10921a107ee0fd81c28d0b1bd4342519f81223c9a862c563218946761e684dca33715a42d35199971a1c245cd51978afe15e45bf495b86620cd44ad51958d6e193c2b788f0a32701e421e4f2785ae04241978f27038d464638289d0a31f158c25d84dd21720e7402683d6a31b16fc11f85dca317158c25d804f2313012c27051878ca21a228c2c2e506b1460e2598b7aa3031c345d05161a2c227428bfc709163145365fb914ca1670ecc859511d84c644728bec079088145ee04881c8a2f3042c4a848638122218a8bbc69d0d3e181229cc53909ad45d640b87c0a2e71bdc1c84a6d94da1c14535517185ae1b3438b516f85ae0bd28b6c6d90655453e4fe914ea23714e488d516b8dc6174a8b4c469119617528b3c0470155459610885a8a2c70b5c19882f4a2c31c144e74a3d94921c2451e515f812211a25fbc70d17ed45763828a9293fb1c344fe515b8f220be28accb390e122d228abcbb70e122e7a8aac35b05ca0dfc1a9511d8db244728a9cd6105f14546406880f0f221f9417c869909a937d66fa87090e1a2de28a7ca110e1227ea8a6ca9f0e122a228a5c3b31e35452636b8604a28f0d941c647f38fe642028a2c3311595450e07a812ca28341442d4513fa27e1c3c3858b62a27f2d843868b74a27b44f4383870516e944f65bb870b16f144ee3769139a27244ec3838705174d44ee89c8ba90e162eaa89cc7090e1e1c345df51378ad6169a89ac027003604ca899c4c3005544c636b8504a25f1f94406512d8d561a9428248d38786234a895c8330f121f7c17b869909a144a612285e2a24f01041544b4b8af215ec5a551238222043449c4e4d8a523932890c51b0a622be275dc4c50d61206e75d881aa15f13140a890ae9f7f038c7df511f8f161fda887c3b118391fce3f9908ca1df125c3444e1f9c3e0662115d08304563e7a876c3b11e39434619888c8849b0f3c12685e0a13728340888b74a0b71c143858a9ca0b32a7c3838a9aa0ab3b84804c7070e16) (ReplayFast.packedGroup 6 0x16c02f850aa6631bbc8be849b07e24cc45fa868d26592fd60838bf50c224cd403c933308854cd637886f30d6646a443553338d661bbc066933301d608043468a0ca6671ad435986b70dde01241ed868d013a28325fac1070de21ad437986b30d6e2dc448c8a09099a03342d3820103be026404e8ba317ea0f6c60d5331a2fa01e408384ff032d4cbe994932d8d661adc35c932b0c222dd40888a9aa6571acc35b86b916e2044454b40379c6a00da994ca090c222832993c079236e4832072c6f10de646a410086f10de646a40ef80e50199483608386b30d6e1ae43708a7f16a60434088899113e2483403c93258406066a906c6b30de21adc9068e52a6471bbc3465241821a26ca4f7c6b30d7226c40868a9681cb039422048dd8de2083c2d748858d6e1ae44f78a7d02222d32430c6b70d72237443081111109261e4c39241134902ee07180baa08f1adc1b6904691d71adc195924d11d60552990c04501554c7e1d98e60a63b091432a8f388bbb091432a85dca63703a410a519d8ade4672938d27100554c6624e849520d14c5e0178fbca62b036c34092dca6273dc47c249ff8c3a27fa988c4b90db6053c285530f8d6e158c37d53078dea1be415352b78ae24ada934c03d24d1424e25c90929e57220c2b48f1b809a1372730cf1b09663caa6f6c5c11cc1341e9838d07037e37b2986c6530bc54c2e07a80f90ab14c263329068a60f070468353058e0e26da15dc2bb04ad39363538e4ca60717b496953019e423de42ce824ea1a7123c8694df181a2019a6b3c26304dd342e2b784e299f733ec0df81bb1a1533ee67d81c11be1357e6af81bd1acd341e68381bb19ed4bfe489887904722242049c02f01254bf601183d6a5f71c144d652f98e0a4bde38589b4a5eb1c143858a0ea5e703dc09641db86ce076a116c22d0511328e654853d19454bc624a8cea9e2b0a3c78a52ef8732121c1f352ed936e4bae38389b2a5c3005c97052e985b60d0a973c33112994b963c18870a5c70c741c74cf58106020467a40bb856602ea7d4c21b051a3ea2970c02707ad1ebe6648cb9197633043d78cc282bf057c96fc169198d3d661468f58a5bb0ab416952db8ad207d42d752d981f60552787c03f1e1d4b5e01f8132a5ab124c1d18408a5a741f41f392d1801a4b3e008883ca52f191c94b52cd8922198a965c36507114b26684826ca58f1bdc34652c588a641da961c0f302ad4b0608888c8a57f053c0cc4e1781b6385c0334a2985ae0cc488d4a279452289a7eec04f1fba093a95ec20325770d9c1c8521d88fe12aa870c04f049d19ae33586068227471401581130601170e2e183fd0c1504a609490e094531c14514493f927e487295cc5c10c0d4ade76a84dca56b1be426f52b38d2a13d2958c363207d4abe1b18249207d4ab6376914ea5573b4c13752a9809e3472799cf330a814436157910c9f7b01447de52a78fb61e12952c30b1eb54a8e24084eb1a794a8604582c101994a7e243839907c94a76144822f0c754a6e1c386faa01b07c480652998c9616ec12285dca52f16ec31e50c38ac6430a3e2c7df0f894a5606d80669e4715c479152938d5a1a94195529185b21c5a389c71300cd42161af9084a10f192c84347d58d8a1f5214ec6ef053933f61598cfc8ecf0c2c3b34e618c8a3982947c56b0b5d423e2b8908e849b195c126525d8caa44a2851c653214523de1af88f68073035401c52558ac2497291cc56724713de61ae9254831303cc0c4447780a63de223ac4770dea11d2946c2b10e6a1e0c418506d800a0044243841f20da0f92712c0811c494a2e0208f40a513170c2005287807e01ea942c2610c0d4a0e2ed918d114d4a060888fa2a4ff0b8c180527d9e8e49ee7928fa29e6f12d408584d11e6e3d1a93cc079234f053c0cb4dd185d20b9c36c8dd10b72477c45391a71e893bd61da8d93192a05846e54e499cf6392469a8ef51cad49de044808d0ab93b0e0a88ec2a4eb05442858aa50a1149ce0a8832aa4e33d14922414b82960caa937c66d0d1549b6334868aa4d71b6413191a2a4d3039405352678b7a0efc2ed526597162cbc2898b78a4c732547528d351d363a5463ec0d118f9498635686a5065148de12d8230a43f0d9c91b4b59a43e1c1491846bd8d7a2d622ffc5ff0d6141961b3820b20c9497e25a84d4a32f1b643054aa380e609d2537caa314dd2e3625d84bf036d2d2e8cb8b4b1719470636d91c0a4bb1614865525386c248da75dc3e3171520e63c888390dd1399e1df84bd09c13986332863c9c831b5c75d4e358112022c1ab4d199cc238b41498d189a4b39c473d828f1a69347604692529a2334447338d2505223902688cd11051a0a4c68e4d119a220a3c71a525b9e8a23a2912c609244a3bda91cc1a9247123a626088e8a4b33f9c2ad52579c9234d41498e7aa4ab0b7c18043b5876a05cc0b18c6aa4a70e74015525182860024400521185960e128c1c05b01fe44cc0ad4ab582aa0caa551cab50a622a8a7bbc6ab0ab92d667bb9210954b1264201432d865a0c924adc95b23062d62551caa3154a149c554524f8db23d14358451b87364712176c51b05d94936195924b81fe1ac2924cf45064d491e20b84311921491636d8eba822f045c01551c585c20b8c0154f4585ce0ba4015496b92d6259c29a8afa92d714bc293896a96f7)) (q (ReplayFast.packedGroup 6 0xbcc100933314de09d2100c2f3006e1ad435986b70d72080433f8c09178a00c40b9894f1356260c3088b6f164a0fe460242f381320bcc61549ef9e5a29da179c079006e026410086811815080635986b70d722a6c9208b74819300dc04c8c330dde1a34064820105e61ad434e86b30d4227bc553818d1856302c2858bfb0d0201045958bb3132a443a553c2f30dde1a345538bff08622d8c5fc4bff8dde1a34100820326712d8e2158431083e306c9a18c20954f27bc35a86b3179a2f145e1868116562ecc1d8841717924d0c5e5420185e62a9c100810d13dd2a9e3598c2d17fa2a545e8817310c225ba54ac0e92205218620c84252649032635a86b30d722a445338a9b0c3e30ca01bc0990d6a1bbc35c8037019221844a48c330c3a18843468aa7066625b24f9c70520e521860648861006e026461986b50d6e1bbc35c868d13e603a4103827511f2098c45649f38de60e241c189f314cb0c7490449f3a3521a7435186a10656017406685090932142a064c8610d3a1a8c108820d01923d240a7805d16c5243e04c8c328193218404c869d0d4203240c6850913e6142a064c0c9013230ac6058bcf01c6243c7da8cfc93e7083410886f30712017c24c84ff16c62a044f986ef0cb21a245324a818d461bcc377808b010e38d415385728193218437983890d460324044808b018a41c2064c0990de60e2410680c913e74ccc7d78c348193026434e86a1019230d47799330910b126c81948618e0a2184101888491e735742b948858d6e1ae45408b55022227ca430c6b915020cd44c9403791e6080c10686f3071202646158c0b10c2221407181070d3a1a8403c9279179e065c01b890f0e4a1e0c67e8c3505963bcc06683f50a092216479820304221c3444248f3a68202648d486f307121ae40b18173066a0ccc5f98bcf01d223cc3828a8091e7102c34e86ef0d4223cc28283f90d1a2a5461948f380b6302c61586ef0d723bcc27f8c350d12308c33e8cfd14ae1dfc18e8f8b11e62ffa9a2c70515394d063859323266b1c144da532b9eca0512992d34518494ab620c8c24952b1ad435c8a8d952a2a3430b8a8ea1fb0434359899104064cd282cc9930e0a2642796c3b314d52d8e34e86a10a12142c24c86f10d4642841c180cd24ee3aba497c0dd01b63022465c46b1196175a266c70915ad06ae34b82f482ef06ac8aa409982ee133404c892f021a2d8c3828177099a0264497810d16c64c8c97b4b638d662d8c991870f13652d8e35986f11e5a268a497c6b30d7224bc9919058925f14bc5b1492da1fa260a0bbd3230d661adc89e4099813205dc2668b63099a24b435b811121fa4caa496c6b70d721acc4978937125a1c1489151a78de22da40664b638d721acc4a793230e1625320bbc177182d29be03c819b041a065c3799279013a00dc06682c7071113362669323020e01e40cd8a6584221acc89c44cd8132469c9568a6f00da265460b9341183e13345324a6f8de23e92532cc170d461acc35b86b914ca394c8ec8c2d14de10845b152ad820e4c940cd821125594d1660f9343809e26528d3c099182e1bcc9a1881b020e1acc35b86b9268a4c940cd9339042229947298331234e29ba9a2c6f326870e4434e86b30d6e1a84108818d0a16394a9a0c6f30d661adc35c826b17fa0e44179821114c911c623883daa67f13fc96a533d8b6645c299dc11114d54cd635986b9266921869998860a6731acc35b86b91602299c99bc11113c14cd653f86b30d6e2d4c08889f0a55b4cd435c86b30d6e299408892aca66b1acc35b8df496c70cc458049fb93f604445b14205841a0e4204cc0990dc20812998c49b0a090816102841b085a10cc21386b50d6e306c5e68c21265b010c7c449958d6a1adc7c442058de61acc35b86b91602299c088810d13c225bc4ca8205072126563598b190d6e1c244ca520d97661c1c5db49ef8d6a1acc35b8b6b16ea187c58042018d6a1acc4d589b30c3e25ba04cd20d0d6a1acc35c80990402064c9919331265a27ba998c6b50d661adc5fa4b698b12169a0c9c6b5032614bc9918b69134e4cbe30b89a883274c8c0c94b5f96be14d44bf532d96de2a443088a9aa6571acc35b86b914ee260c08489ea933f149c297899ea64f27ac08689ce96d3064c30e861316d146a608386f10de61adc35c91a910892686293852f13412fd65b58b750c222dc25b7c6b50d6627bc08689b30c2226aa5b4c52f135d21560a9802504d10806999869f0d3a1a841fc86050c16142c28282630592127401b80cd00ee110204cd20d0d3e1a7404c820107f209843054201820e01e435982010dc24cac9928a088403026403c86e10402215403c86ef265a1a1c164827490ab01e410086110d6621549918a0c90ab01e408393248403041c35a86b30d6e1ae45b58a9102224c945014099a41a01e404e86e10131064e35a86b70326185c30e8b6683271ad435b80e596d2184c5b7409d87ea110204cc85500f2483499981070de21ad437986b30d6e1ae40c98b6b15220444501820103be039406683f1013a02641ed84428327215403c920d2666041c993917d17ea0fe4997819290ab041c37886f30d661adc35c91a910aa239a997c6b304021a2c9974bf5a2fa0fd41f883f9266613fc5fa868b265900de35186f3006d4c9e9069333264e4cc2999c69d0d42) (ReplayFast.packedGroup 6 0x24ae495893b137a04344dc493b8212042c50a492b927a24ac088893a985743dc6ce4bff97fe36942318cd097ff119422f8cce96df037468b893293a312042d084150959272e02783da88e3011409a404980921ad435b8470932b013409a4471873a11c2499c45f24391cae39584aa8cbf01244ca42b98572197a491c93313ce04344e5454b8a9606ca486d12322f22742479c6ad0c6a41c21a6c6b1069a190243ec3ad1b3d15268538367026111b6236854925e101f643e807d010e022c37186e11a4921f6479807d1aba21f246bc70b11ad225600a8021112a093a1acc4b30a2a13421aac08d011602241aa83590df21abc2ae4907896a042c26848f380fa1c2c03e88d78e0a248a401c70d100522561b68d4090bf03141c28b6290b3098c208484f810e022c7bd482d811a022c04482a10abe1bd435586408543031c046808924b106f6148828f1ad101f603e80c7004620b47f582a080fb01f442c86d5255e213c48c81bd00c22ffa42cc71300f9213e0de806100fa11ac389c35d112a15ca235c26304e901f60de807d00c20054010827714de093a09dc859054101f603e81bd10b201840438d5d263a09d448f891304c6184448c4093812211aa03ec07d10b2024c1088d6481270e441b2835b0ae501f60de885911222294028808d010e01f400f801510a6054c197809310d604b4084813b1a9e36346638d8f01e21c4a049c1b9037a216444888a510a60cbc00f815300c20314043808b004209d413485e5109e39b473b8d2f055a0a3c049484f837a21644488853065e0234043884f1b8e31f4671484f9122214c1978061011a021c0b7926282770144046808700fa02246d68e1119ee383c09d8713827a0e64068802f083e41b438947cb896e45c21afc85f1ab106fe6828deb037e358a15ac08b01120b9478442a786ba15ca0deca6f03790a8648f8707125106f60628021037a0ad43768913054224641348611123e23cc48f8087002a022c010835d04de093c328835f054d0a86376884f16c6214c45280c5010e022c0449071070a1f2c1ae826b11220a84197887925fe38b471d828f1a19213e376891300f2230c30f891f120e01e446180c5010e007c00a808b00420224838838506b6357447186af0d520d741c88879049e242c0eb8d110a16146447647cb8d5244622c8ccbf0b9e332a223c5930ac2157215ac6d512263fac48f861112321b641319016837b06f415a8447037a143c30a86d516dd143e36a8912888f1b5448c41bd856a06f422385910bda143a2c8c0c5018e022c04485910ce610443569071120d1646062802104d232242f4850f9e5e2462223c6a50823031c062808d0116380a15ac0c50116022461582b50d521b6483842b5985603140458089202e0ad430286ad08210ad64279017088e164415a8139185606f406380c5011a005404580212056192c3e586af062e143c46b83848f97031404587ca909f17042238591056a04e461581bd018a0054010860b109e1abc18b850f070a357446bc35d1fea4bfc12788ed09de320a427c08b0c1630ac06287cb81121042223cc2b088e3fd46b24447818a023404580890ac2157435386ab0d5e182c208c26320e10ad62f281bd011a021c0118015056a1f2c61d8c670b2214ec087841118c611041ec44118732121c2088463088e0f9a2c8c7cb018e16442ca8c430dae384c489884f11ad1f2e61580c700461f2c36b84f9187a164462189131896213c46b84dd121a42a2427c84f123e187c5b748d791ce244c0de8023002a0f6c46b843f0766230c20d8c9e98971bd444e4c3d811a021c01180150112043c92a907707b63cbc21f88e71216235c46185251a851f2e063808d003e02240ad85930b2a0c742b08f77232d0ad6615808d0116022415a8c751916317c646853d18d90ad6615808d010e02243e58c6d056a311461e853d18950ad661581bd018a023400f808b0112314c63d8caf091a07b462d85e5011a01f4182831d190a0ad441d80d71959314e61581bd003e314c0ad831d0b82465a629cc5318db0314046801f01160224636907102b61b4c357855f11f931b604680890db20c748cb86ab0abe3cbc47e4c538732121c2f280c50116022427286d707da1f047af8c5320e21abc2824c5ba0e2056c35786a90a09314e182831d126231cc29e8c868f9706f4636808d18ce0e640448c5b091a14f42f2844d091a1f2c7c583ed09ce31aa621c0c70da61652483c90711e530ae5b186d916492d8e48392cb0ae5241e0458089120d2c96131860b0d5a0c9a483c35b06a90d76045808906ba42d20decc91164a3fd40448c79010e310c00f801518561bdc5b18ca91946211c47e886b021e06f40df8c7f120e314a654c08918f2021c621808b06ae0b9416f88a51122211c197886b10a606f41088c7e994722c40d0884710d530ae44e8b25964a21645ffc9130c2a2dbe22088c296c724a448980c7011a008c00a808912162d8c7f385910aca043c46b83db11ce0ecc64c4b63811231e40468ca9194615ec47e88ed0982157a592c6ed12312b1632985da832f1944346414d822a05340cb4aa7805606b44b44a6f8116023480c46858d0a169a487c70d0e162b1201bc03705e71bcc1c8420197a24ab461640c9892e401a01bc0370d661adc35c80c916a643f453f40c98dde1a3408380c9121e)))) (q (q (q (ReplayFast.packedGroup 6 0xdf21f2c3070f82332466b8cc70612334c0b88842854b0c1c66b807d01d2016416482a4860f334c668876719ae01f4074805907ca333424d8661198603343b38cc119ae0b2c6648cc501c61a04663830710623c2c7ad476799ae334c3b3842d19a12c5e669804319ae03a403d843719a20f94666476799a6335c6608cd90bd6331466386790dce189c40987c70ecd1f066638cd7162e1f046664b1780b203a403e82c7019a334424d8cd90cee126466a847d198a1a2c0718cd30dce10b42cc84ad0fae2054314904f0b9617941358591073610dc02183d9080a220c58b4147a02a051a330c49b01d2016404588d08997038c66844ab8582330c0418cc50592336402982ab01c6121433e84ca84b3336433e848501c6179415580cb09ca0fe43308cb900a607bc12c8cc10582330c255911084b307bc029830d1b321cc47ca8763001e09626ccc00900163832330c3fd0cc1363e33e8fbe9b1b35940ff4d8783c607946bdccb9063a33226b6c0fd249535a67e585929acb05740b3815319712b76156828d262523a60f881ed03ce32e465d8cbd20c22b7461c446d858e2f54012810108da1ac492286d704d111b60768027004a04e404484e5058e01745ea85f904d20c144748cc7198635940a2873f1dfa1e0c391846d215e3bcc80e80cf0cea4b74662446d8112126c20180cd081601dc067846c9acb32e40b88cd291d30c5c1a7863511d249140db4d638f721ce46ac8305063a32e4663816d028d356676c8ed3199a179463a83ea9a8713fc66a4d4189063ee269bc6371a2f111c2ca474580be1d12682cd99198d1d161a7855317aa34146678ef70aaa13f40db86390e89341624c90eb19a6033c029847f010a1ccc3ac816b0b4207fa67bc5eb19ad33763eb87d31efe4942657c305063a32e40af8f74995b0794158880081e3107c1f38fd51f6502c604182b70e6101d60a7805b0336334405880b7090211fc2418485199a333c66a8cd925aa03c4662405b99a2053c02d848108fe12146668ccf19b202341d192d51dee01d436c860100de492203ac47d011a12042418485199a335466c83a3080201d47794ca99eba439a651c05d17aa3e140328cbf005a087c01a802b1eba332a646c5ed19ad2b7663d8cc501c600cc033871d0f7231f466c849d092e33546678add253d322e66b87c18f823342644c4eb19a5321606e80669907320c1f347c199a60f9603e80e900b20f9400680110732333c3e08c85092e32242f68cc105920332644c0e918f6016424083eb09ca13ac2738cb919aa063496c88f51de632ec1648cc5199207ac66080e31b5d1f0666c891519890f9663d83e519b217a487186770f82205c8278cc687cb03a463d8481190a0f9c1f285ed09ca13ac2738cc119723354164818d093a23d2642c07d01d201643e08f5f190a3e2c3eb8c7b0902127466a8599198a321e07186810959321606682ab058a0b246618cc1043a17b412a4c83a2ea189256ec4e719a520f602a8737107a1f34008844c9393020c7e84905802234da446c91519ad1ece78582568f5f17ac7ab87690f661d9e80d8765890a33422fbc6790bd60abc396800b0bee0952396c2af00aa132e39a84ab903e1972237c6790bd602dc1578cd1122a333402f84930956132c664846f21d6330c7ab85f78ed21ecc32e44cb83e607ac66a8555197512ae33c850d08ba12ac80d881f0fb111be12884cb1976078423744cb84a2155466a81e708df32f4074827487e732f407581e51de6332218cc00100162232078c5e50932017c3008cc119ae0abc03e846f019a33440748c3908620c6466780f109950c66042847f0e5903c666b8cd101d230e42188601198217945ea831919920fcc65c80f1061a332c15d8f6320d50fce1f983f900fa17dc2f2805f120a0c1415d8f6f0e3a3ecc033815d005a055407f924e86330fe4074849917aa47ac2c984430aa2083c078904906320562265c49900be335c03e846f019a03a461c860119823bdc27f8cb90ece331a237ccd70c0233042f282cb058a33246618f570ec61dfc6688681106111b67d98c3881e3180465c8bd508da03c44e486370c564a6c3d740f188da18046608cd7198a0abc2f28bd508ba11bc66880e30d024a6c66481ef011a017c3008cc1092a2f5466480f119762724265867118fe03340748c3881e333243008cc1073a12545ea819d01e213fc26589050cca18dc6619185067e2b72078ccb918fe03c41868c390576010c07484370eca100403d8efd09ca05740a144cba02217dc02f839d011a0f141e083f9120a493c07f8551099524160ad890501fa412263fccb921ea3f2248accfd05661dec3e3891498fb3314159867d01c6106466b90030f821c947e690e298f710546694c7999a6106c66b4c75883a334a639c48119a1207633e8c4a8cc30afc24284010806139427f85e519aa334c38081f30cc2160c3fe881c86db19dc668434986920db479041df890a037433e90391f65026e1b6809b03bd31b626f908f026d319e6338c9f08323ac2633c40d082632c24b5d1ad12d646c429b853112f5317e17f8f43009604ba5aec52f0a6a2d7262dcd6d1af60a346c34c5389ee13f41144c4b81c63e42621d02904ed30f651e8705142b1c3451f49bd937a0a441468ce0937b33741478db4937324344c2493d8a061ac249dcf452159) (ReplayFast.packedGroup 6 0x1cdc3e685830e9603b45ea8cd50eaa333c29e81a5067e330c31a86b1089a0e646668503059d1d5665d874580aa18dc397c72f1985198e5ea866319aa12342448ccd199e1cf616786331279198e2ff8c73199917fe27f82ce8b070c8c15d80fb197607ac15b8cc100aa020407f80fd015e2f54399855119aa3344240847f199a333c27f904925a915462418cd086470aec66c80fb197607ac15b8cc100aa0204057832306fa1ccc39887fd1f1615442728583199a17c496783ec8b07139407d8cbb03d613fc66a8cd30e02160c668455181f632ec04080af03d60adc660805506fa1cd440f855119aa33dc38080af2599154615b8cc101f632ec04081eb06fa009c81e8ccd0be241bc663437d81fa03ec248848f091633546668ccf1e2e4b52191ccd9056e330402a80fb06461a9436b86d902b21d942f28cd9197607ac1b78081015e009c00b801d004a1cd4399881f0eb2198c3808cd506fa125498c86430dee192c4b4828886fb05740f5801d003e03342c98597041e07fc65e432381fe03f45ea85c10d610ade15d837d199a015c07d8cbb056e0c7466481eb01fa03fc5ea83230d620c1404080af054a336466884810e6a1ec47fb863519850df607d8cbb056e0c7466481eb01fa03fc5ea83230d6205441828081015e009c2fd82cf25aa102466c8ccf08fa12646688cd50abe038429e870111fe1cd43d8837c856f03fc07e802517aa09a415b8ccd05d717ec30186b08577038466842b797aa03fc07e802504d2139c66c82a5854a3342057c02517aa0aac15d82eb19b202bc13482b7197203f407f84e6856f007c155801d05d6336401282bb015e09a433780cd19ae199415b8ccd016a03b42a88591187217fc315c16d198d17fe64481428b23086c03b8073197a3314668815f0d02105c4b645518556009415d80af04d2335c2f282b7199a02e43a087c319a2105c64483ea815f0ba418282eb19b20adc66682bb016a02bc0768bd5198a0ab41588cc3199218d418e831f0d6232e466381031976154461c821b197a335c0af87668aa305b40a08efd0e4613f663a8fb289ef009c01286fd0c0218cc1748550856f0aec27e82e9056e332418e859109ed17e60198f670281164665c80270c020b3c262846d02090ade17482bb004e2f5415f82b719b2330c30086350aa3491416744fd8576009437e84f785d633620a4c1490f7e4a7a273c5f90bfd0aee15d8cc0895334dc264859487e7334c0bf8cc6872b121415f873083cb1f0c665840b0b4203841128ccd00ae12044e883951a7a19d433e83e709ce33642f28cd50c6e40746618cc901060794656875503fe05f46634225881616840348cd5090608666438cd680d30e8c249805f081616840708cd708861a0464384af090a117466c86330a1a01a431b862b206a154465f8cc3044a0b3c3388218844b0104340805f17aa13f492d928b044a1ac437e82e3049e3304145821d189505ee0708ccf17fe11fc254406983ea017c66b807d02f60fcc034417b99ae01f4119840b00be10dc665859102f6332403b8ef282f71a042d080e110e21dfc3c08785102a1d643ed86251e5212bc2f28cb9267e2ffa034cc3902f601a20a3c21b197a334c2d08cc5093601642ba848303ce16b40a3840b19ae01f43408c870fb21e0c4388cc90596086603b80cc828f120c0708147123617943008cd7198210b445c8218828f126c667814719821804201839b199611d487b842115e1051e042848301c201541578219221617943e984030736332c87b8421095101ae66b806b07460e6c665847517fe3344211821b197a334c2d08af1198a1a0457987af0b5d01ae24c821b197a2a9420084e509fe334c65c806b1982180466c8cd705d63344242814685d70acc662414783c6014c07085a10cee10b466e84ac80d701ac668821b197a051c15dc2af1989051e55285e50932100427284ff1972078c15d8cc901c227247128cc30e8a32ea035ccd1043632f424c840109fe32e40f184f709ca2a942f2805917aa02e4242847f19b2333c824808d0576332477982cb028e0c141c2806b05d50aee186873d0575233e10d92df197922162178cd28f43006c03d40e181ba03843d048319eca3eca3e0d0f51871198621886608f5f1bd434647a1997a086c61c476d85663e3a3b3cf750e7e1e844218cd28cc3120c7de45a38922335c66282b30cf2037c80189e486130c2466343e589d2334a1bcc05f00fa033487582c7198633043d78cc4860f154487942cf89361022152c88d198909ee20b8c8683fb015c10d8cbd03c605a424080e1061209ec167873f1efe1ec43d0875701620ce419b81fd060e02041524307838e1d343d190830e0a0de2167c21b197a078c02b814100120a9639982b1198909ee10d8cbd01c205a40f187590b4607fa10dc21b1916333210dccc501d2335c03e8307054a0f9466c818d162e1f0466486790436335c66c86790562332c23e849909263354668868b199e11d45ff81f3084602144678d8e84370c1c1358cbf0f8233241588cd700fa03a402c80cd2542097c6619061051a086c65d82cf0eda09ea1f2c2c911090a9666b830700b203a41528cd500fa126406682c919b2331433c82ab2542330c65c826b07ca32fc3ce828d0efe0b3a152c3070f82332465c81ef054a336415f870107ca331c3cc83090f5a)) (q (ReplayFast.packedGroup 6 0x33442418cd482f702b407d8cb919a211fc66781ed198205161858cc6828733440138145080602b418280fb197205ec61c90f5028607bc0f48cc91976331483f8cc3187203842058cd71f661c943c193148287009c0a2840901f605ec61c90f501c2100c20584e5197203b4418814282f7009c0a2840919a6100c20584e501f632e4076801f043610dc4678cbd1996078c2d081430e821f6c662822502f5051607d8cb9015e03b423e8499092633546678cd103e2021407081451efa07ac65c414581f632e424c83e519a902b607d8cb9015e03b4056847d0932124c66a8ccf19a207c404280e107ca3e52056ccd1015a03ec65c81e519aa334c15b8c39028a331215bc21b00d605ac65e4145804e02b42008cd301f6051477e90f5085e1c8c10e41e581c2009c05684030bca100426284e501f632e405780ed17aa07c42418f950102366465d8cc102020baa056c0fb081602b477e872303ca30e466290f5043b132c7d941ed97aa121427b8cd883cb02b43a087db0816007c10d8437197a33446658cd30b4205ec0f28cc483c34a540028252815b102c07d8cb9004e2f5410e8cc903da02b405b81f103c607a466a8cbd1976086c080810318720784660814508120adc82490f104ff09fc66c414581f632e407684e521ea051215bccc5015e009c5ea84090bca412412b8cd90ed219f43ed8d6883c302b416381e083db03ec65c80ed03d9087607d8cb901da07bc0f6c14103d7233c3e041e1803e007406680fb197203b40138bd503e2078c0f48cd5197a32ec10d905d020230e417584090806139420590f526563eca0d2c0fb061232e20d1c26908120c142728a7081fb0c3412940fb815e03b40138bd501f603f407f8cbb0102068c0f081eb19b20b2c16282c9198a33246618cc109960cfc02a81ed043a33342ff8cd50e7a333c0d284891ed908760d181eb19b20b2466082b7058a330c10e80af191a095215bc1a303d633641648cc101f632ec1658cc9058a330c19f821d015e1cba0f6c1a303d633641648cc1058a330c1658cc901f632ec2f2874483d733140f58cc103da30e402880fb1976068c26581e1010202bc130837d0e6a1e0c265876d19ad07b607d8cbb034607ac66082c719920b04661833f09963ea41358cbe83d71d940f084cb0bee335a0f0c1a30196030407d8cbb015e007400f80ad03da07840f58cd5197a3324779821b058e336461c8cc104fe333463a90d284ff0de466b41a381f632ec013801d003e0adc66083e7019a033c0d18cd904fe333c1908ccd198a0c8c0f68cd509fe1004205846f19ad0c8e00f801d07ce03341918cbd21e2068c66c8cc50cfa121406782b7198203ec65d8081088e1cb2191c1a319b21d9419144478346336415b8cf719810c8e07d8cbb03c20adc66081a319b233dc15b8cc100aa03ec65d8081015e007c00e83e7019a033c39a881f0346336432e836d19ad0c860d18cd9003e00741f380cd019e0adc66080fb197602bc2f8848f064232f40f087328643033c10d90f118f6434c61c427f83463364245801f003a0f9c06680cf0646332415b8cc100aa03ec65d808101fa02bc076827f199a0c840a88f17070a335419e81ed1eda0692190c27f199a068c66c848b088a007c00e83e7019a033c1918cc9056e330407d8cbb01fe02bc0768027081217942c18d1719a909fe0d18cd9056e33042f884868347007c00e83e7019a033c1918cc9056e330402a80fb1976020407f80fd015e009c5ea8633199e1d2c19086630d6218d44798cc3060a054410e8f5b0ec21d8c7c687c90e6209fc0d1844a86430f9c3a586730cea2f5407d80fd01fe0c8c6648633199e007c00e80cd019e32ec05780ed0642111c1c2833d198a0b4c3be8749034a335428084a88e972f5407d80fd01fe0c8c6648633199e17948248487199918ce3198637088e1ac2243c01f003a0f9c06680cf056e330407d8cbb015e121c39981e1197a086c8788c7b0e2230e2399cc7925a5160e02a808103da20ec39983050e960e1419e81a48897170422682cf07323332223c32120e10f9e15d847d056e330407d8cbb015e0f9c0f681e119aa32f424e8499043633646668cd1187217c463d871087cf11f415b8cc100aa03ec65d8081015e1cd439887371ebe3e2c3e6844719b2112c2498ccd19a217c4482847d18f60f9a225c0fb19760204057847d056e330402a87370f9a111c6678cd908fa020405780550e6e1f343988f971f161cd440f859d089614f466a8499199a33442f883990cba0f9c2508448889711f40138017089a112c1cc839708ba333466583d7081610dc61c83f31f65111e23e849b093a125c6668cd50b06333a191c2b71982015407d8cbb010202bc0f583230576111c23e849b093a125c39b8ccd19aa333c3e685838a7a20ba223c323057603ec65d81eb056e330404080ff01fa02bc5ea85830bca412466687451986111c31b8cd5199e123429e883c8e8b02bc10e833f1eae1cbe3b08f8d04fd111e31a86370d621b5c22387548b070c8c15d80fb19760adc66080ff01fa009c33185830e8a333a2c1c0270646160c2ff8ccd057603ec65d8081015e07ac15b8cc100aa03f407f86630e6e1f341cc805517aa113429d87550d6218d439747558a0216522c1c323057603ec65d8081015e07ac15b8cc100aa009c07e80ff0cc6) (ReplayFast.packedGroup 6 0x3212076c1e3197902b6668855119aa331402e8cc1055e132c0058c39015a03b46648069199a017c242847f19b2333c0468ef2815b01a4666801d029202b40aa414980d2333400e807502b602b627f81e480d33344662805d19820abc0058c39099610642408c8d0e2101760058c3902920b2466c8cd103da01740a48cc519a20b0466182ab0996002c61c8cd7086205f41308cbf123602b202ec149059233646628cd10cfa12141608cc301060b1c66482ab018a0174265800b18720074205817d197e087c4468ccd19ae01a466a81a30bca0fe4133815b197207bc2554069801630e4028801d03e61984400802d0fa601a20bec033051a3dc403340ad843e33140058c3902920b0416480cb018a017400e80ad20d6332c027802b0742190a0a4ccd100ba3314265800b1872014466b807d0d0210c4066847d02fa0a7c666891519b20aec24e849704d233546678305044a02140a48cb9063a4a34664414989de052494f80030f861c9c0b5417d801630e466b8cc5099600740f38ccd0c02126424983ff19b23354667826304ba056c0be821c83cf331448a866f19b105f60f88cb882d71064642415f884a2ffc1cb8c850e3a1ed422441479aca32f2070c42f0b3240e464240b39a8632e2034c02b07360e8c6658ccf084624ca005ccc50016334202dc1eb035d002e10d8cbd0016330402d8cb903c6057c0598069199902ce66b86810996086c65e830b03fe1d5c3ad8f7f0f064b7443882d50eda330c664828b19b2089c76c90df195e32ea034c21b197a016c65c815f03c6331c2658cd700fa016448a81fd19b23324034859f19aa3bcc2c8806ba58e0e42034c417090207fc3ae8c8680b7086c65e800b1982331c66b8681003a0c2c02d81531b0e0c7466482b110e203843c28ccd0fb6120413d405b8616086c65e800b1982331c1358cbf19ae1a04265815d00f2334c21686e700b633344e887d70fb21e7440a8783067618a411c82d480b7335c669842d043632f40358cd50b5a120c0f38147117222dc02ac0bb19b1002e66b8681043632f400e82af001632e41858055199a01a43c287db19a610b4643883519aa13fc0ad805b02a901a626582d280ab0abc24084170bda321c3eb8f8b0ec6407a005c2af0996335c10d8cbd03c6002c6668481082e4c0a005c30b19a6002c10d8cbd03c60abc02a8cd70d02132c03e8059085a350466a82b700ee10dc059848508fe33646678ef300d2332497287d881670abc02a87ba8017086c65e81e3055e01542658cd7010a02cc0058ccf0746124c669842d02d6321c3eb8cdd0ec613947fe825481c332f4070801d02aa13fc6698cd50b5a05f4241884d10963daa185c21b197a1684669430983ce32f215dccd9092e333c24e8cd5010a015c070847d043e089c65f8cc3055a3d6411288e8853f331434084cb053e087c1138cbf2096330a14fc493199e021424c8cd509363364265801d04d2089410e8c39043632f42d192e319710876218821c844b07c40f98d7a843b014404282b308fa363c7de90f7005a0e6c77c41a399a610bc24c805d00a22f546628225081213fc6298cb921ea087438e8f970e720a7c0d18cbb01120334152c17b19ad0a7e07082c705820b246648cc319b207bc0418394844b0e6c66580350746333c669842f16de1a0466b41eb867a0dda0d2c59319a905ee663817b0e461e7c03080c102fe310c182884282f7033c0a2ccc702fe3eca081c01d09ca13ac65c831d02b503ee15784cb003a3e5c3b18fb303c2057482090f481db32e40f78c7e8163330c8848cba815f192c15440ad80ba1c943c1807d019a0b246628cd909961db200ec0ad199a31cc66882bb034a007466080ad199a03ec65c80af016232f40f18c8d02f502c60568ccd003a330463d8cc5043630e4646910c803b02c466a801d0582330c04180af198a132c07d8cb900a60b1c66481ef0e6e1f340a280cb01da040c65e8fd3053d05160a28cbb015a333429d85551012333a081c0fb197202b46668c89043630e400e8cc5099603ec65c82c7199207bc1608cc3010602bc0f5401d816233540a28cbb0206040407d8cb9015e03b400e801f004a2f5415d81a5054a33642738225093a09a406683051f2a078c0f78cbd199211b4109859283db31f466641a5815a333407d8c89197102c60a28cbb01620694182802503da3304163826917aa040c08084e719b20a9605682a5199906960f68cc101620b1c07d8cb903e202b466684ef028a32ec0818101015e03b40128bd5201a1d043e182bb1f2a020c042800d1986333c1f685e504d218e418f86b081630aec66480ad199a03b407d8cb9034a40343a087c31efe07b466081f109de051465d810100a602bc0128f950162003466183ed05821794112826919b242b438088ee83db07b4662429f82be3df20f6c0fb197207c40568ccd09de07b461c821b197a0a7c66b41ed899603ec65c81f1015a333427780af02f617c466c81ed044b020c0428cc30c6e333a0f6c0fb197202bc0f880ad199a13bc0f5c0ed21ea3df20bdd07d25a20fb20a2ccd1198a0aec07d8cb903d202040568ccd00a602bc240873502871e0c8028cd6815b03ec65c805302f62f540a180ad1982051465d81e9015e020415d8735103e335c3008cd90bca0db432e41458202040c17540ad81f632e40a280ac83cb))) (q (q (ReplayFast.packedGroup 6 0x33241568cc3056633641578cc1017202d40068cb900aa033c06180bd001630e400e8bd50c023b6418b831f198e46640b684e51946358c38e400581d60152000c001016e003465c8055019e002c61c8cd1000a3414660400598e633340058c390906121466a8cd90c02068a000c05d001a32e400280ed000a003c38e87b90ed6003465c81e9197600240008cc1198a00740088317063e00b4666805b197e09f466182272212437c1a480ae80b70154878800d197202fc05e801d17aa01a466592a319a500b602a90f1001a32e40f88cd503d232ec0058c3917aa068c82e82ea802301548788005001e1c9440b800d197207a465d80090002330466280cf0182002c61c801d0022330c56e8cbf2052331c2f28cd70d0210c437186268023081c8844005801200046608005198a003465c8055019e002c61c80511eaa00b40018035006611dc6658cbf060a02b2002c055003a2f5404180850102330c6678cbb044e0d3c88490df036e192c2a7929b01350006006800b187243d4004800d197201540678cc500021c74391872500221d643c18cbd05a6078c7f4400180aa033c0058c3900ca003c000800480233dbc39c800d1972015400e8207198e4a9481080b0801f01540068cb903c632f487880cf001630e44428fb2800b33140068cb900aa033c061800b1872014440087311eaa2dec38e8763000a13947d9825508160f8c2f28407199900266628055019e002c61c8051001a32e466481ef00121cc43b18f7f10021c7400880c300b6332c03a8cc1061a183441d81e101fa33442f28063001e05ac4808ccd09ca3ffa03ac011001a32e466481ef001630e40288055019e0024400871d00b6332c03a802d006632fc056c21f00aa030405f80bd001630e400e82690bca00ac68e839b199e333438a8cd680eb00440068cb9199207bc0058c3900a20154067800910021c7400e8f551aca32f405690f080b7002c61c803500e900260088cc9001a32e402a80bf001630e400e8083010a00040048cc3199e016c65f82212552332c03a871d0e72331c0b6888a80eb0154067800b187200740a4806521e2051a02dc0551992004402d8cbd21e2002c61c8001019e335c34084310e41016e0058c39010232ec0428ccf001200040068cb903de0154067801d02ce415c7c281b90e3a1c8c0d78fe50f5a1ce43ac833d19aa209c6c6857b06f500466648011198201d402d8ccb003a020c6618227010a333c02a80bf255232fc0048305001a32e40f780cf001630e487a85f8815b002c61c8055019e2214033405b998a01d40408cbb00120c140068cb903de01540058c39003a02b48788cbd02ce05047d3873f03721ec402d40ad80aa033c05681430e4902b60058149187101d60068cb903de002c61c8305198a1cec6634069843e32a2008c00d197233240f78055019e002c61c805d0c190036669800b187200342198cd6801b01a40088ccd09fe3354669800b187233140068cc101f61f5c66884830b320862008ccc5001a3304157806909ca01d438e87b91ede31e4646825500220fa203ac00b187201540678cd3083a0512006c075199a002c61c800d00aa335c20f80ad02f6334a056c01d04c6054a03ac00b187200740068153063601a436d805501862f5427d83a719a60bac201840b05490036662806900aa033c06080bf017a002c61c801d17aa053c0068ccd09f6140c27f8cd30452335413486fd07fa33640158cd7092200b433c80e121e2066a006c15d00aa033c0058c39001a1c7427e400d8f7201a40a78cc509ca002c61c807519aa123400682b3055a33646ac8cc2801b002c02a80c1001a1794621400d891a1ee402a80cf001630e402883eb07da106400690f10612200203ac06909ca0154060800b003a2f5427c850120a608a48788c7b04d212042f283ea80d33344662800b1872334c217801d02b6055403a815d00aa033c06180eb041e3ecc39387db043216640d24055801630e46628069199a334402a84990936335466c805d19a610bc2cc81de80bb002c1f98c3880ab01a4666805500ba32e40f78cc903d232ec044805f03e2079466a405d816633440568069199a331402e8cc1055e002c61c801d02b60554182815d02fa1c747b7825304ae00142f292d51ffe333c0af8cca82fb02cc6688069199a002c61c8cc5099605247d98ccb08160e6c20040b38166332402a8069199a017c0be8cb903d207c465d8cd501120796779827e82fb33440568069199a01746608cc5001630e427f8cd319aa10bc2cc80fb0fae0862059c05500d233340f781f30165015666880ad00d2333402f8cc500ba3304157800b1872132c02a8cc3011605f46658035084a05247de8725010a1e0c6678493019a0b1467e8cd882fb0154661808b19a202b40348ccd00be331402e8cc1055e002c61c84cb00a20e6c0be8731010a333c24990eb019a33241628cd903ca179412c831908163bda0f2c05d198233dc48b417d80aa330c0458cd100d2333402f8cc502fa079420190eb019a100466482c504b107960058c3900a23314265805d19820abc0348ccd0926333c24c8cd522161dec668849b1f8a336202accd1015a01a46668cc500ba3304157800b1872132c028808313921cc42f28f970292332c1cd817d19f201520bec00b1872331402e8cc1081603ea0a4c035084a) (ReplayFast.packedGroup 6 0x3ebc16387412186156491c86ab0d5e18f437b864b0e320764015818f25ae346c1184741833a1c5402c80e90e5a1d0434f862f0e911d2e082806d00551d262b3929a81db00040408219037a03b40f48d7d1aee360c2428d8e8e8b06f40004741833a016407487150e5a159c390808d1f5e18f4322820b0e7f164c39ec6d322711cee76586791d011cde5de8bbf0c222eda399ce7d1a721ccc73947359436285c19789428e67035c1478f91103a1a0475447319d4234cc7378e551cf23a7c2f5872f851e2082396c5670e42157435586431f5e082c1504721818e115c2ad855d1de61aac32147158ace03a402c808b03da115c2ad855d1de61aac35784bb0992131c0be863b0dee192c38c81d90056063c96b82211e211c462b085870ab50da61b482410605147627282ed163214744b7455385da2644586853316fd152e2a981370a96137a380c6a90d5a181a239c4790f6e11ca37ec11109660ecc70444358a263c743e2843485030a042e492368da312fc09640a1897e028234cd19d0d56428a349c519096e15dc3f7466189721982332c8391f45198626e93110cc2424a331c079257d00e601c8f830f7919861cd8aa48cbb12e4854931102420e6c26e4639802a4bf231ac49708b518ce48689b913da042453c462b803e04b2314c027003604d2306c1a106f34a0479283788bff19c483445f9834212d48e98fa28bef068425a85f19e664ba22d0c0c51e8a16822e1ca5f13ba044457045a39e3226522d0c6db1ee624ea2cfc4b9219916660e1874f0e9a1e2c798869905ed164630f8a0c8b0707d42d445559bde3cea2a8c551264e042c0848a768aa3260c49b8111129d14ee29d888281d703ac4d944d7974e14a45ba40a1814204b218ac4d7062a0c822a7c31505f114ee92a85852281146e0d7855c820304040da45038e1e2d12280d1ef0d9e2b5a245cb4b1735048608a812100550afe0f982be8573122c15c44fd81aa3c5227cc0db1f6513de108819a834b1a7c0d243eb8cae0faa0bdc56b02f507b602c81ec89d7062c78744cb805e37c2255c6d70b8512a63288f3883c307340f044958c8e40d2248c6452611122603f8cf4890f12e479544838ad2138a23fc2e9249911de3688606874b0e6c1d284e088df2c1458a857b162111b631d864109362342225c04b1e8110760968131009a431215fc2bf1f61103e353902280eb01d4633841d082a103c64e407580ea112c21484211949112e755842f193101d603a8eac834b1a9435681a48233049c08c90bc889315ac7c044478ca2411a201c367040e0e42200c4431ffe11021f9c2db11010e5e1cb90ec87db0edc26e43eb878644a21f4c26306490f9e291920287cb15a48b243b58d6e433a1d1c56b0b550e5e69587e2872b1b1c730437d876612cc08588a280eb01d475c437b8222135a1bcc11103850dde2e98d6106410db65cc81a1141d0d3e308861d131a3fd44c8434996aa14bc4c9433f8c8218ec1628672867725e48de8afb12f614845a643298ade137210cc219137a337a191c50b01e6485a190c2d905f10c76136831b858e09a218cc64919c90c361bf82e521410c2e32385e286130b6c41441ab8472201c3c481ab0ba50b0601686ab25890aee30f861d165d0ade8e88aff075e2cc2152c3b304cd0a7e36f913884ff430480e40d982ce036213dc5b30d961a6a133c2d91f3109661e1930c84ab184c44c42538d2622a40a890fa84531b2c3f488111da1089602f851a843b32742308c9a8437216c6e94219811e26f46d982931b79083e047828f1a3107fe49181ff021604444a541ff92fe042453940e781ce02a20fec1111fbd07b607490ea83d703e489941e7841a3d2a0f2c25f0706490a0a6c3f10db612e435b83c9086e3d140a691d9045200aa0f1c3650ca24c3a0f0c0e7008a02920efc109065e060c8e688c8834b0e9c20241a38e1a2cea0bacb4b175500260048f0d02ea188430d8bac82eb3c340ba8bb282fb192472c417b8d3a3a2a0bac5cb1e1a481a0b9c02905120b14821416b8c9e3b720b0c4b9097a49aa0afd283231a424445391b282b719a4812414986c60c0a0a3c66523e905161b192b100963d0a0a1c3f91b7d0506013801b0259040e081810b021a2732081c9e9021229d2067d001019e14bc29a8b4c81fb267c5af40fb811a125406640ed81da0a3c1488e3d08ca38fa076c0ed0526398c2328e6481db38bc2328e32801b00346948d15051a3482075ca0d02122a6a070c6f70711033e8008b7f200214a45a940bf817e354c6e4817318d102fe05f8c5502da364205fc16302c2324a05cc0b91346260c2888990817b3bd400780bd1a9e05d463040bd82de059462740b98172475c4bd40b98a4e38c205bcf050b2502ce35386af065102c635a8e1a815b0f7489c409b86ce426203acc67084a329a034c36706b606ba032c5c72381018e25c919c80bb04446f784d680b70f0468540558c960a0c320402d88a640da00ec6ad0d4a0c9a008c655048a3b12007c3b502e205fc626400d801a39ac1488e44801b0a4c1478e3880170d8c7a14009963a22b458f8b2a800b19cc24b86408003002c0028001198a0ac466482ad19860acc66c82af198202e405a800b18720024666800d0e3a358c0818cd2801b0154878800b187233140048ccd0832003465c80cf0c563eca004c0010562)) (q (ReplayFast.packedGroup 6 0x1f4e02c8f448f9b01648f047c580b243aa3e1c05920f1082602c82088f83016477940cd80b20332015c05900551efe02c8ed486c30d8486044cf89661b2c2d984ce8f7b1f941ac47bb9dee183a37ecaf5161a2c9c4f086cb0b661bf23dbc6b906d643022add04d0ab51ed685992048f631e4413d479d8472044479d87e30fce202c3c882f905f61a5c8b54781866a0cc44a94491888a12423b9c10d065e15523b6c1a1120e4274974476b9dfe0e421a1c36f06851da60d08091038d011e055889f008e0c2a3b3cb0123d22c823b2c0591fe11d8699b8b008def01648fe45538aca3fb228ec51d0aa5152637b85488ebb193c774432987760ca23adc1e1039a04b47e18130822f016409281168eb303cc0aa47559ada055210ec21d188105e663781791b610af60b681691901089e15e82268e970d8c108838a8e8b19242b590a68e7f193c0764397876216cc1cb405999561bb439f870500b2231239fc0591181017e2b190b080b3017c02c84408e670ec457c4731878e12522e8c5b30c221742396c4bb1dad1c8609187730d5e137c37a90d70d523cbc388c68d22711b9e31d8641058a08b226cc70515c9112e35b80f709b2112a057c365015d0d7e3829180837706ec1af41c18cee1a0474341bf95d6187c56c41bb837e07040dd8cf283b329ec0ec8a828d4b1bc42d340bb890a02ea318c6311a66038c691463181aa035c73c462f81220002146c28d1a1917863828b2a8b9302047c3454d8a9a1c1c2afc8d7123d153646b89288a8f1c345ce44e19daa1382067d1c124e102e606780b88a231c1c5d944c98e0a1c2c5a344c78d6212b626484c70055125e753867d1cf511de37a85aa8437216c10d8ce908ca377a22bc6571dd1103e242867d09590e062dd85ff067d0d3e87489950bc10d3602a8497210d0c1e5be8ba7170e14445ba40679da618f2018c067099600c400042ab8a2a4882082c4c902090a8604588e0844f034486941d9951615fc53e41bd8af215dc58740ed8d6e3fea037c6f50c7d00f60ce80e903b201bc2ba90c301da3bb410a803d05860b2c16382271e5e08bc0de829d898214220ded297257206f2117c6450d0d06f60ae80791ca600240de42278d4e1a942ac86f50c7903b603785750ac2169a062c2b7167901be076819d03b200f416182cb018a084403741ff965e144c5c540c58b8e1164321406f833a0764076803d05860b041659297058e032c14e90b9018a1bbc37a86450c5e1cfc03741bd9d4a379c73a8fbb1cb901be2ac90cb0d4e1abc7978607233206f40379200837b394c0de40c585860b2c062818d00b218c431e863f0a9a1ab42e4874a837b0024766403d831a0a74074805904220e1c0de803d03da033404682a1105a1bd444e863f0d1a407201ec457070a07fc2ae855f0dea127431f863b0d5a1a942e38105007a0caa0ffc45700b21aac26484c7081e00f439086f50c8100f611382231df2192c01e9126837b01648aa81bd045e1abc26484c720e20a1c0ff422f88ae15742af86f5093a18ec31f86ad045e171c08281ff80da3be20dec0cd037a43e4046882d15021bd42a386a90d5a0d32076c1d901d201640ce82150ac249541c38165037a03b41c188f5019a49dc3558859081d06f61c080cd21f21abc93b416588ae1c42076c19d01d2076410a925502b20e1c2b0829d070a032c15582c305960b1c1609297137e18c4377864b0c8a18bc321845901da1a9c35784bb060e0c040b28041049e085c3768607233206f40008d811fe636220dec8f90aa207fc3098e011cbd05960b2892b037a347c73482931c6d06f60de8d27051a344a0dec28f0522390a0b2c0011ae2360441f8d8881db26fc0ce92550ac203a40fa84df069e010c020830302ca03b4383890d08ee1d1451c89c5143a1fc44a240ed8dce08640298715037a03b238ac103126a04444a646e79282270450c87f1146911de6bb8d830cfa35f20b2c041008626fc89e847708121b9c20591bb0432344402980ed02ca48ba373c6e70e2a06f45198a2d144a28ac75e8a2e837b00046888c5b037a10846be471592560864688923102ca48b2373c967143e22d453089df021203b21a7c9bf00f61bb41ed826f08720f7c20487010c0e0c0435d824f042e44f43aa86e70e621ccc3ac852f0a2a262c1a7898e8dcf44f43aa86e70e0a2432317c6ab0c5e1572318c2cb058618c214ec0e900b2063c01f82150ac2495438a92770aba1564779845708b215d407d82c707060a740f68631a1124a6a14eceff01d2063c3768189042a07d4377864b0c8e1914324829d0c6218bc39690cd086e09bc3048f13247d1cb601f8107025e0f6c07b84390d760f7c3738731227a1d543ac893f0a5e1cb23accea71a4a3a943828677148d1b9e373913d0eaa1d64382875b12ee264c98f89ac8eb70ccc50e8abf15620df456747598e0a276419989388eab1d543abca110e0e28323aac7550e0e2b5c4db87f117151d5656989b30e831fc45c346e7927e1c643a086e7227a1cb428b8749970e1c1c5c547418e9224b4199817113d61d0459947498e5a0ccc28b817113e22cd43a0c09119e11cb682c8515096624dc4ba89ab0766228a38cc7190e5a257c28a89568e5b145c2978abc8e332554559852315711c5625d84c9025d07660748059033a159c38a82c10e421cb40468459019a) (ReplayFast.packedGroup 6 0x1e9208cc5710d56046426f44fb8c12181c24c928889572c2428a8afc892f3c6c26f42bb8db2040403e82630a4612ac15d8497032e09bc23580410fa6093c19585c509f6153c54a82f31ff10f5e24383d70b3d13ee35584fb232d148e2e6810086930d2428a85231309173613186d900fa065c6b3846b00821d2c15d85cd152a449412742bb88d6359c02082630db201f40a582bb00e620bc1c1866b01991d2e02082630db2477c03c84970b9a093a380c4bb0e9519b603682728b9b00941738ab48577098c36c807d064e2c94380849b0cda0334039846a82031d84309861d02021072138c25b04e9040636f81010ec2188413882ba82031d8430e8613020210763828bba86db20c406641018ec2188436f82bb00fa040413186d90dbe477c24b905482031d8430e81010e0a2e22080c7f50dfa0bbc3f681b90db21d8430e81010a460cd408485cd083a364c38281b515da0db470a41b581ea06d22e6c3350a460bbc0988d9282031b843fa87610c3a1bf43f682630dc6258c17781b90db248542e68981083a265c0d08e1525b2040419545cd85b212cc94085cd00b91fd63b086210dbe1d0c15d47ed8ec2187414f91ed1dcd1fae38689f8887f01e410892be84e30fe436d807d04c6477c2a791e51d8600ac038843f009e09c23efc07900fa052c139882900560e9c21f47a7909a3e8a3d2c11b00550fbe108909522fa16b481e83ef1ffd1e561c183108f170dfc6ff478987060e3a20ec6b7217210742e080f682970ba40a547618e163eb20d4c58710f504160d481048e971adc8c58ff88e8701e423546fd86fe44722f8c70b0a8d125e16e800b092e03cc195457d88fe2ad22a7c2632369152e25981110a9e1342261c7d3019d125e3e692b089231bd426e4379898620b21b8c21307210c3e07a812e84f7125c74e41f99116060c5978aa906e245fc4f08ad905b62cbc1ba86c9164209ec2b4830f162622740f1853b12de2884586813d03f2299c1978f03239507e656c827b0ad21adc0fc430f85b60dd40d08f9b0f561d441848b0d0afe12dc79a43099106041c3a5427b93c20b6c1ba8b0106122c4c1bc8a670ec209ec41a82f90f0e1e8c7cd900f033a09e492a82c11bda1bf213dc37914ce09ec1978e1d042225ba13dc309162615841b286510df61a7c34e86a106f2299c16d83750d924b043c3879110821e4c3d1830f1f3609440ce92550ab22c342ba84b304f61c0c59386590f750de61848b130ac20dce35c81f886130b6c36481a1096a3e6c3d387ab10321fe42d9830921010dc60c18b2f23da45fa184c491164d060e4518183110a0cc4199870514d2340c4b84299915644947a8821483071c140c141df84224a3a0c1c8851116229c56d82991f561adc56d89e30ad2060c0ef8b0f110622b4083874b0e9e1e2c8688a6903f30d8c86041df83be0dbc4f18b2315b6148c4b883e504221c8444e8575228e29a458a8a23034212dc8e991ca83bf278c56d81df0fbe2c3a0efc9e315b6148c2f889708307278c56d837906de060c44188ad020e1d2c3a7878b21a207e20c1c37906de2b6c1b9837113c62c3c0ef8b15113a42e44b88107061204f43a192db0305077e4f18adb0342077c4b883e50a963852184c78918ee07e64558a6883bf04f416d86c3034212dc3f6857d06121e543f58833062613d437485ed25a622ac0fc81df14d10c2616d87a50fea0c241a385450b6209e4222901286f3278c56d83790fbf220c456810725d21dce3d5876d8ea21d2e96d81c286f32b6c4f18b0f06f217c61f2889d0aea2c540d084b70be10de65878971027a05646e542999f562c0c4f18b23053214bc28a8971161e08449478af707660de41b7874b228e29a451181110dc23f3a1bcc8ad04224ba43d3878b25824494534429993c62c0c14c836f062225c408588ab14d24b043b9805d0f1e2c541d987e515ee0de44328b0e86f322b41bc81f50b0a0e8a188c211071d0a6658182db13c61b0c3ef879510660c4418786e9027209443098b29053225c41f9876d161e2c5436b858505390a6610888e303ce4a3c1c7836504de02a414c8d2514451f7e3c487a50fbe4b049748a69115a1ae41b18b0f229605ac57b48ad833a068492a8b14914f47b4451c7051f5515e623785790afe2c1a44ec5631f4922669648f38911b16148b242bb8e0a0aea445d10123ed22163828aaa85772c8c15d8b2c90e30f4c1d4485b8cde19c406647bb8f7641a242cc6b71e450d8635b857106c121360d091d290971efc26f4843a6161072231c16d02c6316210ec21b043a05b4230c4631086118422f8d2c90873a342328d30843b0874623845f08ca3112231cd331d32118c74741dd836e077241fccb702da379a41ec1b703b520ee53389470a46298a41ac83514cd20e60048ea482c31aac0b0483584722882418c2130b5d112e10980cc80b3016422544e180b21382150c0590541131e02c84c6895b016425640cf80b2033a32ec0590cb9048602c81208b4301642d0446d80b211b208cc0590231053602c814c81f7016407d41eb80b207aa417c059217920b602c91e684a70164129415b80b2056a414c0591951209e02c92a8904301647d7481f80b2469a40ec059249d202602c8aa6900f016495b411380b2044a0afc05902bd200602c8d1c8ffb016491a47ef80b22d5a3ebc0592389))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe743249043004e171c32082c50f3d20060518455048e090403a85ff9dee101488381a5004e18ec321812f12ce038222ac27701463fd41b1895d048e08f412085ff08aa222a2ffc5c107a60f641ce8649206e009c2ff879f851204bc7bc4455848208f412380a31fea2d641b1895d0b82255c35c80751dee115413a86030f3e177405e479f80ea180439181c112e511562e083630c9240dc23a85ff05123e747bc40a3814609da08fc3d3100240da051cfeb047a092408f836311c609d44d18e530146387c389820d0226009c43880e108aa149c76982c90f3d115642d826120d2115406648718b8e0b1c18d80cd10b60fec22a860520861a9c43840a386c608f44d1824908d6028a4d1c6d51fea263a051c00901450016002863c8fef0b14144479f8c7a18fc04687648e473adc7588431193d013602685dc88df180488343378e0a2bd218ec36310da0e247a18f790fed0af678882e1063905e615e817881473a94120811f02ba0bbc182800b066e1e7c391846f01463d4c0f392e304e920fe4ab883f1d4926861cd881a861f002c0a2830f22a90f9e385870515aa2e241f389b4933f1c2c3828a46933b030410a499780ea222a4c9ca950721255e1b1895705ba0bfa2bcc00b05ba1b640c5832a88df32dc8178d4c837b15e423781bd1635263e13a831b07112636658817118d1262e579870715ed0c7618e8388930b0134027830293031c1c5a4497f970e2e5c2bf8bbe8257440c03d812b060523d647a897e8a6726042998519132126064d1852116fd07060e08ecf1d0a19f4764497f992e3a7c20c8e9692fb148c180497b8e0e2b5a24fc49f16890bfe17f830100963baa4bcc3b1225e43b221ac61909420eb421a4491878e12424bbd0cd23363d3421c445f88be11946a4429584660a524b8cf530b5d25b634a84d48b0749f42c187a691df460c28348cf96da14545c1471596a2147c57f44ab919e12aa1f8c7250f060b52008c011048a195495582a282071c54081898086d71aa41b583f10fad1b0636b84b911dd060e36f8182881f038c20745018d82140229dc5610a752026205880892d30d7c8ab45bd865e31da1dec5bd0779259e110930092c70b7462f4861971a31b2404c43110c10d561aa880892bb16e412491c3215601348164957a586055c17190a492ab0ea4353860a92a71c2c155494d928a4332273c21501d2139c13a43498e0a0d224a5c94b161e1454581494b8a3e14ac5aa49478b5e02e2089c7d702251bde1b186af097e12f437b494587920edc29187bf21ad1cee12282768383070439d41db841615b483280f503b5044e08980250ded0f9e19983e68293055c96184bf21ad047e123811f029124e649c861713fd25060488d3485570aac5a8852f131d24f63828ad516ee2e2451489b4927701e427b4939940e184c50047eb8e161faa1acc11106b1107620e8613176924d61b288e29267066c0798198925b0f241f6c04b09c504863df8121025a00ac1db84e08243137c1f681208a4f310c13a40fd81fa184c293492396da14bc4d647f7a4221a2a3fad2d50fed149e5ae852687f301e4191c27704ea40a416482c70fe9049636b83f909720c8c8544117824a091c11e811686d71abc1719216824b0dac8228303024a1f5a08bc36b022e1f5c18047df8fbe0e2248dc6950ba9245e38689d2922b1c144ec41438dae050a486c239012234321bdc3b306f5241e2c2919a913b194c44e49058aba42e2480c65701d923fe2dc82e491f3295c19a895c91eb491c649841f1d2523ce25c856f065204848544115822a22e2477c88307ae0ff419148e9826200020fec3ad03f9238616c854a91af158428d48d18e0a1c3456447bda50204443de878e919f147c2958b4e91830d6c47148858182098490447dfa4de0e123cac5370a5625f22f1d145151d0ef61de8ac48bbb03dc097409f813e11e21e8c4c5114d0b961e68ac482031c2c4428101092a0b941e388c1110a040403e849505ca191c933918d07a210722e6d1ed227112468668491097a0e5625f88b885cb1b7c080888510521c2c44281010dbe444c24a823307560b9489e8335021a14bc7ef42e58b9a0b9408085bb0bba444c4428705136a191c2dd82110f2a1e2c88285e285cb040424a83ab2226092c323918d0b760b9444286b500fa1b641318dbf07be0e6c3e9926b098e1f7c4cb898f130226d42bf85150729231636f913c90534abc82a42e585ca0402413c9a116c214d44c042e58db61ad403e85bb0c8e444c24a88ad0bba463445c882710520e7c17286e69183186c87f48b9849608fc01548b78f7e22da2f1c005252d177e1c183248b9b221414f44918bbe178c355849089870ef426143d18b720f442e648b78242435a45ac49d0b4d22b635a85bb1a7d229e36d9274913b0f34864919c910b0f7408048658d16006c167484d913e49a42214685a2fa42547ff849909361a12293c99d0a4e25f23f7c3b70fdd1e962b086fa85770d6c8f1410182020aec42687a5258e4c8c346868b0dea09fc2d340a7802e029a3d2c7a50201213615d835f0c2620d638288318e1a2e92416c61b176120660c483248feb038434347eda53a18fa3d2d2c70711157625d85630a3603d42ae474b842649bc066466b8c8a37ca2e6c6b70f7e20722e2c3c9088600fc27144e78d164c8c27345238256) (ReplayFast.packedGroup 6 0x1c1c19b43798872102492a90f31dde15d41bc870717362b5c5bc8a110bee2bba1bccb7515a628345cb85f715d5046e4bf811a85c300f40268065047a1c4c10a836307123f1c01d8247025e009c170840908710d4e3828aed141e2e6479b8b7685c30134032823d0e2608541b1838906de09041b88fc710423c84123812f01ea009c17e82ff24aa43cc77785750e161c145768a0f17322ddc2fb8ad4807b0d8c032804d054e0e241c883710e263f1c4108241047a3c8410a824900761bb41358247025e3e7430491dd0079046e5ba8ad30e82283201ec03b0bca07d407a80270e8a046c01e82e1127e0d2497683370e0e489c89e433797162d245db8b7906fa2842170ce0b19fe381c3978dfc854f01341238065047a1c4c10a812f01ea0d8c17e824906e200ec15383530e8a1ff4450843d07ee263a08fc937023e218c4ba40f78dba03da153c04d048e019411e8713042a04bc07a836304820bf41c48f2120e20a661638274842b00ec2b489450dee1372026c03b0d723c4435680650d5e0b8477d8363207e217c4a686a923da1774038804d0885032649b811f1332257c4c185f712c901961b180c9048208540058f79054e01941c883890532081c1bc406586c608540328300842b3fac10a432b90320e3a10ac215063b1b5489c42dd88a240da10ac0c904820d8c153913b07220e2419b836322760e440648241054e0bf4123823d00761ae410a86a70d561efc2ee42bda2b21c140d14215842a267427380770a4d05e63848ba282eb44842ac416f89ae26ca0b3c3b316e905160bc8c971c52059c6e6411b87ee170487940c986c64ac477d8f1105c20324455826f0fbe0c6a08bcb4b02ea122c2bb8b8a81933c44032c6a91e5e44e201dc0c900760d8c1b888e3220601ec01f83028077046c15e800b00760cac892403b857a4abc15e803b023604a40a280650da60c740b74065857a0b7401d811b0d72019408b4337840e0cdc1bccfc710421a2a19bcf790657073c3db431d866e04aa08dc2bd256200ec36d82dd01920c74195821f06c6002c471814504c6046c4b1833b804e0f4208dc6b90b3e046c7098f5d1a010c761b183890722084c4718a64857b0af412082bd019200ec1b182a711c60e4419d831d06021abc35482e305c2142c01d83630f9a0ff44c7431d81920a9c15e804b06c6238c1c8833b007608f40f5898f0dae0c721b9c59f07360f5a15ec03b0e263c4435486af06c60c0c1c882bd1ed20c7628586b904ee012c17e823d063a17ec13a42bd86c60af2064c0c90da600ea064c0c922710cee7b4927f02a50cde4d083d884a3267c7a7412b84a204ac2198427085a3272062c0c518dd0c76720837900550bae675833e858b2ffc6158d9a84a304ac1288429084232ca128cca1085e3aca116c02707b100ee376803a844b37846eb8c6a807703242e6803a83f32b5c3848ac682571c8c0958423084a32da095ccb108563b22089cb2b15ea129458c40c98f5e0dca062cde3084a376201dc03b0e420d8c062812b01d20e42062cfeb06c61bb40fc8985018a4ac47888efb22261c4c1128112818b07e401d8249047a032438986390016192406240c986c600ec0fc823d130a1bb4064839b1036222a0fcc27700760d8c35c8233048e08f413a822d131e002c16e81f9023602343b286f70d620c7c1c441f984ea094424a82c50046101403a81f8858b002c08d82dd06c61ae437b80c90eca0ea4358846f063e038431d422d84ea08f412382c50dda00ec390836308d6221438986f7019208b477b8996845b170435c83a905d6180c23782df045a190a176d15506fe4b6419242c5848209da113cef7220e167210ec97b15a507e645d88bf118e1f5445e41c19366187c4d5416f917e1c2c461411f932226642bf89b68227206c0fc40a381461472064c7d712f9031626d83bb1092148a051c2ed0a6501062b48f0680770d8c02083030ed600ea020c03b06c6264c01d82410ebe08f4124826b00820d8c37688e3063a394c05180c507a603240468ef702260e4c22c81bd0b1e3a0c7638eb51cb63b3475f86810bda120415b8c8281931bb406480091d923adc22f833715ed032603983630af21c4c0b78112818b0d8c0398241047a09240208649018a11d423c83d91fc6008c2e3886d0192002c7bc8fc6818b0234228811281470d8c47186ed1ca60c7412480a30012353408f83d31d923adc232840d1d82441c0e080c4823f0c7412486ed014600241b188e31ca6090411e80410c9208741ec839d004e171c23c811f1fc60b0c144886d1ef108767648eb708ea103477b8ec081470d8c0398241047a092413580410b8215e4389811301460f4c0b7885b244905be2e0895507f60324070846c81931ff479088210c85028e42d904280773fac13b84550146255c1b18249048e08f412085ff058a200411380ab24460cec36a83890636262c10e80c902de1e7c41f8c931922323c01d8c3e907f26340b88c6518c600ec61d479f993e31242328cb08677028c22a82490482091c11e82c51002488c5ac8009107d089e12482410146091c11e82c51002255c3a28f1f0676163c0de8ea3196a37940b6922282df1e7c438895d02de371467182271b9d257669a8e95044e3a9a438c17f02da376c6f4822719d91e7e3cf8e5702de36e23cfc17f02da36ea162c3d307b2)) (q (ReplayFast.packedGroup 6 0x1a2c8cd868d258e09fc070440da2ba0cd497d43b7824a0edc958911308da4374206446d824a3fac1db89352562437408086df0a4e41521dbc3b70b8510a61f4923b02a90ede05784291fd60494958852920b61c1438584c9133e243450741eb8ad21b6c2cf848721520edc0968025003e03cc0f585a10b120db2214cfeb024a4ac409887050c6610a46c940af84ee26fc057440d8e0a122a19dd2c711c506561088195257e0cec036813487cf35741b2837102b6461a092c00b07ce43747f59113081a0f9c2bc812500821884880884d029218743708705136a2d1c5c48a0f15aa291c09e809119d9049636f81250aed0f9e2068feb22261b7c2a485c904220f9c2ee910108da171a2eec6210c46178a2e4c4a70c3a25222e3c21100f2387a1f3c3e7001115262a485c39fd615e688987608aef1c140264549881a3fac310910107ce1522236c07923fe11b46fb45499fd6103430e813102061b846c9440d881a43742a441258ad204922a4cfeb081a1c2c28ec00b00824d14382851d136a2d1c5078a470f1e0424048875125b60722206c00b0a923fac88985770a9211541988feb081a24d43858ab7155a275450c83b3022208e48a88e208aef1c2c2f144559fd611522a4cfeb22261d847f5840d08aa24d4293c70b0e0a2ddc5a38a0f148e0ecc293440d80163fac237840c894f23e419984a68a3b26d454e8a0f23422b52237c46f0e16129e97388f888df0ccc253444b86660cd42978a4e87cf002c108807909ee24cc0cc899508de0f9c70f440d9fd6444c214800b081a14721c6cb6308960e32280c4df092e1374970812c83831b7c0e08621105901be25d806e8703191c1c044bd89ca140221fc6f90a910ca625e8328829b053498843ef887e0fba2b1c0450eb5156e0f485c88703032c1c0454d8ac6210c85c451d8e0a14745b6453f8e0a18ca299c0b91d49116e89e845185de0ecc2eb880f0f2245bc299845105f5015602a834d08b5103636f870b24261032020c6b70c960102299cf9f05f618cc2e182110f1514a607390da89172814549810116da1c342458ba11246233c295843f1645149e0888fce8a4743144bb451d940a122c54944c58db605442628eae8a3715a433083548a2b12cc9484505a3da0a7a281c3670711139e09a819a86a315a48aa872d21ae125c8a141dd8976158c1a841b791c608440d4c6f90b5d049e2b88017024e0772053c4e7019a06a40db80a703b5139e105856d06ce237a26dc7050dbe1c2c82a913d0916283a20cc4b90db6053c75743559106121c25c8141114e04b20edc20b0ada076c41e4191842209b49718190832b08440a7819486a321840ba41bd8b1e3a8c74a8e9d192a10640de420384064afa143c35b06fe0d44143835489af056c34444a78e1623e2252c6df0159122e088869122561ba223cc561111911be10885ac88db24cc4ca445f8222475496044598d1216bc109815a88ab002c82d445182222762221cad506622a72219ca8b06622b22217c6df234a296a216c45302fa159402a833f093a156a060c45302fa030423944298e0a4bdc297870b16ed10363858705227a103429789b4824b0494360441d96660244518440d8e162ddc3da84c888134a5c2ce8289019633aa1fecef10f864a3a1fdc0e70b5d0f9e27f843a87b723bc28243d98e162cda1e8c5c10f750eee2b286ea859f4b54167863e875302445a243a7888a40621becba30e1e2ee2187c30f23350de61bc8abd0d962b421bcc6cd0d9e2e121b5c5691ccd0da622988da86c7140c59c435d8d9608f21a9cebb165d0cde798853e861f48ac200423d87c608f2181cb5316e20f8c580416582ca1d9a175c03d01960baa180c25b04be00f20b3c16716890bfe30a8ba285fb28c4599809113d50b8e67d8d5f00010b865b58529173d07860f085ae83d700ac0f580f30a11048e25c812305c105ce3b2817300550b8695a8f4285bb252c38387150a2a14ac58542ab8b6617d2076c64901d90a9e8c7890484930aac91442479dfe16ba120c3a71df2466211ec5b30be643542e942158b8e05ce0b982dc81830304061867283832ca45978613164505960b281c116d503960728b7483830eb41d88b3e82cb0ebc1d88b328227129c089404d809a1cda097c6491dd1046e30889b2819307043118621135101be013856308b2146a032c6111485002e1b1800b11c63fac89d404d883a185c30e8bb0807b0a24002400b9fd600f41b4836300ca0c0c123800b1ef20c048f6803b0d523cbc855823d0e2608541b587d705c61abc3a2806f009a0e241b78f4f0192046c1c881f5066d01364a9804c80df116446b404d872207d4097403d80ca47b401e804d047a0194037835d042a0c3a037c0650e8a00f40268249048208f41b18371007605944b1801f11420e241c18f21019a10e424c849b092601bc2d3416580ca013401e86d5047a153410a412f8e160d4c99a411f8926190a01ec06523da0194026823d0e26085417e8247049209041b18371007604bc17f8f9d01ea0a9c135838907221bb40fa803d0ffa1d140b288a108720fd424c83e71e9e0df408f895e807b0194026823d0e2608541248247025e009c01e874507b500f601e836300ca01341c483710e263f1c4108241047a3c8410a803b0dda0dbc123812f01ea009c17e82ff05c20de21bec11b066f) (ReplayFast.packedGroup 6 0x21d40cb82711fba21948c941dd80f2002c0f2820324f2198c10681dd098a03344ca83f50875048e02d83530016172c18e86d5257a0aec234814d0916127c0cb914d229e28f4088823902461c2459783b10945048e5d18ae3024613262d9837689471c24292831515dd127e36a8df48917002c0cb8d6708d601b41274469863a1b541a9805b0016172c17f8df5229a11a411c8197147911a620c870916322dfc091897888332cbc5c58bbd0c2a25e217fc00b0db2065c1318d6708d6052c03682fe86bb08e41ae43c18fca134a1a9d0dd054109c60058079110e09c412742ff849e20bc014926a85433fac18e411382262e9c24f8b2a850305e45de423b84760a020bed09702fa00b48e382a085570d4c5de412f966a0f8c5a1412385fe2c6202dc1230556016c2e580150042002c127884710de0492091c80300b7002c0914045878210bc02d8045025d048e091848a861b098c8b64123801606dc09142b99db611a214ec5611f49099609283b709ed079e89e8a0f17122384576404b8096093a091c6e50245077636d814f03ca0a740f3858b0199048e3828123257a0aac0ee86df0e1a2e3c8a68df513fa1e7451f41dd82464af415581010dbe0774186814d03ca0a24386914d1bea27f451f8ae5022208e418a8377076616c40168b3a83bb048c95e82ab05761c3436f914d1bea27f451f8b8115ca08e447041238dca1c1415d82ab02464af408086df0e1a2e3c4fe8ae5034206cc71141238b96048c15d81dc829b0b9c15c41238246128c47982e704ca4762091cf3f02461b6c0a681250e021062155c00b0555040e319870702050aae155819708d912be78983a4855724d415544a3a04e15bc33043c5878a10ea234c1e70a160ffc066442984c61b6421444578f7e1402228c7b30599080e03c820284a70d9432b83710ad64b2c1c885a70706162407d87c31de1033e066881f0b120fd4129912d0d5e033a221c02505ce096c55a44338fde201a217cf3d0da2016a050c00b07823cf402d8457212a02821fec25d10cd0f667f5829e869b082c94741b19fd61b7c89c91ed0307002c0c1870503621c3421941b18362060c38281df085d06ae3858442813f0d9404f418380161b7c0d881ab0c3a18840c1819722720d94145864908ba165c2b5804103be1bec098810317d62f8c07182d5254e12ba0c1c183035618740d8870510ea1c345d44183836206ac32486210b9615ac1a686b711e2060c1e08450869b06ac309861d0362077c38284a3069a1b8443a8a9d148e2e643ce8b76869b18740d882df216e24f454e41ab801606aa133c87520a906ae13381ab03620d9407642b78cae15ac4378f070d461a7c15b426787b21b7c89c83d903621b7c385913d09b614bc0ef9334813f195c2b284530aa61a7c0be809f02b506ae1a6829f069a06ac1fe81b10ade1adc382864911e206c44cf86490ade08e43858aed04ce0eac228cd0b12e23ba21fed05b069b11441a683fd035511460d58bf707fb06c42b791950ae6193c22c41ab87b20a7c1ec83fd133e06ac385883324261ba438587050362231429781df13690ff682d83d990ea06c21a6c705142a08e428e42dfa3ea193c22986670cd20ff215bc283210a0d3487287fc8363002c15b405585be427c02a802703610dee38683d8856f0adc7f584c8856f114437184510c261b7c15b91390cd620d215bc469056e114430e812504661b7c7f5870515aa45bc3c787e50dc20dec89e804122ce25044cf42b788a2184c30e8705056d114638284510a4e0cc421788d106620cec90c452797ee149c82d4531a01604b2293c33b085d1146382812508aa114436f91390466147638688d105ae116e12a866b174911462288feb0e16437428e4451824a08cc36f845b08a22aec16b82550cd62dca271c497049d11a638284690c3a184c251ca0b0cd6283a234d1910e0a128c092823323221c1423484e3122e0b5c12a870d0fd619ac4fb44e3824a08cc4ec82d705ea04942b482330f1a202c2eb83ab075e167c86684e3097e012c09685c713c511a623484a386622762234c1250466276416b825522de1c2c3c6880b0bae0ecc4f3866b13d10ede49990e88573096c8ec414d8b3e053415c43738766135215cc3732621068e03980cc832317042a74125824a444c1af81910dc2049436f9139032e049438281a3024a064438282b90dbe1c34372914f147e024411c83b711460ebc723889f1a190ede4268d148573002c54585350a6225444438a688323049436f81910c261c1489c81250c8a37cc41842b780162a743358a988323064409282ab8dbe0a5e0cb91388323049438281a30e0a04940c886df22721b7c33a870d229e28fc11c8091056e26944438b1b075e38848e788cb100a203440784a310221f443bc879108d20a5c8b192dd11a21dfc3bd8d670ec61f1c5d28f5b05721afc15542b784720cd408481ab05f620cc3c686e910161a3a0c8c6df00164534092c3b722263fac092819903221d820ccc2110f1601e40cc831119de16820c8c125076e3fac86e8527032224d488983d30e0a1c2c264899f141e0adc2bc45279fd6149a2d0c07904e50e2e0d4838a8af308e40488d0e832324d499089bf032115de4df907508751526109838e8a4f0494958905a876f049495883b709173fac236d05b066a4be213fc5690d6e))) (q (q (ReplayFast.packedGroup 6 0x22b40dd8301042a0a8c45c82e7046209b419681ed0b5d083609786d3001a06fe5db8feb0a2104be7f5812e8333234c0df412f85d204bc0cc849103aa084410641d5892207548f6828683ab1ad40ea42878daa154409881bf050e29245088b4905d7024400082ab8ebe459c13b4287837e1b542a88131008e00047a7870707521d5a0dfc4490ca60f0c3fa8ee8833304bc36a82e9001a2ecc0df821123da01e486e8198837f1b5400681a78e0e0c52097c2e9060a04bc0ae83390f361f240d386b5037e089e323921e837f1b5486e82a104221e2c0df8227165629145c38a9b141a2efc5dc8b4516ea2bac36383e3075a144c8dc82d91cc247243f1857f0b0216d43e7844d22bd089e3838b2f17162ef45bc8b49055610d20dfc6530ad616ec0dd80c10781069e36a800d241904be17481bf0daa0a840d391ed02622d642a882271b420aac1818287008e00047a7888b0eae024409742878ca615ac2dd81bb01820cfc4ad844509a21c1c3ee8b87172e25fc19b41a785d247b436a905505d206fc0d3852905421b541758b2f14922e2c4db8bbd14222d241f1852102120a1a1a9c6b50c8e23c2175c1a70a521b541508707165629145c389b3141a03ac5dc8b4507c61484143c091000205042028d46834f0a8432983cd0b7e0a1c2dd81a70eb2120a0dfc00d0daa2a445d98707037d0a1e2b486b70c9223c20cdc75f01ce066a0afc495078e057a138c495222622b41dc88b883ab1b646e882630b7215f20d3c3010bbe00f20afc6b5092a444c2dd864707960ee41e1823f02be069c0ea86d904c611fa0d3c0b922aa0a1c0d3827083ab0c04175803d095a0e0c7f181d506490cee1de802a865316ec0024315837e2a4a186c3dd06390ba636a80ad0daa00344b442a98cea44e2151c215005622e41e7830a8543098c2dc86d90d6a11fc8cb8d6711720e6c24a423b86521a641ca919c837f26b419a8bb6834b069490585da824f093c43381268033006401e419ba642066a0c8cb710222282208fca310222270a064c36707220e24103838302b5016e2e0885b019a047c307402382820e92006c05b00461b54006808786ca213a006c00b00fa021c00a808b0042172c43c824f0019008e7f5802280631914018838302b60dc437c8458806319142a484d680470a848f686d50046016c064803081a306847d040c9801641543ab80c901d6042498240c98eae4b2c1bf80890016415470e81f506de0d9432580c9064208cc15482a3011e09e40e4908b201d03263c3878f0f461d4480781c904f2023c7bd408995de1c1c575406580ca2912018c6d50046002c02d9055006203ac38389b702122842018c00b00460a8436a905500b63d3c11c85cb060a0224098913d04761b6413186fd0b8203240c884430c0e19c4144803104921c1c4db8517171500c6205800b1ade35fc6ba824f10ce3d6c03880011ede315c38e80d10061032611c85cb11160ec48a88e21037e032429683148477002c02d82bb227a41547a782390b9608ec026870715d62ee419082d90b661b143c687910d36202c25984b50baa2e1c5cb90b702cd02262b4814f056a1b6413185c1011223ac137860b095e468a15ac14f00160d4482a8f4f0472172c11d804d0d7a1c1c5758bb906420b642d9878d0f0e1c5c40584b11126175211dd0551e9e08e415a870715d62ee42d9823a856b2bbc2648bbc84e70ba49394271826215442c781171b4d043e8a987708113477c36c8443021e1efc015808909bd08f643a913882b71914066815b21de1fb211dca9b23f20dda10cc2e7047507ae42d91da83cb093c13741dd8d564a4c0ead2d902e9053e005814f1106121c044812c83771924061844f08e5053e8f681eb06a9052e35586af0af904d60ee85d08247185411e410f84c61b6400b807107922ad413986af2311022617480f30619008e091807d011a021c00f801500420224005805b0b96455401186d5108e24d41088891116221ac97f824f03760b6408381350aba0ddc17c83e511fa1a543c38575034246fa011c6d50296016c0ae830506721e6439c8123010e008c00f80150116008400585cb1232079448f8d5d25fe093c43c827103aa230c6808f75021e053c10c41e58246016c44d414b8246008402d85cb1fea122c6ad410f91da242c44880c7002a00842e583e3021e0ad497f824f0b2624a42bd8e50821f146436585b311620b6434988fd021e1ccc473412382460d4c02d814b05720cec0f242b98422002c33191ed0329079602d83530246052c10889350daa002c0f2820da3da01e40ccc199076e066a0f2c05b001607942e5800920aa222c1cb8239083225e48f941e58b9600245bc8b7116ea2c0432d835c8297172c3a181a305fe052a0d1c6d9029e079415c414b8db2098c0a5874304221e2c36a913d03461e241e880c3041a15ac2d5849d09f5083610889350016172c1e9816523da06bc10680a905c643a4336813487a32a8c06641a383be068a1e0c56b042216542d541a38db2098c0a587430daa08443c58935001647b40d783c103461704337860f07a2126423b41a3862209b41c181a28783172c0b283d3046643a48b382e3111625e44f8435d96e229dc518835d16a50e5e5108a37072e290a106c59113c1080e54d8611152d07761e0880c8247172c091874306a6002c0ee831d110e) (ReplayFast.packedGroup 6 0x12cc16c87b11f4500ae02680e100561a344a9404d8136097c36a8551001a364c36a8fe301c236141b6868d1b2222d4914867d1b2d00ae070868d0202026c00684da803b000c02986b70ad247b400e802b016a125c096802504de0104025402b80a6000c8f6801d020e15a436a800d04c609fc015807104d610bc1a881e1015e04941118631016e013438382b5176502de73e8e4b03a639ca015c00300a6098c187401d8ad2435c24186a7097e0f24221812080071b540068003016e02e400e92d7026203e407a802a824f032408bc1011d4900ae75281010192159c0ba401d80a61b5405b80b9001a364c0018071003a003436a80b9020a305436c91df04c6110c3e98ea5098e04040ee85670aa1007602986d5016e02e4001807700c200ac00e8383019a0c7443a81970d1609bc7ee849b087104162c78ea3130e0764086898916b646bc5b2401d801a305405a8fe3071e0c9400e81f502724b640ba87550b1e032435d8ea302021ba44c388370e36061a015c0530daa02dc05c800d1b263054001807104b63a9408085510a060dfc18b831f19de032408284c7048200ac1d084388193163c08b8ea2816f014c0018077016e1adc064836721820c72077ce7d091221cc7ec8d388193049c02980030daa01dc05b80c906560e0c07780cc824f014c001807104b6097c2198077019a1b54077cf0522e61c42064c6b700e2212c12d80b509bd02de4158896800711ac0018274816b1a9c0a54003816e0dfc1c180530daa102c006830519de032405c8e7b192a372c05a8131037203bc0018e2681df036c60a840b20a2158c10381cf1c2a34d4066929b010207a4017847d1f7a0acc1568ea70c5a39c205ac00d192a39ec06d8dcb01de02f405a81f11f663a8c3928593093a1e0c13d82d2819303248b9868d0639032605b8387063e0dfc02980c910b2192c12d82770e02049a064cf05080102de13a838f00a61b54205800d04be02dc06480b91d1239ec64a8dcb01b60ac40f780ef0262081c0e58e15019a158c040847d262e34d2077c00d1b96325418280bd1b2640ec077911481934b2c7f180b70166096c2718276816f3f8c1c786d5001a4b640c4815501fe05d42c780b701723a8c6c9898703b204346fa40b79fc60e3c0aa80ff0312137a029c053016e0322097c49d1fb5035697a8756816f02dc13180530426482205bc053016e03260d48390816f014c10992090192014c109820b06fe1b5400680b71a122a5477f807b0086005c0d7848316b220e492b8e91222e1d7425489ba816f096c0648053070e082c36a800d016e065c02980c90706084c00686d504160e1c12d80b706fe056a05bc83916b209dc2b480b70486240422b40c980a60e2c21480530a921b5400680c91dfe01ec00b8155064a02cc12f90d7019a03847f18b59116a1a1c41c40c980a61b54965854901c23f8c064832504da0554069c025002e093a064c00d04b6097c06688b50d0e02de41c8b5904ee093c87083ec80d711f420386731d2e123c75440538daa0034051805303720d9c1c4806b1072179436c826308864aec0068e5706fe0e0c1828e7b055e095c3b1877f016e342454a8e48816f395c73d82af192a09b406d82cd051644144338d2480d70e0c1b3800d0722100c06680b7192a342454a84a900d502de0068e7b0cea305406d806b0516111c3288ee305aa0f4c0e890ef0efa3a4469a8e9b0e52419a035c37f0191014e36a80a3001a0c1405b8d091a6a014c1c1837f2636389c069806b0bca1b6413184431cae03541458e7b055e114206ac00d060a0a2473889310ec61dfc27e8e7a80d7028c98d806b1071014e051800d1a1234d421488390cea39ec1c780d51dda04bc0298dca816f1b54051800d08d620e403580a3001a3c1405b8407037a1534098814d1b2504be0068e7b060a3a241c782b11e0a02dc16984071d461dec3c18e9503e61eb4885848d057e3a6c8888ea70c6e39c2006c00b034604bc53782e9126a04bc42386d5002a00840068913049e077c09241a3825e29bc005800d025e2224097800d10a20cd4287412f801604ba06cd1ed0171000e7d3800301b1053629f855080db083412282590caa08a444c81a304da0534036422984b61ad42dd925d049a130a0d1c6db04e504be0d18197025d079e593851316e1068e0d1812f126a0c720d1c31d025e068c0f3856d034d079e09781a303ce0c74106c365263a0dc483a925c83cf0c740d1812f0ad6069e32a86b51e0d068e00686d5034e0a8c5d941958ad222dc3df83bf09b904be18a82e9042204bc8f68663029a068c1068194825f0ba418a812f045209941ee81e684cb124413241e785d247b41748315025e08a486e82dd222608cc108878b21ba1b7c41487050e16079a114c2e9062a08440978101001a437413284ab066e0bfc8f6839122e61be434485ab0cb215d43828b6d140a2c8c5c18a9317620d641f182290fb9099610891ed03be01e41324337801a1d840974315866e04bc36f800d07ba1c1418a433788da04ba15cc56b233606ec2ca42a3951e0cd44d4423196d2033200cc5bb00320c2a036c06d067508362b4865c825f0ba4097820d04e20f748f686d30542146c15c8551026208c43ab82a30607011c00042a39e9e0244143c981168908c68f682a10a360ae40f6c56b0d6a194c47891ed0b76)) (q (ReplayFast.packedGroup 6 0x7c5a18a09001a26c40848fa30f0e1e3c3d18751013e06740d08b9303c62dc46fc8b8524aa0a0204fc3430191007e0058a0905762ba40068a97003e0d9404f8b93016a1cfc5b88191096a18342aa87a70b3615d489b8ba2816b00641be409f803e0d9448c809f016a1a7c2a9401f85762ba454b82d9003e2ebc504800d042a483c7cf87870f4603ec13c822304560d040ce81a106de2e4c72692c481f70aec574800d01f62e4c160802d033a417c7c9836f24c103ee15d8ae9001a3e7c3c38f310c9228240d08f9301f6190422285430dfe2ef207dc00d05762ba450481a11f260dbc7cf878f0ea21e1c798879105b219242d886ad01f626c48509261170a0b3c82f84b71c1e1504276869a81f70aec57481a1021207ec00c8ba280bb282407d83ab07860f345b881e700b903ee504830b1e3e08cc5c98f9f034212dc3c3822b1e62033e13c83a70a8903260e181c703ea02448a38a42818b2ee43838bbc816f00341978ab881670b247698004815b1b343628ad68137275c0888ab8811b08cc0fa87530f220bec17c800d05ae0914064408b818a022c62e85eb18e1022e218842b1ba9009e2058025241610140138157044901b61018a9080b700342f18bb28063205c313402195a606c4565401f8daa02b400cc00b036e008400e801f07060aec8f6814f0062016c2dd864704e20a84036800503da441400c405b8062002c0db91ed004200740a781310da6007c1c1800d00b608641b2864b06e20334045814d022e0fd412980cf0aee37ea045c6db0115016e00581b70042007436d801f0706021c066805b0117170413181ea80b70aec00f8383036e0084005801d23da053c018808700b6033423e86d3026200342cb814d022e102c0458223016e09b2045c5890b4e0fd437a912d0009016e0668589001604c436d86d3001a441402d8103022e169c1fa84390ad622a41cf89ca80b7098c02d403187ce008415d8030810f0dc410981a88043021c7f582bb003e211c5378015001600841c1824f01161924092813a8117031c046808b20561fb200fc09b0622002c00e801f02aa49841f484108137152436d83110226041404d83250166142c12f84930199026e1c4815106220aec04d85492596044c08286f901f6097c19682e720be49542d384ff023204749788438823b05cc03883c48233097c1888549241103ee07d85a6822f00246ca4113801600849658a6f002a093c00f86d3013600340a78845025a21bc6b5812525fd041636d92cb0576041435786a30d5a038437341058db61524193825f1fc608c207cc11f142d03be0068781001a2aa4197896e81c72cb437685e0817b02f488940d992c21c244ac40c993ae286c8bd8aae8187118416281630435000e2b880c30192137400581b10b9612e40b08523023a000a064c0c30362098c064919701b2058421b827481b31adc0d880c904c6465c06c8571092d03661cd881c818706c400585cb0185032600581b10b960464061c8951acd030608081b0817b08849368288816b1594324842d018102be80c83812209029e08881a10642447c84040a38e0e2b4a026c2390099014e11c903080a31ad4015404d8016296201ec94b24c9005e00b822c8057194c76e4025880e101406187a08047008c202401d801a0074012830d092200f4015804c807b47b41f5820c804b00340128051007a00ae8f6802a807b014400e802502020034889803d152a4b6c7144051801a1b54012810100a500ae09880ae804b007435a8025016a00ac00686d500a200f4137806b952a436a028cb5923da04c42a88d9280571b5405183dd0daa003401580c90b7605f201ec275004b0074012826b2225009600e86d5001a009401e873b00d604c4028810123da14ca028c6d501b20f74028406b89220c3201ec025003a1b54006803d16b204c48f683dd25320144080853280a347b413186d5001a03240bb85bb0c8e0c0201ec6d5001a00f4080805323da003400e86d504c600f408080530ad2069c1a98223004a097c02880a700d501460068c9700a239cc1828e7d0eb204dc06d82ad1b9a38640f4855b01de3d4c0a2405381463a9201ec01d007a014c053c64d258e0ed2029c03d0ad2069c1a9822304c6097c3238328807b1b5400680a304760f74015c1131d39009612f801d0daa0034012873b005600f40808d950a66014c1058ee508061e2c0534053801a1b54080853304be24ac0cc9113057644148b38872807b00f4026c3dd03a900f636a83dd02bd00ae00e8731004b007436a800d004a2d646c981170daa2d64131825f04b600342a891ed07ba04140bb85bb0c8e4a6401e4025803a00942b4825b04ee092c42540258daa003405190b9024d0076001801d009a00940298003003a00ac05e838300ee033423e82ed0b2e1b54205800d23da02bc00685511ae636146c882af01c602dc14582cd0f0a1f6c6438d94816f00346c28d9101c60e0c3af800104de02dc88282171f6e35e2012c0bd0056014c03892cb064a055401281e4817b09d4015c01d0006014c015804da3da04c2015c25f04b6165c36a840b001a013403b91ed019a11f4015837f029a02de6c28d911b2a038c3408c870fb21e0c16a92dd05163c846bc404d84c61b54006802b06fe33bc8f680bd009a02be29f83491b2501362a889b1130625944d5894f1322) (ReplayFast.packedGroup 6 0xae2007c0210dda009c197800f142e01160cb9054801f009c01086ed065e29fc09e91ed001a003c53b85510262145c0ac8d54801f0a2c01380210dda0cbc53f813d001e47b42b4808b11fe2a4402288751536023c03080bf14ce171421740bf85160034205861f110a05646e180d7051e3704882835b01d9023e3af827507fa09da022c521008a20ea030c02700421bb41978a7f027a0182045c6ed004e0cbc01091ed0052003c53f813d0cd62a6c535809105160034155814919e219fc6704061801a052467640278042003c376800d004a19ac5694025801a25ea011ca13149a459c317402180160cd4006921a801f002c013800d001e0cd48f6818314a61c2c1ee84a6801f1bb400e800d06f2002c0138a5923da00a408480210e3204c455e8ab9096616343ee87e90fce1d4c011800f001a36a42f385ed0bd21c5c6ba8dab05e20b248148d6e801f002c0068a5902122af41bc84f5027205a40e4808f1b424b540078437018611d45574023801a1c6455e801d15520f8c0128da0804347b43768029001600340138a5902122af400e856900422aa401183e300c2368c30c861515a60f7456640618dda0074013800d157a008455483e30a4247b42b4800b00464b0c6ed816d02d2329c77f8e2a80431bb40068027114a124413f897b0041009e376800d06660de419791ed0052002c53f813d004e299c0458a770aa204c4259858d0a2e1fc43ee87e70aea1fa43a3875309ea0f7c0308323001600748f6800d153603ec39a80bf01b629ac37c809106e202a400040fb8016003439d815900da355a06dd1ed001a1cd405f8a6b012242ec0e440bf94fe12cc0cc843d15220eac09a406180160ccc1978029001a01840c081f51c3a1cd43af800101220e8c535408b80160cbc376827f20a9009e19783330dda002c53f813d003a47b4014800d081614841f180270ad2008c05f808b01b603ac8d581591bb9036e005800d032e0c8c39a88751a120564535809119cd02fe8f6840b001a002c00e8a7f07c6009c2b480232586376a045c01d001629fc1f1840b001a036c6d1832323562a6a013c5510262009c6d0402980520cbc199800b139d00a600689d7066a002c4e34025801a482c0128407080a441c065802902b209a405f808b02da118c2118c5081ef042c0848a4e81b700940ac8d5081af36dc1498dc28193091447b40c5801a06c200dc0290036093a036ca8d00d902f606d827d00661dba05ac18d03ae056407f9130815b15ac2b6812480bb1afc056403f81e600fc0c5805c813f027c99789aa813f184c08d4095904e05ba037c0d70e56025202ec00b026501665f786fa808f426c54d401d818a065c140800b008e2ebc907801d15a22a5c16b809f00ba2ba40378b4300b202d45c98907170a03ec4d885c7054d02d604f8a431412002c54b801d15a20b5c0238baf241e01bc5a180590ad2024402e8ae903423c9c4d8810307ca2e142ba84b71e6a0dbc188406f80ba2ba40058047175e483c00e8ad1152e0b5c04f8a0900de02f45c981a1016a282408490dd136102f6037805d15d2002c54b809f003a2b4485b90dd170a03ec4d840b585f21db43c7406f818a002c54b8047175e483c04f8a09003a2b4416b819105f21e1c3d1805d15d20b7c5de8b9303423e6a02ec05d16862ef43838875177101761ad800b008e2ebc907801d15a22a5c16b809f00b21adc2b480b480b311745b8819120c60be48a8878f0baa1f944b6404780162a5c04f8a091486007435a80bd01ee16ec02c835b11e201442b48b43008e0644048806e80b316ec07b8059172602f45c284b7013e282400e8ad100162a5c16b8a4315d2068402e8b43008e024479389b1020a0f942ba80c91e6904165c98a0915d2068425b8a9716e2064484680010e9e1d340da834f0fc23cc40798f3b0a8213a466d405d80b22e4c04f8a09034202f45c2801d15a2002c54b82d71486246402e832f1362171c11d81e716e206442a58f3b0fba1f9c3d18753068e0a4484640f78c9a031205ec059172602f407b8b43020a230457441059486027c504809100162a5c00e8ad10342040c2b48b71211a1d343d18f9b1779040e04f8a09034200745689165177a15d41ba8f9b0bee1eac5b88751061103de0ef80bd80b22e4c35a800b152e027c504801d15a226c4084832f017a15ac329806311e22dc457484b50b0502f604f8a09003a2b440058a971362042402c8b9314862d0c0488f2703422ba41ad8bbd0e0e2ee432683b502620c0a02cc00b152e027c5048a43003a2b442b0805924aa161485b819d22ca2d0c8cf89b080b31ad42b0864711e216ec04f80590376114c01680bd067d016600e8a43013e002c54b86b50c8e16ec5048b43008e024402c819100df000407b834e80b3027c00e86b50ac2191c47885bb123201bc85c90c50dba016488940fb94120cbc2de87870f260fcc064c375177902d686080c4813f47b4140401f8d6a089a00ecbbd02f247b406282bb15d2282400f8b4300162a5c16c80b501921e1c3d1878f0ea2027c0d08b93033a24645de87091746495414e801c816b0aec504800b152e007c05a800d020e04240c889b1177a1c245d185290422435c5c68d06819302d452182bb15d2002c54b82d9001a0bd411c83dd175d02d61b280b511c60a0205ac0c505762ba40058a9705b2)))) (q (q (q (ReplayFast.packedGroup 6 0x14e2040c0810dda2e6a040c08100162a1a040c085011a28ec04189f501022e440c18003047204043858b9901360bec3c6880b21b219ac5ca409b821204444cd90dd16b5020e041808d147647b4001408d8e16065c5cc4085801a0cc45614083972202061ee8fd680ff346410782911c7501ee04c8be480eb027c04a80fd00ea026a026c04d1cfe1a04750404d8cee19e473c40118022018c198800b0099018e4db8feb25d5015653589cf0122285a011cfeb00461c14385892080471bb404680a310d2008c43b808100fe020c17781c500aa0d6c45789030f521eac3ba87cf0ea22334846891111ca018c14a830a80ab008c43b8055014621a403d8081010a01fc37d87a50ad223ec3f988e480ab01fc04186b90dde1adc37986b5111e239448880c70eee2332011c0a310d201ec03f808306ca010432588e5018e1eac06588af056e0a0c02a87a50d72008c5eb888f035a11c40888be080ab23544348081010a01fc47d90810ff61d4c846888f00aa23dc2d885bb046624441d9916881970d940408083068a0dbc1c440c7814621a403d8081010a01fc3a887f9211a420444788fb0d721e92051d1ed00f50236005888e80f71bb449387091211018e1d5808500fe020c466891122be0f3446a4003811a1b7c8a780c500c61c1406386df0e1a44e40018ba480c7031c0318bf70dbe08e412a870d05ae0b6405182bb00f5031e00581b10202003436f82bb018e1c145fb82390e1a37d426c82a51675031e38281b10576003436f8bf704721c3489c84d905b209540a38ba4811b1c3438281b90306003436f800b011a08e489c82bb00f60b6422d40c397d62f8c33e8bf0818306c41af4015802a18aa05fc63d0c6a190205bd1ef097a2e2a050c6110c2a038a010c0a1004100d601a809f001601b408485cd016d00d604f800b00da042449c80350e1603041058546806b027c005806d021a00d406090db0be102de9948a02806b00d40728bf50362185c5b3409f813e26bc4d380b58c3a0072052c0c7105e04ba051c1b1158d02761bd8362801f0574008832f0dda003a04dcb5d05c1023e38380e2811b2fdc3768a8881171c145674021a04e008203dc4d90dda2b8a03ac611003900d60808bf4805f00bc01a8d44804f009c50d407186ca48f2031c129036101863fb8408809b352c376894e80571074048933a8053026c52c4027809a2b32011c6f30d460d5a007c15d001e005e005914c8023004400680170046009c3768ac6804f003419a800b14a1009600681b11291008e00586ed001a008c3868a588047005c00683350999005e00680d90023004400791ed002e1bb449b40178dda003c008801712ea0044007887525d9005e00786ed0022005c0cb89b3001a002c01140178022003c00b86ed1285005e22e8011001e47b4048800b05561bb442980510ad2005c4d9827f21b61a2c45a874a802f1bb400b40238e0e41ca00bc011001e4c12008c00b001e003436f89f2801f47b4006800f0da600a4005801106ca005c19a8333004a04c407b802700460492013c00d002e002c43a846e804b005c005800f00220d6c00691ed030610348cd89070b3e018c88992f111b5005e00786d300220d6c00591ed0052003400b8a5914ba00944418907020e2a1454f81a10ee63e6a012c00b001e1b4c0088017001a0d9439a91ed00521544098802505d6022a012c6d304cd005e006800f0da600441b2800b0e6a0d6c8f6802902120cbc00b875f004e02445578875004a2b4a013c00d154200a4000805109d6241c0d98ac1034233fc0b88cda802f003400786d300220d94005835b23da005c03882131ea20e3a00bc00f0da60cbc006887504390046005800f0da60034013801111220cbc452401180220dc400b8d0900f6010c0158ee90dde0182015c00f0da6002c0088027011e0dc49438883011a14b48f6855100f6010c43e808a802f003c369800b004e0dc48f6800d002e01c4965827504ee087c18d826104861b5c066858907fe0f6a00bc02b001e1b4c0058011004e023c1b8800d013a4b2c0bd8edf04ea09dc10f831b04c203342c483ff2336142c03a801702a502761b8800d071209d413b82c72052087c06690e107fe01d2047c0ef14cd023605b8a768057009c00786d300160dc48f686b50e7600ac038c00d0e6a00a4054808b01220144038888302e205fc7f78c3a81170034535832f155d01c6006805111063fbc624816d19d901462a888e8804f004400786d300160dc48f68029001a060c19a8333081a292c29b80270e76284c02880a9149a02446a6861b0c46295433584a680c315ac7f64027a206444a008c00f0da6002c8f68029001a00440c183350666103443f849107ba009c09880f70896129c0308da90c2e050c52a4011801e1b4c005837101160cbc44880110b120e24410868b20a900468f6800b001e1b4c006919b02621544045832f1122009c03883710052169c2b58a6b014a00040488a172596004498387c507ea10e428388a102a5022e1c4800f0da6002c00688a5004e01848f6802914b204241b8839104de022c4108ad70d16028a045ca59114a032c1fa8589046210e48cd85070ac215ac1d58ab902a62b04450925f011a1f9a030c371001a0e441c482c7019a0fd42c48507016a2152013c371013a033414c8388801f002c0074021a18e) (ReplayFast.packedGroup 6 0x6aa01ac6df011e00ec0d88035006e103401f87950e0a25a456789ad16da0b5c514810d01062e0c3cb83ad000e42dc5a0403f806e06c4047803f0a6e4bea01fc1b10e0a00fc3228760807f00140d88acf0d8600dc4d680c10ad200ec206803511e22b9c3b08039140a0424332866b038100e6002921e806f00dc0ef80c0806f4af401c8035011e030401f851f0e0a00ec01c8125003608cc01a81b1011e00dc1eb8b82807f04948b381b1007e0cc43828a05148225045a0403f8362022a01cc1b10dbe25a40029233000a0d9401a81b1011e010491e856b015a08cc3828037959e28145b68b41066214ac0fe4035807606c48ae40078dda001a015c0bf00c20a148824007800e00aa019c3ab075e148c04740318942023a017c3b1011d00ae7f591f080130ecc48d8372800f1c140404005800e001403c8009006600ac378869f0de61acc35b86b9005e04c48fd8439006a45241fb8031128e082405c4035800e00140158079019e306435b8007000a00ac377868900f200cc35a86b3006a025403a8036806b1a7435b8007000a00bc01f86a1006a142400484390d7201e4378813100561bbc34f85af0b0a073423d850d0c7500d60048033000e1adc002802f087201e435c91350d6602e481e86a4805f0014003807900561acc35b86ef0d1200cc01784e50492030c8d480b90d4a01dc00486b5087212640668031006a30dc01bcc0d0cfa30b2017c005000e01e4067807a80130014003802b086e45dc01986f10d3a1bcc35986b70dde1a8403c800909ca142c04c803f17e22fa402c8193005d0026002800700f2033c01586ef0d0e00cc35986b70492013460b4007811e00cc01580050d6a1acc35b86ef0d12001c01c80431f1245dc0048c25082a30b2003c037011e00cc00286f108420bcc7d28eff000e2faa01cc0370de6238c01b8033000a001c5f3818f05e500de01980050de21acc35b80cf12d62d64272824700f500ce01580050d6a1a7c34e86b30d7230d46058037264630cc00486790c0a181c019826b183a2fec60a85cf00b500de0028079019e3052018c02b0d3e1a74942402f8bd20072015c6f30056033c471802f0056033c00680050d3a1bcc35986b70d4201cc0188e5307120bcc54087c1031a1422018c02b019e0014039800d150200bc01580cf000a1bcc1c482f30f823bfc0c6882118622fb45f9849b006e13bc611402f805600bc067402b806200ac0028079182a305c00286b50d661adc35c86a10172139403d92d701e622cc9918074805f01e4002402b982e023c017808f006600ac6074033800a1ad435b932c8063305c03e80050de21bcc2d785a701d21f041c4402f9822106c60a402b884e3052003c6b30d6e394c2728098800b4c8c13a800504ee304c006802e800b09dc0158007005e0034601800d182e019c12f8809043e24bc340803105161a7c377800505362f6c1f884ca80631acc35a8bb30de21adc37786b921c2219c607847b02cd00be10f80070de6263a015c0070de609dc10f8bc7001a263a003c03117a224bc015828b012e00c4616802f186e180461282010166179460b800f1f661c7438f87b90e524bbc4128c290726001c024804f17bd00be34f869d0cb20acc33e860505a200cc3bf8bfd1f2e20247d9800f182d00ae12e809700621bc435a86f30d661adc37786b901ae02f43008c2d186e0acc242867d00662ff440490e110ce012c60b802f183e2f7c23d805900b6385c232806f018a00aa019c67d05661ad435b80330816109460f83d30cbe117401c8bde806700cc35986b90cfa3b8415986b51c2e4a5411c872717661f6c386840e817b035c12e80970062179435a86b9184a45dc10080b321c22ff401992950e3a1ee49778c290c6e02f460040d780622f42059c201087a023a04bcc0d006300c45e28c090862023c03e86f304c2300c04b80cf07ee0814066409780622f146048431011e10f4602848101ba1794601800f01e23ecc1c9800707321c7c603872900922f64027c6b50d6e1ae412e827721c2272c145845d012d00c62f286b50d6e1ae4059892f006219e43408c2f0c02308420f808f087a097413b8c1321c2003c14584f90e3a1c7c3dc872925de309c1ce80491396208c5ee403181ae0acc2f280b3009e102c01882631826036460c88130ffe18043dc872718223214003882481af1794059804f04c6035a06cc40b0bca036206bc40b125e035c06cc6270362189206bc8151f8100c635a86b30d72003c02d84f9018a00c4392404f8d6a1adc04780d7083e10c46108c1b1f1218041e9865f009e30bc22e8bdd01b22fe2059c6b50d6e2f3434080b3011e035c20b8bc917960f4c32f8f890c0211745e0804f17a62f0c06cc2b3007102ce5e68681179e01f435986b7088246dc1fb8249060e237413080cc80cf1a7c37781010166019a05ac6110169035e21584231799033e35c800f0d6a1acc0128062811f1bb40478feb2201023e5978feb011d032e3f4879305ae1f2c09e83130bde13d2063cbb31dc22bac8fc84c880ff346403f828d1a4502ee49984e6814722e403c89328023003c008409f8d96145204dc8d103f1000e36f8003003244e2001c0190e0a065c36f870d147e000c1ee89688047008c05d40138046004a03dc07b182902361d187c123e902163d18f310342033c84140838a5a)) (q (ReplayFast.packedGroup 6 0x15d400d8043093a12640808599033e34ec6978057004634ca021d1ed0152006c3e2807f04660bec3c7875100de0722017d1ed0016006c965838f1fc6038405481f5008600bc023808d81aa01be128809101e901a600d8fa30111011e6918d330d0602fc045927b039100be77080551a461a0c699402d81aa49f4044402b80ee1c1c04b40298016415200dc0dd23da002c00d82110dda053200dc6ed00d247b40058041011a006c05d91ed0016458406e8109003200a41ba82db022a15d438385f7008e03fc1ee866b019a03ec00e8067005e133a00dd1ed001601a4020808d01ba053449a80f70212044403782d901aa0f7407d8897047200643358029003a00ac364801b1ec200b425a80e4808301f40888040811b002c06e91ed11820532034c0dd227a002c06e91ed029a238c1ad831100d200647a84069a3da002c06e814d126a03dc7f083dd01f608e418888e31c0a036c0848107011a03e405483d301d20b8c68780d300d1042600591ed01ba041c376893b0299039607f916480e3039403840dd9fd615a42d791ed0016084437680dd00c61c1c03e81090081045e11c825081db016c6b080528057007401580fa806729b41ee80fb006603b208ac045226e466c02a85ad0422039c0284005800a01c2047c3e1011d044e209808e82171484047410587c6023a003c559000d040e22980068203161c00340ff8b0a001a07ec561000d03962608006813f0084047861f05ca03ea04eca6d05ae0be411c83dd01f5020604a80b306ea020202fc2d905ae020a02cd15124be17543f3869722b5006e2d9823905b21b2c00d809d00be023c091865900b247d489e405f8b66172c02f8771013e21d489e409f89ca16cc2f285cb05b20bbc04f87871f3e0be48f680250d0a011a04ec2390b9616cc00d805f0ee217547f580ea80bf1b2c27282d905de201440787170f2203947cf856100bd006e27285e50472172c14582ef047a027404780e907a6394c1f18e4f1d5a006c202409d847202746fa85b30bca172c177809f0f0e3e7c00683f9004902762d9809d227e0ecc04f880500a5000e384800313f503ee00181be818f000c06340558006015207cc00305f900a6001802880c7000c03140b7800602da013c003004d0146001805081ef000c07c40478006011a00ec003003903d6001828681e7000c20e406580060192044c003011103c600191f881df000c84d40ed800627ba075c00302cd03a6001816481cb000c4ad40e3800607fa06ec00301d5036e00188e681b3000c48e40d780062492067c003170d03360018a7e818b000c59940c380062aba060c003168902fe0018a0c817b000c4e140bb8006297205cc00314b102ce0018ab8815f000c51840ad80062912055c0031491029e0018bbe814b000c5a440a380062bba04cc0031715025e0018ad6812b000c5bc408b80062baa041c003154102060018ade80fb000c54f40798006286a03bc00315a501be00189da8083000c50840378006285a016c00313e100ae30a808e8023000c3a440058976001a001c005000601dc15d87310055000e1ec8019005a47b4016800323360012001c005005600b401b80110b8e217c248800b0ad201bc092892d0a6242e486b86a7049e087c06980030b2a029413f8760806f0014015885f005a12442b4806f0022002c441853b090e07840ed8125049e087c298807904e900b6002802b0e6200da008c00500064a6436f804112d100160029299000a000c0cb8760800b01dc2528705000a01f403b83dd08aa0044323802d0e16020402182bb0222158456a8797000d02061ee870b003e283a016c07714de01f41ee852b0a5e023c889849507721c2c03989b4800b1c2c03b83dd15da291c889824b046601f422a80110c8e02bc222801f141e044405387bd000e2e24016800508f22d1c055843f0c5d01f603b83dd118901ee2b5804e80ef000c7f5876080eb15ac021406f804200aa01bc6df000625a2008c00b0dbe0044198905507ba004419880030e0a01ba008c00d0006022c1ee800d006e1b7c00880792226092c11f8075037229bc03e890e80eb01d403b807a80fb08440ca80ba80f7003448a40778dbe4af400840758dbe0cc403a91ed229901d6198919080e7084405140718aae001a001c003036101be0058a9280d70eb404740678a26023a030c3ab076237dc047405f9f4a009201fc64f007d012632b856b0091016e11c82fa80b30ec42898af8800b00143d2404f800a3fb2026c00502d5012e0029252809300147834043800a23c201fc0050df5008601088571e790086010823c806b0014038402180420d3411e4025804a00d201dc005063100d60078062805b00142dd8a6f077600b41b4834b044212b4962402b80760a7c86e802b00d600fa015c005008600fc01b800b006a012c02785bb0c8e01242b4805b048a23c41258059025a4bcc07a804d0b3e49540154059800a00d401f804f009215a400580430096016c122864711e2092c2dd8a6f00b242e4015c6470b7600aa02dc14106d50166270805f044202fa026c647011e23d402681a4809f227401a404b8076012c14f404d9e0217f4249859c809700142b48035007e012c1df85d9048a23c427b85730229012e095808e809300ec14f40438076141201fd113006900ee1ee8034806f00d41ee800b0e0a) (ReplayFast.packedGroup 5 0x71c05c853d0d9208bc32c86670cd21c0c1b7838c807303f407f91650001001e49a8006806b00d400090dd006b3fac39e4013802644e2016d14d227208e40cb8c3c802f005c323802c805f030405f80ef0c5e02b2016c02d007244e2016c3dd002f00ec00b83610b99005e8f6913900164af4012806323da00b407d86450cd600bc00b801d006a0ecc15e4035821a03b2016d1ed005a30f2017c04b1be900b68f68296805712cc26a4029800244e2013c08d00a10086010802383be0002010c01d01f616cc00d800b000224d401080a100da02d403283ef01e201dc16b86cd05f21e343c3880b0e2e014c25883ab219a03aa010c001126a002c00e801b0042230406340218016007482a801b01f6000449a85b3004200a41284021800224d407d85b30036003401088c1004d0086000893500360b5c383810f047202aa00cc8c1000100562e38000802743740004005816e035c05580a3012a0b6c25987f100c6006c00585c700fa019c268854b0fba08e411b82350fd21c5c27984f1027e041404785b70025000600586ed1fd6415400a80191fd615ac027835b0046001c376800100c6003c00d802f00be1e343c3878f10161e4c3f4871b005600b405b8005003a1704008911b027a2204040802111fe042c07d8185022e09440448375014e027c71085d302264aca002c005002100b6007801b0ad6013c1ad8035217600b201ac10300e1001602e879300be446c44080810042042c01a8103000900d625b80ca802b00048cd800700461bb400080150b5a039c00580511fd601ba011c00110f500563768feb01a9001e00386ed23da065c06a4007800e00048cd40078dda001c0cb804901e9001e37680630002002c0228365032e003c00d92cb1c3a07d401a80150f1e008c3a880fd038602c40ce80fb000e12c40214015801601140cb8014806b002c02281970f0e0052011c7a306ca065c3c78751006a022406480fb0046010e3c787e506e644f201ac0d110ba3d1a014c2391b16016a013c0fb004e0ddc0414023896a44f2000c6ed00c6003c7f591ed000215ac01192cb071e03840fa821300ea11cc0148103003600b2017c05f05ed008e00586ed1fd64154000856b0dda47b40318feb001e006c00c802306b6013a011c36f070a017c16582c305ee1e1c3d1808901aa034432481030c7d000604386ed1fd6002c82a80011c3a169401a401580362324034837f00550006376800b00c6003c7f5802f23da006c054825101aa03d404880011a46010c00a80df03ea07dc3e083911a760d6c159867b00d20b4c06c878d0ef6008c3e7907b08cd010e8f680a904a2035407a80911a46))) (q (q (ReplayFast.packedGroup 4 0x77c0314001801644e40038ee1001244e400d913d018202b40008697004a018c007911b05ee033c3c780030ea2007a012d1390422000434b86951dc2002400d913d0182157c889823305f21e3c3f284d500d647fc8f6862900e500060049139004a08cc0008ee123da066c01788870b460c2a012cee1004a0b6416b808b057601da012c0c1227a02b477080092272006c05382f90f0e1e3c3a88027019e000c00fc02501161da400f80d4804f12cc3638716804b03f407f916510f60fec0134009a272006c89e80c101f603ac00e800b1dc203c40049151217d0076003913880330444015401780d6117a001c0170032000c00e864f00e9007600c800307ba03ec15d803305de00d41ad801b007200940618a27018a027425a8787267a19ac00e402587ba03ec1778035005a02f40578079096a0ecc22f88e3004900b600d80fb006a08e401682d701660ecc02c402d81f608e400d803500120be470280f30f1e1d4446c81c88007006415d8033006a026c16b803f07ba03ec15e8df505de00b4177800300130ecc17c91510f1e1f94004403f80320d6c3d7803e8007000c01b4019803244e201dc06b012500de02080948067002c01a803722c23f841ad905500fa453400d804d007229b402a803324be1f8c3ee87e70f9e21043a9915f0576) (ReplayFast.packedGroup 3 0x35401b8211000e09440028009002203ec010823900c20162008c01f0e9a1da494780a480130014000867522720024383800704a2008c177803701aa44f400682d90132005401e854b1e7608e43ee801f01f500160008675227200243838007004a084400680970046035419e80fd005202642d4800480130004383802500460bbc33a801d004e44e406a803704a24a043c787510fca002407a87690052004400c83ab212a01aa014c0fd01c900262b58009013245942ba85f901fd009e00086752279007600086750039009600086750051008e00086750b9900067f580012271007e25a80848003008c00040099bf2)) (q (ReplayFast.packedGroup 2 0xc15480008007001400087070cea02241ad800300f60292001c0010cea44f43838007000a022400180990966094401180d500360024006800f00c6171c071803109a20f5401d4009800219d489e8707000e00140448003013212cc01180d50576025c00a8016800b0004383802500460bbc33a9139227a) (ReplayFast.packedGroup 0 0x6ed00023fac00940018016000c80480008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27698 : (runProg 6 (evenMask 217) (s27698,get4 s27698 0) p27698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h79 h84 h88 h92 h96 h104 h108 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27698 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,Z5044,Z795,Z795⟩,⟨Z1813,(R Z6486 u116 116),Z1813,Z1813⟩,⟨Z2658,(R Z7333 u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4260,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5389 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),(R Z6791 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,(R (R (R Z7723 u88 88) u104 104) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R Z4648 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u92 92),Z5670,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2234,Z6929,Z2234,Z2234⟩,Z3231⟩,⟨⟨Z568,Z4865,Z568,Z568⟩,⟨(R u96 Z1581 96),(R Z5801 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2418,Z7115,Z2418,Z2418⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z5256,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R Z6634 u104 104),Z1829,Z1829⟩,⟨Z2680,(R Z7392 u108 108),Z2680,Z2680⟩⟩,⟨⟨Z292,Z4344,Z292,Z292⟩,⟨(R Z1123 u88 88),Z5429,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2042,(R Z6861 u116 116),Z2042,Z2042⟩,⟨(R u121 Z2952 121),(R (R Z7762 u92 92) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z481,(R Z4727 u127 127),Z481,Z481⟩,⟨Z1386,Z5696,Z1386,Z1386⟩,⟨Z2251,(R Z6980 u116 116),Z2251,Z2251⟩,Z3353⟩,⟨⟨Z609,Z4886,Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5842 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,(R Z7154 u108 108),Z2472,Z2472⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R Z5302 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6723,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7518 u88 88) u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4506,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5486,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6888,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R (R Z7828 u108 108) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,Z4781,Z514,Z514⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5742 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7005 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3430⟩,⟨⟨Z663,Z4934,Z663,Z663⟩,⟨Z1749,Z5954,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7236 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,⟨(R u84 Z950 84),Z5353,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,(R Z6754 u92 92),Z1928,Z1928⟩,⟨Z2850,(R (R Z7633 u88 88) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z343 7),Z4563,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R Z5550 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R Z6906 u88 88),Z2187,Z2187⟩,(R u64 Z3088 64)⟩,⟨⟨Z548,(R Z4812 u127 127),Z548,Z548⟩,⟨(R u126 Z1536 126),Z5771,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2377 126),(R Z7064 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3500⟩,⟨⟨(R u7 Z707 7),Z5000,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,Z6122,Z1767,Z1767⟩,⟨Z2611,(R (R Z7283 u104 104) u108 108),Z2611,Z2611⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z5049,Z799,Z799⟩,⟨Z1817,(R (R Z6514 u88 88) u104 104),Z1817,Z1817⟩,⟨(R Z2662 u116 116),(R (R Z7343 u88 88) u92 92),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5401,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6817,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R Z7737 u92 92) u108 108),(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R (R Z2928 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z452,Z4667,Z452,Z452⟩,⟨Z1347,Z5674,Z1347,Z1347⟩,⟨(R Z2238 u108 108),Z6937,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z573,Z4869,Z573,Z573⟩,⟨(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R Z5815 u127 127),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128)⟩,⟨Z2432,(R Z7125 u88 88),Z2432,Z2432⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z5267 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R Z6666 u116 116),Z1833,Z1833⟩,⟨(R Z2692 u20 20),(R (R Z7451 u92 92) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z297,Z4384,Z297,Z297⟩,⟨(R Z1128 u88 88),Z5452,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2052,Z6866,Z2052,Z2052⟩,⟨(R u121 Z2957 121),(R (R Z7768 u92 92) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z485,(R Z4732 u127 127),Z485,Z485⟩,⟨(R Z1390 u92 92),(R Z5701 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2255,(R (R Z6990 u88 88) u116 116),Z2255,Z2255⟩,Z3373⟩,⟨⟨Z632,Z4891,Z632,Z632⟩,⟨Z1706,(R Z5851 u127 127),Z1706,Z1706⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7168 u108 108) u116 116),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),(R Z5312 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1894 u53 53),(R Z6727 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7527 u92 92) u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4524,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5493 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6892,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,Z4793,Z519,Z519⟩,⟨Z1475,(R Z5752 u127 127),Z1475,Z1475⟩,⟨Z2323,(R Z7023 u108 108),Z2323,Z2323⟩,Z3443⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4946,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1753,Z5998,Z1753,Z1753⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7252 u92 92) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3663⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4115,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z969,(R Z5362 u127 127),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6759 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2855 117),(R Z7640 u88 88),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4588 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5579,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6911,Z2196,Z2196⟩,(R Z3095 u58 58)⟩,⟨⟨Z552,Z4840,Z552,Z552⟩,⟨(R u126 Z1544 126),Z5776,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2386 126),(R Z7084 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3506⟩,⟨⟨(R u7 Z716 7),Z5018,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,Z6142,Z1789,Z1789⟩,⟨Z2619,(R Z7289 u108 108),Z2619,Z2619⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z803 96),(R Z5056 u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1821,(R Z6542 u92 92),Z1821,Z1821⟩,⟨Z2667,(R Z7356 u92 92),Z2667,Z2667⟩⟩,⟨⟨Z267,Z4308,Z267,Z267⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6841 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R (R Z7744 u92 92) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4687,Z459,Z459⟩,⟨Z1364,Z5680,Z1364,Z1364⟩,⟨Z2243,(R Z6955 u108 108),Z2243,Z2243⟩,Z3318⟩,⟨⟨(R Z593 u92 92),Z4874,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R Z5827 u127 127),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z7132 u92 92) u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z5275,Z859,Z859⟩,⟨Z1837,(R Z6690 u108 108),Z1837,Z1837⟩,⟨(R u117 Z2755 117),Z7506,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4416,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5463 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R Z6874 u104 104) u108 108),Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7808 u104 104) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z489,Z4745,Z489,Z489⟩,⟨Z1398,Z5714,Z1398,Z1398⟩,⟨Z2259,(R Z6995 u92 92),Z2259,Z2259⟩,Z3385⟩,⟨⟨(R Z647 u79 79),Z4896,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1726,(R Z5856 u127 127),Z1726,Z1726⟩,⟨Z2507,(R Z7200 u116 116),Z2507,Z2507⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5320,Z917,Z917⟩,⟨(R u117 Z1903 117),Z6740,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2813 126),Z7549,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4543,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),Z5501,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6896 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7852 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,(R Z4798 u127 127),Z535,Z535⟩,⟨(R Z1495 u125 125),Z5758,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2332,Z7046,Z2332,Z2332⟩,Z3456⟩,⟨⟨Z692,(R Z4951 u127 127),Z692,Z692⟩,⟨Z1758,(R Z6022 u116 116),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),Z7262,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3677⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4227,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5376,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1957,Z6763,Z1957,Z1957⟩,⟨(R u117 Z2864 117),(R (R Z7648 u92 92) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4620 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1290,Z5656,Z1290,Z1290⟩,⟨Z2210,(R Z6915 u116 116),Z2210,Z2210⟩,(R u126 Z3205 126)⟩,⟨⟨Z556,(R Z4848 u127 127),Z556,Z556⟩,⟨Z1564,Z5781,Z1564,Z1564⟩,⟨(R u126 Z2393 126),Z7092,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3527⟩,⟨⟨(R u7 Z723 7),Z5027,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1793,Z6166,Z1793,Z1793⟩,⟨Z2632,Z7299,Z2632,Z2632⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5219,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z6566 u92 92),Z1825,Z1825⟩,⟨Z2672,(R (R Z7360 u92 92) u116 116),Z2672,Z2672⟩⟩,⟨⟨Z284,Z4328,Z284,Z284⟩,⟨Z1107,(R Z5411 u127 127),Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z6856,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R (R Z7754 u92 92) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,Z4704,Z473,Z473⟩,⟨Z1379,Z5691,Z1379,Z1379⟩,⟨Z2247,(R Z6972 u92 92),Z2247,Z2247⟩,Z3326⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4881,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u1 Z1672 1),(R Z5836 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,(R Z7141 u108 108),Z2459,Z2459⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R Z5284 u127 127),Z882,Z882⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6713,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u117 Z2764 117),(R Z7510 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4487,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5471,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z6884,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7823 u104 104) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z493,(R Z4750 u127 127),Z493,Z493⟩,⟨(R (R Z1419 u20 20) u32 32),Z5736,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2266,(R (R Z6999 u92 92) u116 116),Z2266,Z2266⟩,Z3422⟩,⟨⟨Z652,Z4921,Z652,Z652⟩,⟨Z1741,Z5866,Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R Z7217 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z5325,Z943,Z943⟩,⟨(R u117 Z1914 117),(R Z6746 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2825,Z7602,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4551 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z5530,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6900,Z2171,Z2171⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z544 u79 79),Z4806,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1499 u125 125),Z5766,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z7054,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩,⟨⟨Z701,(R Z4965 u127 127),Z701,Z701⟩,⟨Z1762,(R Z6058 u88 88),Z1762,Z1762⟩,⟨Z2605,(R Z7270 u116 116),Z2605,Z2605⟩,Z3694⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4248,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1023,(R Z5381 u127 127),Z1023,Z1023⟩,⟨(R Z1974 u104 104),Z6772,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2885,(R (R (R Z7692 u88 88) u92 92) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),Z4640,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5663,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2228,Z6923,Z2228,Z2228⟩,(R u126 Z3209 126)⟩,⟨⟨Z563,Z4859,Z563,Z563⟩,⟨(R Z1576 u32 32),(R Z5788 u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2404,(R Z7108 u92 92),Z2404,Z2404⟩,Z3534⟩,⟨⟨Z769,Z5039,Z769,Z769⟩,⟨Z1799,(R Z6382 u104 104),Z1799,Z1799⟩,⟨Z2652,(R Z7310 u92 92),Z2652,Z2652⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z796 96),Z5045,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1814,(R (R Z6494 u88 88) u92 92),Z1814,Z1814⟩,⟨Z2659,Z7334,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4276,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),Z5390,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1986 7),Z6803,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2898 64),(R (R Z7727 u88 88) u108 108),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4651,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1340 u92 92),(R Z5671 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2235,(R Z6930 u116 116),Z2235,Z2235⟩,(R Z3237 u61 61)⟩,⟨⟨Z569,Z4866,Z569,Z569⟩,⟨(R u96 Z1584 96),(R Z5806 u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2426,Z7117,Z2426,Z2426⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z5257 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,(R Z6638 u108 108),Z1830,Z1830⟩,⟨Z2683,(R (R Z7393 u108 108) u116 116),Z2683,Z2683⟩⟩,⟨⟨Z294,Z4348,Z294,Z294⟩,⟨(R Z1124 u88 88),Z5444,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2043,Z6863,Z2043,Z2043⟩,⟨(R u121 Z2953 121),(R (R Z7763 u92 92) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z482,(R Z4728 u127 127),Z482,Z482⟩,⟨Z1387,(R Z5697 u127 127),Z1387,Z1387⟩,⟨Z2252,(R (R Z6982 u88 88) u92 92),Z2252,Z2252⟩,Z3355⟩,⟨⟨Z615,Z4887,Z615,Z615⟩,⟨(R u65 Z1698 65),Z5845,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2474 64),(R Z7156 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z5305,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6724,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7519 u88 88),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4508,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5487 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6889,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z7830 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,Z4782,Z515,Z515⟩,⟨(R (R Z1470 u30 30) u61 61),Z5745,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7012 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3433⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4935,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R (R Z7246 u88 88) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩⟩,⟨⟨⟨Z156,Z4092,Z156,Z156⟩,⟨(R u84 Z952 84),Z5354,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,Z6756,Z1931,Z1931⟩,⟨(R Z2851 u53 53),(R Z7635 u88 88),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z344 7),Z4564,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z5570,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u108 108),(R Z6907 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 Z3089 64)⟩,⟨⟨Z549,Z4823,Z549,Z549⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5772,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2380 126),Z7068,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩,⟨⟨(R u7 Z710 7),(R Z5001 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z6126 u88 88),Z1773,Z1773⟩,⟨(R Z2612 u116 116),(R (R Z7285 u104 104) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z800 96),(R Z5050 u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1818,(R (R Z6518 u88 88) u108 108),Z1818,Z1818⟩,⟨(R Z2663 u116 116),(R (R Z7349 u88 88) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4303,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5402 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z2929 u88 88) u104 104) u116 116) u128 128),(R Z7738 u92 92),(R (R (R (R Z2929 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2929 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z453,Z4668,Z453,Z453⟩,⟨Z1349,Z5677,Z1349,Z1349⟩,⟨(R Z2239 u108 108),Z6938,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z574,Z4870,Z574,Z574⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z5816 u127 127),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2438,(R Z7128 u92 92),Z2438,Z2438⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z5268,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R (R Z6674 u104 104) u108 108),Z1834,Z1834⟩,⟨(R u117 Z2748 117),(R Z7470 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z298,Z4396,Z298,Z298⟩,⟨Z1129,(R Z5453 u127 127),Z1129,Z1129⟩,⟨Z2053,(R Z6867 u116 116),Z2053,Z2053⟩,⟨(R u121 Z2961 121),(R Z7798 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,Z4734,Z486,Z486⟩,⟨(R Z1391 u92 92),Z5705,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2256,(R Z6992 u92 92),Z2256,Z2256⟩,Z3380⟩,⟨⟨Z635,Z4892,Z635,Z635⟩,⟨Z1712,(R Z5852 u127 127),Z1712,Z1712⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7169 u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5315,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1895 u53 53),Z6728,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7529 u92 92) u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4528,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5496,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,Z6893,Z2131,Z2131⟩,⟨(R u57 Z3032 57),(R (R Z7845 u104 104) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z522,Z4794,Z522,Z522⟩,⟨Z1481,Z5753,Z1481,Z1481⟩,⟨Z2325,Z7026,Z2325,Z2325⟩,Z3446⟩,⟨⟨Z679,Z4947,Z679,Z679⟩,⟨Z1754,Z6002,Z1754,Z1754⟩,⟨Z2560,(R (R Z7253 u92 92) u108 108),Z2560,Z2560⟩,Z3665⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4116,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z999 84),Z5371,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6760 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2857,(R (R Z7641 u88 88) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),Z4596,(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R u121 Z1279 121),Z5584,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R Z6912 u104 104),Z2198,Z2198⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨Z553,Z4842,Z553,Z553⟩,⟨(R u126 Z1545 126),Z5777,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2388 126),(R Z7085 u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3517⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z6150 u104 104),Z1790,Z1790⟩,⟨Z2620,Z7293,Z2620,Z2620⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z804 96),Z5193,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1822,(R (R Z6550 u92 92) u104 104),Z1822,Z1822⟩,⟨Z2668,(R (R Z7357 u92 92) u104 104),Z2668,Z2668⟩⟩,⟨⟨Z268,(R Z4311 u127 127),Z268,Z268⟩,⟨Z1088,(R Z5407 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R (R Z6843 u92 92) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R (R Z7749 u92 92) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z469,Z4688,Z469,Z469⟩,⟨Z1365,Z5685,Z1365,Z1365⟩,⟨Z2244,Z6956,Z2244,Z2244⟩,Z3319⟩,⟨⟨(R Z594 u108 108),(R Z4875 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1659,Z5830,Z1659,Z1659⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z7133 u92 92) u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R Z5276 u127 127),Z864,Z864⟩,⟨Z1838,(R (R Z6694 u108 108) u116 116),Z1838,Z1838⟩,⟨(R u117 Z2757 117),(R Z7507 u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4420 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z5464,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7810 u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z490,Z4746,Z490,Z490⟩,⟨Z1404,Z5715,Z1404,Z1404⟩,⟨Z2260,(R (R Z6996 u92 92) u104 104),Z2260,Z2260⟩,Z3386⟩,⟨⟨(R Z649 u79 79),Z4901,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1729,Z5860,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z7203,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z5321,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1905 117),Z6741,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z2815 126),Z7556,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4544,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5506,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2160 u58 58),(R Z6897 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z540 u79 79),Z4801,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1496 u125 125),Z5759,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,(R Z7048 u104 104),Z2334,Z2334⟩,Z3458⟩,⟨⟨Z693,Z4959,Z693,Z693⟩,⟨Z1759,Z6026,Z1759,Z1759⟩,⟨(R (R Z2582 u54 54) u58 58),Z7266,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3689⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4228,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5377,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R Z1971 u104 104),Z6766,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2876 u127 127),(R (R Z7650 u92 92) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4623,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z5660,Z1302,Z1302⟩,⟨Z2212,Z6918,Z2212,Z2212⟩,(R u126 Z3206 126)⟩,⟨⟨Z560,Z4856,Z560,Z560⟩,⟨Z1565,(R Z5782 u127 127),Z1565,Z1565⟩,⟨(R u126 Z2394 126),(R Z7097 u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3530⟩,⟨⟨(R u7 Z725 7),(R Z5028 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1794,(R Z6218 u108 108),Z1794,Z1794⟩,⟨Z2634,(R Z7303 u108 108),Z2634,Z2634⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5220,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,(R Z6610 u104 104),Z1826,Z1826⟩,⟨Z2674,Z7363,Z2674,Z2674⟩⟩,⟨⟨Z287,Z4332,Z287,Z287⟩,⟨Z1108,Z5415,Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6857,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7755 u92 92) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z476,(R Z4707 u127 127),Z476,Z476⟩,⟨Z1381,(R Z5692 u127 127),Z1381,Z1381⟩,⟨Z2248,Z6976,Z2248,Z2248⟩,Z3337⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4882 u127 127),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u65 Z1689 65),(R Z5837 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z7146,Z2461,Z2461⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z5291 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6714,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7512 u88 88) u92 92),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4492,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5472 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6885,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R (R Z7825 u104 104) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z496,Z4768,Z496,Z496⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5737 u127 127),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2295,(R Z7000 u92 92),Z2295,Z2295⟩,Z3425⟩,⟨⟨Z653,Z4926,Z653,Z653⟩,⟨Z1743,(R Z5867 u127 127),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7223 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z5326 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,Z6748,Z1919,Z1919⟩,⟨Z2830,(R Z7627 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z340 7),(R Z4552 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5531 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6901,Z2180,Z2180⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z545 u79 79),Z4807,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5767 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R Z2345 u125 125),(R Z7058 u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3473⟩,⟨⟨Z702,Z4977,Z702,Z702⟩,⟨Z1763,(R Z6062 u92 92),Z1763,Z1763⟩,⟨(R Z2607 u116 116),(R Z7274 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨Z189,(R Z4251 u127 127),Z189,Z189⟩,⟨Z1044,Z5382,Z1044,Z1044⟩,⟨(R Z1976 u104 104),Z6773,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u64 Z2887 64),(R (R (R Z7693 u88 88) u92 92) u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4643,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5665,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2230,Z6924,Z2230,Z2230⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z564,Z4861,Z564,Z564⟩,⟨(R Z1577 u32 32),Z5794,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2407,Z7110,Z2407,Z2407⟩,Z3545⟩,⟨⟨Z771,Z5040,Z771,Z771⟩,⟨Z1803,(R Z6386 u108 108),Z1803,Z1803⟩,⟨Z2655,Z7314,Z2655,Z2655⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z797,(R Z5046 u127 127),Z797,Z797⟩,⟨Z1815,(R Z6506 u88 88),Z1815,Z1815⟩,⟨(R Z2660 u116 116),Z7337,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4278,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1062 117),Z5395,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),Z6812,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z7728 u88 88) u108 108) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z436,Z4652,Z436,Z436⟩,⟨Z1341,Z5672,Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6932,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z570,(R Z4867 u127 127),Z570,Z570⟩,⟨(R (R Z1605 u79 79) u127 127),Z5809,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2428,(R (R Z7118 u88 88) u92 92),Z2428,Z2428⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5258,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z6646 u116 116),Z1831,Z1831⟩,⟨(R Z2689 u20 20),(R Z7444 u92 92),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z295,Z4364,Z295,Z295⟩,⟨(R Z1125 u88 88),Z5447,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2044,(R Z6864 u104 104),Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R (R (R Z7764 u92 92) u108 108) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z483,(R Z4729 u127 127),Z483,Z483⟩,⟨(R Z1388 u92 92),Z5699,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2253,(R (R Z6988 u88 88) u108 108),Z2253,Z2253⟩,Z3357⟩,⟨⟨Z625,(R Z4888 u127 127),Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z5846 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z7158 u104 104),Z2484,Z2484⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5310,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,Z6725,Z1871,Z1871⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z7520 u88 88) u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4510 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5491,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z6890 u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z7831,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z517,(R Z4783 u127 127),Z517,Z517⟩,⟨(R (R Z1471 u30 30) u61 61),Z5750,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7014 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3437⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4936 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1751,(R Z5986 u88 88),Z1751,Z1751⟩,⟨(R u121 Z2548 121),(R Z7250 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3653⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4096,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z958,Z5356,Z958,Z958⟩,⟨Z1937,Z6757,Z1937,Z1937⟩,⟨(R u117 Z2852 117),(R (R Z7638 u88 88) u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4583,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R Z5571 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6909,Z2189,Z2189⟩,(R u64 Z3090 64)⟩,⟨⟨Z550,Z4824,Z550,Z550⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5773 u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2382 126),Z7073,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3503⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R Z6130 u92 92),Z1787,Z1787⟩,⟨Z2613,(R Z7287 u108 108),Z2613,Z2613⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z801 96),Z5054,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1819,(R (R Z6526 u88 88) u116 116),Z1819,Z1819⟩,⟨(R Z2664 u116 116),(R Z7353 u92 92),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4304,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5403,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z2930 u88 88) u104 104) u116 116) u128 128),(R Z7742 u92 92),(R (R (R (R Z2930 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2930 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z456,(R Z4672 u127 127),Z456,Z456⟩,⟨Z1358,Z5678,Z1358,Z1358⟩,⟨(R Z2240 u108 108),(R Z6949 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z577,Z4871,Z577,Z577⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5821,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R Z2449 u79 79),(R Z7130 u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3568⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨(R u65 Z854 65),Z5272,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,(R (R Z6682 u104 104) u116 116),Z1835,Z1835⟩,⟨(R u117 Z2749 117),(R Z7502 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4411,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5461,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R Z6869 u104 104),Z2055,Z2055⟩,⟨(R u121 Z2962 121),(R Z7799 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z487,Z4735,Z487,Z487⟩,⟨(R Z1392 u92 92),(R Z5706 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2257,(R Z6993 u92 92),Z2257,Z2257⟩,Z3382⟩,⟨⟨Z644,(R Z4893 u127 127),Z644,Z644⟩,⟨Z1723,Z5854,Z1723,Z1723⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7178 u92 92),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z5316,Z909,Z909⟩,⟨(R Z1897 u53 53),Z6731,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z2809 126),Z7533,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4531,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5497,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2151,Z6894,Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R (R Z7849 u108 108) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z523,Z4796,Z523,Z523⟩,⟨Z1484,Z5754,Z1484,Z1484⟩,⟨Z2326,(R (R Z7032 u108 108) u116 116),Z2326,Z2326⟩,Z3451⟩,⟨⟨Z689,Z4949,Z689,Z689⟩,⟨Z1755,(R Z6010 u104 104),Z1755,Z1755⟩,⟨Z2563,(R (R Z7255 u92 92) u116 116),Z2563,Z2563⟩,Z3670⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4120 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z5372 u127 127),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z1955,Z6761,Z1955,Z1955⟩,⟨Z2858,(R Z7645 u92 92),Z2858,Z2858⟩⟩,⟨⟨Z387,Z4616,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5585 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2206,(R Z6913 u108 108),Z2206,Z2206⟩,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128)⟩,⟨⟨Z554,Z4846,Z554,Z554⟩,⟨(R u126 Z1546 126),(R Z5778 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z7087,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3519⟩,⟨⟨(R u7 Z720 7),(R Z5020 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z6154 u108 108),Z1791,Z1791⟩,⟨Z2623,(R Z7297 u92 92),Z2623,Z2623⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z806 u79 79),Z5198,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1823,(R (R Z6554 u92 92) u108 108),Z1823,Z1823⟩,⟨Z2669,(R (R Z7358 u92 92) u108 108),Z2669,Z2669⟩⟩,⟨⟨Z269,(R Z4312 u127 127),Z269,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),Z5409,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z6844 u92 92) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R (R Z7750 u92 92) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z470,(R Z4691 u127 127),Z470,Z470⟩,⟨Z1367,(R Z5686 u127 127),Z1367,Z1367⟩,⟨Z2245,(R Z6957 u116 116),Z2245,Z2245⟩,Z3322⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4876,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u1 Z1663 1),(R Z5831 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z7135 u92 92) u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,Z5282,Z869,Z869⟩,⟨Z1839,(R Z6698 u108 108),Z1839,Z1839⟩,⟨(R u117 Z2758 117),(R Z7508 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4473,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5466,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z6878 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7812 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z491,Z4748,Z491,Z491⟩,⟨Z1410,Z5723,Z1410,Z1410⟩,⟨Z2261,(R (R Z6997 u92 92) u108 108),Z2261,Z2261⟩,Z3388⟩,⟨⟨Z650,(R Z4902 u127 127),Z650,Z650⟩,⟨Z1734,(R Z5861 u127 127),Z1734,Z1734⟩,⟨(R u57 Z2521 57),(R Z7204 u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4048 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z5322,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1909 117),(R Z6743 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 Z2816 126),(R (R Z7592 u92 92) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4547,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5507 u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6898,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z541 u79 79),Z4803,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1497 u125 125),(R Z5760 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,(R Z7049 u108 108),Z2336,Z2336⟩,Z3469⟩,⟨⟨Z699,Z4963,Z699,Z699⟩,⟨Z1760,Z6030,Z1760,Z1760⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7267 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩⟩,⟨⟨⟨Z185,Z4243,Z185,Z185⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z5379,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R Z1972 u104 104),Z6767,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2878,(R (R Z7683 u108 108) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5661,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2213,Z6920,Z2213,Z2213⟩,(R u126 Z3207 126)⟩,⟨⟨Z561,Z4857,Z561,Z561⟩,⟨Z1566,Z5786,Z1566,Z1566⟩,⟨Z2401,(R Z7103 u108 108),Z2401,Z2401⟩,Z3531⟩,⟨⟨Z758,(R Z5035 u127 127),Z758,Z758⟩,⟨Z1796,(R Z6334 u108 108),Z1796,Z1796⟩,⟨Z2635,Z7308,Z2635,Z2635⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3822,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z5221 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R Z6614 u108 108),Z1827,Z1827⟩,⟨Z2677,(R Z7366 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z288,Z4336,Z288,Z288⟩,⟨Z1112,(R Z5416 u127 127),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z6858 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),(R (R (R Z7759 u92 92) u104 104) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z479,Z4721,Z479,Z479⟩,⟨Z1384,Z5693,Z1384,Z1384⟩,⟨Z2249,(R Z6978 u108 108),Z2249,Z2249⟩,Z3351⟩,⟨⟨Z599,Z4883,Z599,Z599⟩,⟨(R u65 Z1692 65),Z5840,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2462 64),(R Z7147 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),Z5296,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6715,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7514 u88 88),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4496,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5479,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6886,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z7826 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z503,Z4774,Z503,Z503⟩,⟨Z1447,Z5740,Z1447,Z1447⟩,⟨Z2310,Z7001,Z2310,Z2310⟩,Z3427⟩,⟨⟨Z654,Z4927,Z654,Z654⟩,⟨Z1744,(R Z5868 u127 127),Z1744,Z1744⟩,⟨(R u121 Z2541 121),(R Z7227 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z5338,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z6751,Z1924,Z1924⟩,⟨(R Z2848 u53 53),(R (R Z7628 u108 108) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z341 7),Z4554,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z5539,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u108 108),Z6903,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3069 u127 127)⟩,⟨⟨Z546,Z4810,Z546,Z546⟩,⟨(R u126 Z1533 126),Z5768,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2346 u125 125),Z7059,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3475⟩,⟨⟨Z703,(R Z4978 u127 127),Z703,Z703⟩,⟨Z1764,(R Z6082 u104 104),Z1764,Z1764⟩,⟨(R Z2608 u116 116),(R Z7276 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3707⟩⟩,⟨⟨⟨Z194,(R Z4252 u127 127),Z194,Z194⟩,⟨(R Z1046 u53 53),Z5383,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z6775 u108 108),Z1977,Z1977⟩,⟨Z2888,(R (R (R Z7695 u88 88) u92 92) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,Z5666,Z1322,Z1322⟩,⟨Z2232,Z6926,Z2232,Z2232⟩,(R u64 Z3220 64)⟩,⟨⟨Z565,Z4862,Z565,Z565⟩,⟨(R Z1578 u32 32),Z5799,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2412,(R Z7113 u104 104),Z2412,Z2412⟩,Z3546⟩,⟨⟨(R Z779 u32 32),(R Z5041 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,(R Z6394 u116 116),Z1805,Z1805⟩,⟨Z2656,(R Z7328 u108 108),Z2656,Z2656⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z798 96),Z5048,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1816,(R Z6510 u88 88),Z1816,Z1816⟩,⟨(R Z2661 u116 116),(R Z7339 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4288,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5396 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),Z6815,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R Z7729 u88 88) u108 108),(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R (R Z2926 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4664,Z440,Z440⟩,⟨Z1346,Z5673,Z1346,Z1346⟩,⟨(R Z2237 u108 108),(R Z6936 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z571,Z4868,Z571,Z571⟩,⟨(R u96 Z1635 96),Z5814,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2429,(R Z7120 u88 88),Z2429,Z2429⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R Z6654 u104 104),Z1832,Z1832⟩,⟨(R Z2691 u20 20),(R (R Z7449 u92 92) u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z296,(R Z4368 u127 127),Z296,Z296⟩,⟨(R Z1126 u88 88),Z5451,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2047,(R Z6865 u108 108),Z2047,Z2047⟩,⟨(R u121 Z2956 121),(R (R Z7765 u92 92) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z484,(R Z4731 u127 127),Z484,Z484⟩,⟨(R Z1389 u92 92),Z5700,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,(R Z6989 u88 88),Z2254,Z2254⟩,Z3359⟩,⟨⟨Z631,Z4889,Z631,Z631⟩,⟨(R u65 Z1701 65),Z5850,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7167 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3988,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R Z5311 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,(R Z6726 u104 104),Z1893,Z1893⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7523 u92 92),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4512 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5492,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6891 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R (R Z7843 u104 104) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z518,Z4787,Z518,Z518⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5751 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2322,(R Z7018 u108 108),Z2322,Z2322⟩,Z3439⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4937,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1752,(R Z5990 u92 92),Z1752,Z1752⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7251 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3661⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4111,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z961,Z5361,Z961,Z961⟩,⟨(R (R Z1948 u46 46) u54 54),Z6758,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2854 117),(R (R Z7639 u88 88) u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4584,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5576 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z6910,Z2194,Z2194⟩,Z3091⟩,⟨⟨Z551,Z4839,Z551,Z551⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5774,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2384 126),Z7074,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3505⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z6138,Z1788,Z1788⟩,⟨Z2616,(R (R Z7288 u108 108) u116 116),Z2616,Z2616⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,(R Z5055 u127 127),Z802,Z802⟩,⟨Z1820,(R Z6538 u92 92),Z1820,Z1820⟩,⟨Z2665,(R Z7355 u92 92),Z2665,Z2665⟩⟩,⟨⟨Z247,Z4307,Z247,Z247⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z6840 u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R (R Z7743 u92 92) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z458,Z4683,Z458,Z458⟩,⟨Z1363,(R Z5679 u127 127),Z1363,Z1363⟩,⟨Z2241,Z6951,Z2241,Z2241⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z583,Z4873,Z583,Z583⟩,⟨(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R Z5822 u127 127),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z7131 u92 92),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5274,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R Z6686 u104 104),Z1836,Z1836⟩,⟨(R u117 Z2751 117),Z7504,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4415,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5462,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2056,Z6871,Z2056,Z2056⟩,⟨(R u121 Z2963 121),(R Z7804 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z488,Z4741,Z488,Z488⟩,⟨Z1397,(R Z5707 u127 127),Z1397,Z1397⟩,⟨Z2258,(R Z6994 u92 92),Z2258,Z2258⟩,Z3384⟩,⟨⟨(R Z646 u79 79),Z4895,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1724,Z5855,Z1724,Z1724⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7185,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z5317,Z915,Z915⟩,⟨(R u117 Z1900 117),(R Z6738 u92 92),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2812 126),(R Z7542 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,Z4541,Z334,Z334⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5498 u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6895,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R (R Z7851 u108 108) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z529,Z4797,Z529,Z529⟩,⟨Z1487,Z5755,Z1487,Z1487⟩,⟨Z2330,(R Z7043 u92 92),Z2330,Z2330⟩,Z3454⟩,⟨⟨Z691,Z4950,Z691,Z691⟩,⟨Z1757,(R Z6014 u108 108),Z1757,Z1757⟩,⟨Z2576,(R Z7256 u92 92),Z2576,Z2576⟩,Z3675⟩⟩,⟨⟨⟨Z182,Z4196,Z182,Z182⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z5375,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨Z1956,(R Z6762 u116 116),Z1956,Z1956⟩,⟨(R u117 Z2863 117),(R (R Z7647 u92 92) u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4619 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z5586 u127 127),Z1288,Z1288⟩,⟨Z2207,Z6914,Z2207,Z2207⟩,(R u126 Z3204 126)⟩,⟨⟨Z555,Z4847,Z555,Z555⟩,⟨Z1553,Z5780,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z7091 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3521⟩,⟨⟨(R u7 Z722 7),Z5022,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1792,(R Z6162 u116 116),Z1792,Z1792⟩,⟨Z2629,Z7298,Z2629,Z2629⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5206,Z811,Z811⟩,⟨Z1824,(R (R Z6562 u92 92) u116 116),Z1824,Z1824⟩,⟨Z2671,(R Z7359 u92 92),Z2671,Z2671⟩⟩,⟨⟨Z270,Z4316,Z270,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),Z5410,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z6846 u92 92) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R (R Z7752 u92 92) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z472,Z4703,Z472,Z472⟩,⟨Z1378,Z5690,Z1378,Z1378⟩,⟨Z2246,Z6968,Z2246,Z2246⟩,Z3325⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4880,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u1 Z1666 1),Z5835,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z7136 u92 92),Z2454,Z2454⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z881,Z5283,Z881,Z881⟩,⟨Z1848,(R Z6710 u116 116),Z1848,Z1848⟩,⟨(R u117 Z2761 117),Z7509,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4485,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z5470,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R Z6879 u108 108) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7813 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z492,Z4749,Z492,Z492⟩,⟨(R (R Z1415 u20 20) u32 32),Z5735,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2262,(R Z6998 u92 92),Z2262,Z2262⟩,Z3390⟩,⟨⟨(R Z651 u79 79),(R Z4903 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1740,(R Z5862 u127 127),Z1740,Z1740⟩,⟨(R Z2530 u53 53),(R Z7213 u116 116),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z5324,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1911 117),(R Z6744 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2818 126),(R (R Z7593 u92 92) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4548,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5508 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6899 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨Z543,Z4804,Z543,Z543⟩,⟨(R Z1498 u125 125),Z5761,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),(R Z7051 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3471⟩,⟨⟨Z700,Z4964,Z700,Z700⟩,⟨Z1761,Z6054,Z1761,Z1761⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7268 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3691⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4247,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),Z5380,(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R Z1973 u104 104),Z6770,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2884,(R (R Z7690 u88 88) u92 92),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),Z4639,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5662 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2226,(R Z6922 u92 92),Z2226,Z2226⟩,(R u126 Z3208 126)⟩,⟨⟨Z562,(R Z4858 u127 127),Z562,Z562⟩,⟨(R Z1574 u32 32),(R Z5787 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2402,(R Z7107 u88 88),Z2402,Z2402⟩,Z3533⟩,⟨⟨Z759,Z5037,Z759,Z759⟩,⟨Z1797,Z6338,Z1797,Z1797⟩,⟨Z2651,(R Z7309 u88 88),Z2651,Z2651⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z5248,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R Z6622 u116 116),Z1828,Z1828⟩,⟨Z2678,Z7380,Z2678,Z2678⟩⟩,⟨⟨Z289,Z4340,Z289,Z289⟩,⟨Z1119,(R Z5417 u127 127),Z1119,Z1119⟩,⟨Z2041,(R Z6859 u108 108),Z2041,Z2041⟩,⟨(R u121 Z2951 121),(R (R (R Z7761 u92 92) u104 104) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z480,Z4724,Z480,Z480⟩,⟨Z1385,Z5695,Z1385,Z1385⟩,⟨Z2250,Z6979,Z2250,Z2250⟩,Z3352⟩,⟨⟨Z603,Z4884,Z603,Z603⟩,⟨(R u65 Z1694 65),Z5841,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,(R Z7148 u108 108),Z2463,Z2463⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),(R Z5297 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6721 u92 92),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7517 u88 88) u104 104),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4504,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5480 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6887,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z7827 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z509,Z4775,Z509,Z509⟩,⟨Z1461,Z5741,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z7003,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z657,Z4931,Z657,Z657⟩,⟨Z1746,(R Z5872 u127 127),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z7235,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R Z5339 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,Z6752,Z1925,Z1925⟩,⟨(R Z2849 u53 53),(R Z7630 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z342 7),Z4560,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),Z5549,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u108 108),Z6905,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3071⟩,⟨⟨Z547,Z4811,Z547,Z547⟩,⟨(R u126 Z1535 126),Z5769,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u125 125),Z7060,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3498⟩,⟨⟨Z704,Z4992,Z704,Z704⟩,⟨Z1765,(R Z6094 u116 116),Z1765,Z1765⟩,⟨(R Z2610 u116 116),(R Z7278 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4256,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),Z5388,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z6786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 Z2896 64),(R (R Z7696 u88 88) u92 92),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4645 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u92 92),Z5669,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2233,(R Z6928 u108 108),Z2233,Z2233⟩,(R u64 Z3221 64)⟩,⟨⟨Z566,Z4863,Z566,Z566⟩,⟨(R u96 Z1580 96),Z5800,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2413,(R Z7114 u108 108),Z2413,Z2413⟩,Z3547⟩,⟨⟨(R Z783 u32 32),Z5042,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1808,(R Z6434 u108 108),Z1808,Z1808⟩,⟨Z2657,Z7329,Z2657,Z2657⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27698 ok27698)
