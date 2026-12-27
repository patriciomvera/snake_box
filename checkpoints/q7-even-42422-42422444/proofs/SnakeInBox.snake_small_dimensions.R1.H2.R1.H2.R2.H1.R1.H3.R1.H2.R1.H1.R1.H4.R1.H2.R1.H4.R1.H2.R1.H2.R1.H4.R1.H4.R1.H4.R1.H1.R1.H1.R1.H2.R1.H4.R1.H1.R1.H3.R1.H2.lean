import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s31027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228217940) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 16107044908) (lf 15235080355) (lf 15235080355)) (node (lf 52232641470535) (lf 8634103164865969160278) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 882793493264105504) (lf 2023651) (lf 2023651))) (node (node (lf 684626317392527492) (lf 1035945571099918422) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681342992) (lf 136354743648356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 105785658228184424395685918) (lf 7453250292487068925960) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 130854232637520) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 981868287690801176) (lf 1812111379) (lf 1812111379)) (node (lf 15235342531) (lf 1080990361923141676) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 1044912086343876620) (lf 57731273252903) (lf 57731273252903)) (lf 3440961)) (node (node (lf 85232590831888008332066826) (lf 128649974349852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535388921869) (lf 8412679180088710447180) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 6493992586751244533782) (lf 7584194637) (lf 7584194637)) (lf 3285391))) (node (node (node (lf 1335429) (lf 16644104312) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 14630469696) (lf 15503515811) (lf 15503515811)) (node (lf 8120885333) (lf 8855464095949909688410) (lf 8120885333) (lf 8120885333)) (node (lf 16712130775) (lf 909828290939273254) (lf 16712130775) (lf 16712130775))) (node (node (lf 79174300680324) (lf 1117015862219309152) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819308695) (lf 125351036928044) (lf 12819308695) (lf 12819308695)) (node (lf 9371954918371161194702) (lf 666609716033650700) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211543) (lf 8560289158177139441734) (lf 3211543) (lf 3211543))) (node (node (lf 14295408787) (lf 9150539907251877609496) (lf 14295408787) (lf 14295408787)) (node (lf 15369609413) (lf 981901273039798330) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941383) (lf 7010456383720266088468) (lf 135805726941383) (lf 135805726941383)) (lf 3195211)) (node (node (lf 2214846491) (lf 1026932871938015260) (lf 2214846491) (lf 2214846491)) (node (lf 5436465223) (lf 9150611993433217990732) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 891813891356016662) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 125353654517818) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (node (lf 104576584825608357357961242) (lf 8855491123045232099428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007723) (lf 855785096081817648) (lf 1007723) (lf 1007723))) (node (node (lf 1433745) (lf 10200907800) (lf 1433745) (lf 1433745)) (node (lf 34638576115755) (lf 1053954470104891436) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843360) (lf 7453178237092054122508) (lf 1843360) (lf 1843360)) (lf 3293473)) (node (node (lf 14429642899) (lf 8634085116382599184408) (lf 14429642899) (lf 14429642899)) (node (lf 15503843527) (lf 1144040757645852730) (lf 15503843527) (lf 15503843527)) (node (lf 1621361844068098150) (lf 7010555462912068419604) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3277145)) (node (node (lf 14966579355) (lf 1053959967663112220) (lf 14966579355) (lf 14966579355)) (node (lf 12396644407632502292496) (lf 8265123246295321624660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773485263) (lf 8560199059796312801302) (lf 140203773485263) (lf 140203773485263)) (lf 83572212072472))) (node (node (node (lf 73735) (lf 963886874261880839) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (node (lf 6510321741) (lf 101166210785318) (lf 6510321741) (lf 6510321741)) (node (lf 140204243140798) (lf 1071953475720052784) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5435957261) (lf 954846689523761176) (lf 5435957261) (lf 5435957261)) (node (lf 35738356162593) (lf 1117010363385823276) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 8560054939110678544396) (lf 57731139018789) (lf 57731139018789)) (lf 3178801)) (node (node (lf 88520954929289) (lf 524316) (lf 88520954929289) (lf 88520954929289)) (node (lf 99739700883462732043010058) (lf 1008926169741606976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261412394) (lf 5903651740395191353366) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424613)) (node (node (lf 123705863954585) (lf 1035953265466703900) (lf 123705863954585) (lf 123705863954585)) (node (lf 8043744303020015894674) (lf 9150621005030519259220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510992432) (lf 828753601236353050) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 116557561364508)))) (node (node (node (node (lf 548869) (lf 15033524320) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 13690830906) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 122609976631447) (lf 8855473100950141190230) (lf 122609976631447) (lf 122609976631447)) (node (lf 991349) (lf 8560181050895361425440) (lf 991349) (lf 991349))) (node (node (lf 352267) (lf 1008926169741606919) (lf 352267) (lf 352267)) (node (lf 16107577518) (lf 136354877866086) (lf 16107577518) (lf 16107577518)) (node (lf 140202833862875) (lf 5534689831825006821388) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 891817185193279550) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 8043699234030272217112) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 1117021358502264876) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 5903633724897170210836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178821)) (node (node (lf 119857371897994) (lf 119852807700508) (lf 119857371897994) (lf 119857371897994)) (node (lf 59928820162573) (lf 8265123241897275113548) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 765694405394120726) (lf 7315497005) (lf 7315497005)) (lf 3408241))) (node (node (node (lf 1597575) (lf 17046683659) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 15704342592) (lf 58827831877675) (lf 58827831877675)) (node (lf 8120885273) (lf 8486529217773582450784) (lf 8120885273) (lf 8120885273)) (node (lf 2089207) (lf 1071957877524906022) (lf 2089207) (lf 2089207))) (node (node (lf 253969) (lf 1080992562758418538) (lf 253969) (lf 253969)) (node (lf 12819161239) (lf 112155286831148) (lf 12819161239) (lf 12819161239)) (node (lf 9371954918370892693662) (lf 6051207673089068548108) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326231)) (node (node (lf 14295408773) (lf 8412679151501408124952) (lf 14295408773) (lf 14295408773)) (node (lf 15369543813) (lf 1026938369496236090) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266394310) (lf 8559982885914686996500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457357)) (node (node (lf 2080595991) (lf 1144026463994478620) (lf 2080595991) (lf 2080595991)) (node (lf 6375989323) (lf 9371981929517390020684) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090855) (lf 1044936278686892054) (lf 132507192090855) (lf 132507192090855)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 136348770959418) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 126458065109076) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245001371) (lf 9372026978707803340900) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007709) (lf 7231979457584931782704) (lf 1007709) (lf 1007709))) (node (node (lf 1695883) (lf 116558433779736) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957843482) (lf 963886874261880876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181492323) (lf 6493974566855176880140) (lf 7181492323) (lf 7181492323)) (lf 3162407)) (node (node (lf 18143619768341) (lf 8634103130781108699160) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277897) (lf 1026932871938015296) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 855765298430066708) (lf 16175145191) (lf 16175145191)) (lf 3473755)) (node (node (lf 8191210140627843104918) (lf 1008926169741606940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1728595) (lf 8486511196778003169364) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 8560289131788860375062) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 918817896196046872))) (node (node (node (lf 1122439) (lf 1008922871206674443) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (node (lf 6241755165) (lf 12349038672) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 1044939579503476798) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 1035911484024389656) (lf 3288604689) (lf 3288604689)) (node (lf 1597507) (lf 1117012562409111596) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 8560081960708442816524) (lf 128108474425541) (lf 128108474425541)) (lf 3326257)) (node (node (lf 101715094446217) (lf 15033171996) (lf 101715094446217) (lf 101715094446217)) (node (lf 120410416455883) (lf 1053967664244621376) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 693636811356061718) (lf 131407411765419) (lf 131407411765419)) (lf 3457383)) (node (node (lf 123156108132504) (lf 1144040757645852700) (lf 123156108132504) (lf 123156108132504)) (node (lf 5704818709) (lf 9371999948313946046548) (lf 5704818709) (lf 5704818709)) (node (lf 16175186096) (lf 1044936278955327514) (lf 16175186096) (lf 16175186096)) (lf 131950724382748)))) (node (node (node (node (lf 286731) (lf 15435874315) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 15301640250) (lf 125355399856260) (lf 125355399856260)) (node (lf 135804116066455) (lf 9371999949413457674326) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 8560081973902582349860) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 1026940571136852058) (lf 1400971) (lf 1400971)) (node (lf 16107577488) (lf 139653681234026) (lf 16107577488) (lf 16107577488)) (node (lf 123710025162911) (lf 6124985642184786214924) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 999903577189777470) (lf 3293455) (lf 3293455))) (node (node (lf 945840594210685075) (lf 9150503878454858579992) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11953940565910645915652) (lf 116553870213178) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805726957799) (lf 7010438369321756573716) (lf 135805726957799) (lf 135805726957799)) (lf 3342661)) (node (node (lf 18143888236557) (lf 117653516058652) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713566560397) (lf 8855419052257054507084) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929871) (lf 7010555464011580047382) (lf 62129856929871) (lf 62129856929871)) (lf 3252619))) (node (node (node (lf 1335443) (lf 125353654517804) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8120967193) (lf 9371972933313251541088) (lf 8120967193) (lf 8120967193)) (node (lf 2039929) (lf 101166478917674) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 918817891967795224) (lf 385035) (lf 385035)) (node (lf 104465954029718) (lf 125351036977196) (lf 104465954029718) (lf 104465954029718)) (node (lf 6510338129) (lf 7010438364923710062604) (lf 6510338129) (lf 6510338129)) (lf 3293467)) (node (node (lf 84023517438318590189256710) (lf 9150548914451132366872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12027664488512300269574) (lf 1053962166686400570) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 7010483405318030360596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244369)) (node (node (lf 6375596055) (lf 1026937269984591900) (lf 6375596055) (lf 6375596055)) (node (lf 7449862223) (lf 8043744303011894837332) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 7453340372176197894166) (lf 140203907735783) (lf 140203907735783)) (lf 3359103))) (node (node (node (lf 11074084997) (lf 128652189450304) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 122060489179290) (lf 9372063008604333998182) (lf 122060489179290) (lf 122060489179290)) (node (lf 69826438225983) (lf 882802289357127728) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (node (lf 69823350956091) (lf 1080980466318344236) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 7453205258689818394636) (lf 15369789603) (lf 15369789603)) (lf 3309863)) (node (node (lf 2214797335) (lf 9150620972045170425880) (lf 2214797335) (lf 2214797335)) (node (lf 13289160840) (lf 1008922871206674496) (lf 13289160840) (lf 13289160840)) (node (lf 16712016101) (lf 891794095449096212) (lf 16712016101) (lf 16712016101)) (lf 3244383)) (node (node (lf 53328528777241) (lf 1117012562409111580) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698586323) (lf 9371954912317672259668) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 6493974574551758274586) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1035911486239457304))) (node (node (node (lf 1122313) (lf 1035944469373550599) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701911) (lf 6493884492663606050824) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 107764488208452) (lf 3178761) (lf 3178761))) (node (node (lf 10805715085) (lf 1143997876691894296) (lf 10805715085) (lf 10805715085)) (node (lf 5570617411) (lf 1117015860944044076) (lf 5570617411) (lf 5570617411)) (node (lf 127558718603460) (lf 909828289194442764) (lf 127558718603460) (lf 127558718603460)) (lf 3506491)) (node (node (lf 828750302635278484) (lf 16643981340) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 129207314800843) (lf 8043735291414593568844) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857655943338) (lf 7010483406417541988374) (lf 130857655943338) (lf 130857655943338)) (lf 3342697)) (node (node (lf 1335331) (lf 13690830892) (lf 1335331) (lf 1335331)) (node (lf 14295908500) (lf 8486484176279750525014) (lf 14295908500) (lf 14295908500)) (node (lf 1007735) (lf 7453250305681208459296) (lf 1007735) (lf 1007735)) (lf 475147)))) (node (node (node (node (lf 548899) (lf 16107044871) (lf 548899) (lf 548899)) (node (lf 1324114368157466630) (lf 17046683706) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1108003719927611542) (lf 8634085152666482901082) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800663) (lf 828759099599880230) (lf 8523800663) (lf 8523800663))) (node (node (lf 80999653353768227677749252) (lf 1117012563684425818) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491669) (lf 112155286781996) (lf 12416491669) (lf 12416491669)) (node (lf 122610245099679) (lf 7010429357724455305228) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 8560199086184591867974) (lf 3227925) (lf 3227925))) (node (node (lf 83418980732527781374738436) (lf 8412670144302153367576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15369543875) (lf 1026932871938015290) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 8559964871516177481748) (lf 128108608413863) (lf 128108608413863)) (lf 3260743)) (node (node (lf 10478164982626875818004) (lf 954875276826345500) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 112713499443340) (lf 9150593979034708475980) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438324327) (lf 8560081966206000955414) (lf 69826438324327) (lf 69826438324327)) (lf 3449251))) (node (node (node (lf 1089541) (lf 136348770959404) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 126457528238156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1549304248956256280) (lf 9150666047623862812768) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16712122552) (lf 8560181056392919564330) (lf 16712122552) (lf 16712122552))) (node (node (lf 81605370723245044590002182) (lf 1008889885857382424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135252682260630) (lf 963882476215304236) (lf 135252682260630) (lf 135252682260630)) (node (lf 1843422) (lf 6272586616372495335436) (lf 1843422) (lf 1843422)) (lf 3178785)) (node (node (lf 10268893331) (lf 9150566928849641881624) (lf 10268893331) (lf 10268893331)) (node (lf 98531217821735768159698950) (lf 1035953265466703930) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 8191075026037589147668) (lf 66527500755045) (lf 66527500755045)) (lf 3391829)) (node (node (lf 12819112095) (lf 1144030862041055260) (lf 12819112095) (lf 12819112095)) (node (lf 14966972615) (lf 8634040113371674230868) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 8781505945485701529622) (lf 140203907735727) (lf 140203907735727)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 1026932874555457612) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (node (lf 6241869909) (lf 666609718516678668) (lf 6241869909) (lf 6241869909)) (node (lf 140204310388959) (lf 8781541988576371720240) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1187857) (lf 136349643374616) (lf 1187857) (lf 1187857)) (node (lf 11732696719070832476190) (lf 1008923970718318636) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772442819) (lf 6494019602851450667020) (lf 15772442819) (lf 15772442819)) (lf 3244331)) (node (node (lf 1677893641) (lf 9371999915328597213208) (lf 1677893641) (lf 1677893641)) (node (lf 15570862216) (lf 1117009263874179136) (lf 15570862216) (lf 15570862216)) (node (lf 61030076604459) (lf 999880487445594132) (lf 61030076604459) (lf 61030076604459)) (lf 3342687)) (node (node (lf 87045020344130017658339344) (lf 1053965465221333020) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14430134467) (lf 9150611997831264501844) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913457) (lf 7453205266386399789082) (lf 62129856913457) (lf 62129856913457)) (lf 9328492572))) (node (node (node (lf 1188963496369373188) (lf 1117009265149542484) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (node (lf 69825364418591) (lf 6272631650169745866760) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293449) (lf 111063023091786) (lf 3293449) (lf 3293449))) (node (node (lf 11879587985) (lf 1116976278525132824) (lf 11879587985) (lf 11879587985)) (node (lf 14161584323) (lf 1080989262411497516) (lf 14161584323) (lf 14161584323)) (node (lf 127558718357668) (lf 8560145011103226118156) (lf 127558718357668) (lf 127558718357668)) (lf 3277119)) (node (node (lf 1269787) (lf 112155286667292) (lf 1269787) (lf 1269787)) (node (lf 8634058123378647646346) (lf 8855392030659290234956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742821) (lf 720658409120333846) (lf 7315742821) (lf 7315742821)) (lf 3457387)) (node (node (lf 11208532131) (lf 15033172012) (lf 11208532131) (lf 11208532131)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 1007715) (lf 101165807829024) (lf 1007715) (lf 1007715)) (lf 524299))))) (node (node (node (node (node (lf 90117) (lf 14362402902) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 16643981356) (lf 15235113123) (lf 15235113123)) (node (lf 65427317907527) (lf 8855464093750886432854) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023635) (lf 8191237162221244547104) (lf 2023635) (lf 2023635))) (node (node (lf 1138699) (lf 1053959969877868630) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126800) (lf 139653278580836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 105785658223678075989245982) (lf 891813890416492552) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 1044957171689521246) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1008889885857677336) (lf 1812127763) (lf 1812127763)) (node (lf 14161633475) (lf 1117019159478976556) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 1071933684510752780) (lf 65428391780423) (lf 65428391780423)) (lf 3506497)) (node (node (lf 85232590957989897410068490) (lf 131948911886364) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 42336231399437) (lf 8634040108973627719756) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 828753600967917590) (lf 7584194605) (lf 7584194605)) (lf 3309935))) (node (node (node (lf 1597573) (lf 16643981323) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 15033172032) (lf 15503581351) (lf 15503581351)) (node (lf 5839167513) (lf 9150612001129799385178) (lf 5839167513) (lf 5839167513)) (node (lf 2040055) (lf 101166210482214) (lf 2040055) (lf 2040055))) (node (node (lf 918813498284261508) (lf 1053967666459263076) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416508055) (lf 128649974464556) (lf 12416508055) (lf 12416508055)) (node (lf 8265145767599913156766) (lf 8191020978444014092300) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227927) (lf 8781695123058330501190) (lf 3227927) (lf 3227927))) (node (node (lf 10268876933) (lf 9371900836136794882072) (lf 10268876933) (lf 10268876933)) (node (lf 13758931077) (lf 1035944469373550650) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941351) (lf 7305604288900155785236) (lf 135805726941351) (lf 135805726941351)) (lf 3244363)) (node (node (lf 2214846487) (lf 1053954470104891420) (lf 2214846487) (lf 2214846487)) (node (lf 6376005711) (lf 9371972922318135263308) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 909828289865531414) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 126452897726522) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 104576584816600607743361050) (lf 9150639028225121796196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 891813893100847152) (lf 1007707) (lf 1007707))) (node (node (lf 1695889) (lf 10201022488) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 1080976068271767596) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 693631313797922828) (lf 1859683) (lf 1859683)) (lf 3326241)) (node (node (lf 14429708439) (lf 8855446045267516456984) (lf 14429708439) (lf 14429708439)) (node (lf 15503909063) (lf 1144042956669141050) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404901) (lf 8560081965106489327636) (lf 132506789404901) (lf 132506789404901)) (lf 3342681)) (node (node (lf 12819095703) (lf 1080981565829988380) (lf 12819095703) (lf 12819095703)) (node (lf 12396716465226540220432) (lf 8634058127770183745620) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203773485231) (lf 999881586957221910) (lf 140203773485231) (lf 140203773485231)) (lf 10201653272))) (node (node (node (lf 188423) (lf 963886874261880843) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (node (lf 6510321693) (lf 101166210834470) (lf 6510321693) (lf 6510321693)) (node (lf 140203706269886) (lf 882809992917844030) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214731785) (lf 963853888912719896) (lf 2214731785) (lf 2214731785)) (node (lf 175926223028272) (lf 1144031961552699436) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280644) (lf 7231916387398939181068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211569)) (node (node (lf 101715631349911) (lf 13690830876) (lf 101715631349911) (lf 101715631349911)) (node (lf 99740291179273090748661770) (lf 1026943867054456896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288167125515646877738) (lf 6493947550754970746902) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457381)) (node (node (lf 123705863905425) (lf 1053967664244621340) (lf 123705863905425) (lf 123705863905425)) (node (lf 1744981) (lf 9371981933915436531796) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 6494019610548032061466) (lf 132507192074417) (lf 132507192074417)) (lf 119856096296988)))) (node (node (node (node (lf 155655) (lf 15301927012) (lf 155655) (lf 155655)) (node (lf 1315106069256880132) (lf 14227767354) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804653068487) (lf 9150621006130030886998) (lf 135804653068487) (lf 135804653068487)) (node (lf 958565) (lf 909815091028377632) (lf 958565) (lf 958565))) (node (node (lf 614411) (lf 1008926169741606923) (lf 614411) (lf 614411)) (node (lf 131953275027600) (lf 139653412798566) (lf 131953275027600) (lf 131953275027600)) (node (lf 123710025195679) (lf 5682263784414951669772) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 8560181067388035842110) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 8265060162915189489688) (lf 10403111059) (lf 10403111059)) (node (lf 55531042086981) (lf 1144042956669141036) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 6272568606372032331796) (lf 131407277777123) (lf 131407277777123)) (lf 3195205)) (node (node (lf 119857170497674) (lf 123151745237020) (lf 119857170497674) (lf 119857170497674)) (node (lf 100344827939109294114947140) (lf 8412697194487219961932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 8560054944608236683286) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 1204363) (lf 17046790270) (lf 1204363) (lf 1204363)) (node (lf 58827831861283) (lf 16107044928) (lf 58827831861283) (lf 58827831861283)) (node (lf 8120967253) (lf 8634103170363527299168) (lf 8120967253) (lf 8120967253)) (node (lf 16577781975) (lf 828759099868315690) (lf 16577781975) (lf 16577781975))) (node (node (lf 385041) (lf 1117021359777448042) (lf 385041) (lf 385041)) (node (lf 16577454247) (lf 116553870213164) (lf 16577454247) (lf 16577454247)) (node (lf 9371950412022486253726) (lf 6272568601973985820684) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162395)) (node (node (lf 954846693886673028) (lf 8486466127796380549144) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377247941) (lf 1080981565829988410) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 6272613642368306118676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490125)) (node (node (lf 4228112411) (lf 963886874261880860) (lf 4228112411) (lf 4228112411)) (node (lf 7449731147) (lf 8855491109851092566092) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735787) (lf 1071957876451164182) (lf 140203907735787) (lf 140203907735787)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 139647305891898) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 128657088397396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120410684874907) (lf 9150639029324633423974) (lf 120410684874907) (lf 120410684874907)) (node (lf 893021) (lf 7305766433879904206896) (lf 893021) (lf 893021))) (node (node (lf 1302663) (lf 117657945423896) (lf 1302663) (lf 1302663)) (node (lf 11585104749883086422042) (lf 1008922871206674476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (lf 3211559)) (node (node (lf 13745439023113) (lf 8855464059666025971736) (lf 13745439023113) (lf 13745439023113)) (node (lf 15637995657) (lf 1117004865827602496) (lf 15637995657) (lf 15637995657)) (node (lf 16712016103) (lf 8560145015501272629268) (lf 16712016103) (lf 16712016103)) (lf 3490139)) (node (node (lf 1318945) (lf 1026940568519524380) (lf 1318945) (lf 1318945)) (node (lf 6107603027) (lf 8634085149367948017748) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762366017710) (lf 8781650060673777647638) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 954846693215076376))) (node (node (node (lf 1237127) (lf 1008922874092453972) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 1071961177267748926) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 1053925882802307096) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 1026943867054456876) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 8781442889593360089100) (lf 128108474425509) (lf 128108474425509)) (lf 3359035)) (node (node (lf 101715631349897) (lf 15301640220) (lf 101715631349897) (lf 101715631349897)) (node (lf 120410282221763) (lf 1080989262411497536) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 8559982887014198624278) (lf 129207851638955) (lf 129207851638955)) (lf 3178857)) (node (node (lf 123156108132496) (lf 1117021358502264860) (lf 123156108132496) (lf 123156108132496)) (node (lf 102762974726246480931749908) (lf 9150666041026793046100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175136944) (lf 8560181047596826542106) (lf 16175136944) (lf 16175136944)) (lf 136348770959388)))) (node (node (node (node (lf 548875) (lf 15436177510) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 15435874362) (lf 1368103) (lf 1368103)) (node (lf 1108007568553951430) (lf 9150666042126304673878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147495) (lf 101166076264484) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 1035947770391609434) (lf 1663115) (lf 1663115)) (node (lf 3959840803) (lf 136355548954736) (lf 3959840803) (lf 3959840803)) (node (lf 140202833862863) (lf 6272559594774731063308) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 8781541999571487998020) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 9371864807339775852568) (lf 1220629) (lf 1220629)) (node (lf 11953940565911115702276) (lf 117653516058682) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407277777095) (lf 7453160227091591118868) (lf 131407277777095) (lf 131407277777095)) (lf 3162439)) (node (node (lf 15944730714125) (lf 119852807749660) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758972100) (lf 9150566957436944203852) (lf 13758972100) (lf 13758972100)) (node (lf 69826572574823) (lf 7453277321781414592534) (lf 69826572574823) (lf 69826572574823)) (lf 3375481))) (node (node (node (lf 1597587) (lf 128652189450284) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 119860458373196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1549291054145634328) (lf 8855473106447699329120) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1693419988264583272) (lf 1044936280029069354) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385055) (lf 954846689523630104) (lf 385055) (lf 385055)) (node (lf 135252682408102) (lf 128649974513708) (lf 135252682408102) (lf 135252682408102)) (node (lf 6510338081) (lf 675616915288408076) (lf 6510338081) (lf 6510338081)) (lf 3326235)) (node (node (lf 10256777027746147745798) (lf 9371909843336049639448) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12027736546106338197510) (lf 1080983764853276730) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 7305631310497920057364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260753)) (node (node (lf 6375858207) (lf 1035944469373550620) (lf 6375858207) (lf 6375858207)) (node (lf 13893198023) (lf 8265105231896812109908) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 855766397941694486) (lf 132507192058063) (lf 132507192058063)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 954875280517398604) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 119861129461846) (lf 3288719403) (lf 3288719403)) (node (lf 120410617757850) (lf 9150666053121420951658) (lf 120410617757850) (lf 120410617757850)) (node (lf 14093884496544902529118) (lf 8781532981377116962864) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (node (lf 69823350956063) (lf 1117009263874179116) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772475619) (lf 720652911562194956) (lf 15772475619) (lf 15772475619)) (lf 3326247)) (node (node (lf 1677910025) (lf 9371981900930087698456) (lf 1677910025) (lf 1677910025)) (node (lf 127556637982856) (lf 1035944469373550656) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712081641) (lf 8560181044298291658772) (lf 16712081641) (lf 16712081641)) (lf 3277151)) (node (node (lf 35736342732817) (lf 1144034160575987740) (lf 35736342732817) (lf 35736342732817)) (node (lf 14295916739) (lf 8486529211176512684116) (lf 14295916739) (lf 14295916739)) (node (lf 9372022478413690945710) (lf 828750302701420570) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1035911486507892760))) (node (node (node (lf 9739988966106397196292) (lf 1053958868151468039) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 128657893703776) (lf 16040452267) (lf 16040452267)) (node (lf 53332690001951) (lf 828743704423596040) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 108863999836230) (lf 3211529) (lf 3211529))) (node (node (lf 11879456909) (lf 954846689523875864) (lf 11879456909) (lf 11879456909)) (node (lf 6644359235) (lf 1144037459110920236) (lf 6644359235) (lf 6644359235)) (node (lf 127558718603428) (lf 101164465651724) (lf 127558718603428) (lf 127558718603428)) (lf 3522875)) (node (node (lf 828746454143238280) (lf 17046683676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8043708269824413548682) (lf 8265096220299510841420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 7231844335302459260950) (lf 129207784521898) (lf 129207784521898)) (lf 3359083)) (node (node (lf 2617548835) (lf 14227767340) (lf 2617548835) (lf 2617548835)) (node (lf 117112082825364) (lf 8634058128869695373398) (lf 117112082825364) (lf 117112082825364)) (node (lf 974947) (lf 765699902952259616) (lf 974947) (lf 974947)) (lf 1138746)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107233392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368627269638) (lf 13690830912) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1108007568553853078) (lf 8855446081551400173658) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798679) (lf 855785095410728998) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 1026943869671735392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351829) (lf 116553870164012) (lf 1351829) (lf 1351829)) (node (lf 140202699612367) (lf 7231790286609372577804) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277077) (lf 8781560015069509140550) (lf 3277077) (lf 3277077))) (node (node (lf 10182981044251920580612) (lf 8486457120597125791768) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111747289283) (lf 1053954470104891450) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 8781325800401094754324) (lf 131407143526599) (lf 131407143526599)) (lf 3293511)) (node (node (lf 10478164980977407000588) (lf 963882476215304220) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13758922892) (lf 8486529206778466173004) (lf 13758922892) (lf 13758922892)) (node (lf 61030076833839) (lf 8781442895090918227990) (lf 61030076833839) (lf 61030076833839)) (lf 3473785))) (node (node (node (lf 872488965) (lf 9328656442) (lf 872488965) (lf 872488965)) (node (lf 128654538793098) (lf 131955086458956) (lf 128654538793098) (lf 128654538793098)) (node (lf 1794139) (lf 9372026976508780085344) (lf 1794139) (lf 1794139)) (node (lf 136905708339384) (lf 8781541985277836836906) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1187979) (lf 1026904284635299864) (lf 1187979) (lf 1187979)) (node (lf 1515673) (lf 981896874993221676) (lf 1515673) (lf 1515673)) (node (lf 15101313184) (lf 828747003226963980) (lf 15101313184) (lf 15101313184)) (lf 3211553)) (node (node (lf 118207768879251) (lf 9371927857734559154200) (lf 118207768879251) (lf 118207768879251)) (node (lf 14430036163) (lf 1080989262411497530) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642343) (lf 8560009907512451268628) (lf 66528037642343) (lf 66528037642343)) (lf 3490133)) (node (node (lf 14966595743) (lf 981902372551442460) (lf 14966595743) (lf 14966595743)) (node (lf 16040714439) (lf 8855401042256591503444) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 882787995705966614) (lf 140203773485287) (lf 140203773485287)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 1053954472319729740) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (node (lf 6241869901) (lf 666609718919331852) (lf 6241869901) (lf 6241869901)) (node (lf 140203773386943) (lf 8560199074089963962416) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1140957193) (lf 139648178307096) (lf 1140957193) (lf 1140957193)) (node (lf 17114325167) (lf 1026938369496236076) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 828755799320117260) (lf 15772442787) (lf 15772442787)) (lf 3309867)) (node (node (lf 2214797321) (lf 9150666008041444212760) (lf 2214797321) (lf 2214797321)) (node (lf 1663051) (lf 981902372551442496) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 1044916484390387732) (lf 58830516477995) (lf 58830516477995)) (lf 3514795)) (node (node (lf 87046200935750735069642768) (lf 1080987063388209180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430134419) (lf 9371972926716181774420) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 720660608143589402) (lf 62129856716849) (lf 62129856716849)) (lf 9328607260))) (node (node (node (lf 1188963496839159814) (lf 1008923970718318603) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (node (lf 105785658228184424664186958) (lf 6493992579054663139336) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326217) (lf 1044946176573243466) (lf 3326217) (lf 3326217))) (node (node (lf 792721505079361672) (lf 918817891968090136) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 15235326147) (lf 1117018059967332396) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7453367388276404027404) (lf 1892455) (lf 1892455)) (lf 3309887)) (node (node (lf 50031738724379) (lf 119852807585820) (lf 50031738724379) (lf 50031738724379)) (node (lf 8634058124478159274122) (lf 9150539935839179931724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742797) (lf 8191075027137100775446) (lf 7315742797) (lf 7315742797)) (lf 3162479)) (node (node (lf 11476967587) (lf 15301640236) (lf 11476967587) (lf 11476967587)) (node (lf 6376054855) (lf 9150593984532266614870) (lf 6376054855) (lf 6376054855)) (node (lf 811091) (lf 1044936279357980704) (lf 811091) (lf 811091)) (lf 1138752))))) (node (node (node (node (node (lf 155653) (lf 14630871130) (lf 155653) (lf 155653)) (node (lf 1017906985415508131) (lf 17046683692) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 52232641372183) (lf 9150611998930776129622) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 7453376406470775062560) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 1117010364661170262) (lf 106507) (lf 106507)) (node (lf 11216124835161333678096) (lf 128658296356966) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123710025195735) (lf 101164197216264) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293453) (lf 1071984267011932264) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 1026904284635594776) (lf 10134659219) (lf 10134659219)) (node (lf 15235375299) (lf 1144040757645852716) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 8781695091172493295628) (lf 61029808136231) (lf 61029808136231)) (lf 3522881)) (node (node (lf 86871821664394) (lf 136347495268380) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535388872717) (lf 8855401037858544992332) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 6494019608349008805910) (lf 7315693645) (lf 7315693645)) (lf 3342703))) (node (node (node (lf 1204359) (lf 16644137080) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 15301640256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8120967255) (lf 9371999951612480929882) (lf 8120967255) (lf 8120967255)) (node (lf 17114783975) (lf 999900283486847014) (lf 17114783975) (lf 17114783975))) (node (node (lf 112159850864778) (lf 1144040758250029158) (lf 112159850864778) (lf 112159850864778)) (node (lf 16577405095) (lf 136347495383084) (lf 16577405095) (lf 16577405095)) (node (lf 9371954918371161194654) (lf 8559955859918876213260) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277079) (lf 1044946171204337738) (lf 3277079) (lf 3277079))) (node (node (lf 117108257235077) (lf 8043744270026546003992) (lf 117108257235077) (lf 117108257235077)) (node (lf 15369674949) (lf 1117009263874179130) (lf 15369674949) (lf 15369674949)) (node (lf 131407143297191) (lf 7453178241490100633620) (lf 131407143297191) (lf 131407143297191)) (lf 3342667)) (node (node (lf 4228128799) (lf 1080976068271767580) (lf 4228128799) (lf 4228128799)) (node (lf 7449747535) (lf 8855473095452583051340) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 101165136740374) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 128652189450298) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245066955) (lf 9371999957110039068772) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007675) (lf 101166881570864) (lf 1007675) (lf 1007675))) (node (node (lf 1302667) (lf 10201071640) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957909034) (lf 1117004865827602476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913040483) (lf 8559982881516640485388) (lf 6913040483) (lf 6913040483)) (lf 3195173)) (node (node (lf 7895918115861830975622) (lf 9150593950447406153752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8486466157489704943750) (lf 1144050653250650170) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 855785094202769428) (lf 136904835916005) (lf 136904835916005)) (lf 3359067)) (node (node (lf 14966579351) (lf 1117010363385823260) (lf 14966579351) (lf 14966579351)) (node (lf 12396716473473078771728) (lf 9150566961834990714964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773452495) (lf 1044917583902015510) (lf 140203773452495) (lf 140203773452495)) (lf 10201686040))) (node (node (node (lf 319495) (lf 963886877818667092) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (node (lf 6241820749) (lf 1044931878828441648) (lf 6241820749) (lf 6241820749)) (node (lf 1148553160883421374) (lf 891817192172601406) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3288473609) (lf 1008889885857513496) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028256) (lf 1008926169741606956) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280612) (lf 7305703363693911605260) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244337)) (node (node (lf 101715094462601) (lf 14227767324) (lf 101715094462601) (lf 101715094462601)) (node (lf 99740291233317385788735498) (lf 1117015860944044096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 828747003898052630) (lf 131407411962059) (lf 131407411962059)) (lf 3506533)) (node (node (lf 88521290481808) (lf 1080989262411497500) (lf 88521290481808) (lf 88521290481808)) (node (lf 6241820741) (lf 8855491114249139077204) (lf 6241820741) (lf 6241820741)) (node (lf 16175186152) (lf 7453250302382673575962) (lf 16175186152) (lf 16175186152)) (lf 125353654517788)))) (node (node (node (node (lf 548871) (lf 15301959780) (lf 548871) (lf 548871)) (node (lf 15369281699) (lf 14362001466) (lf 15369281699) (lf 15369281699)) (node (lf 122609976533143) (lf 9371981935014948159574) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 828753601907441700) (lf 958549) (lf 958549))) (node (node (lf 1155211) (lf 1008926172627337306) (lf 1155211) (lf 1155211)) (node (lf 131953275027600) (lf 131957099724906) (lf 131953275027600) (lf 131953275027600)) (node (lf 123710025162959) (lf 5903624713299868942348) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244303) (lf 8781541996272953114686) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 8412634115505134338072) (lf 14161207443) (lf 14161207443)) (node (lf 11953868503918561476612) (lf 1117024657037197356) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108608643271) (lf 6493929535256949604372) (lf 128108608643271) (lf 128108608643271)) (lf 3227973)) (node (node (lf 981871590588432522) (lf 128649974464540) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 100344827939107644646129676) (lf 8486484170782192386124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929895) (lf 8781415873493153955862) (lf 62129856929895) (lf 62129856929895)) (lf 3482023))) (node (node (node (lf 1335435) (lf 9328656428) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 16643981376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510256153) (lf 8855464099248444571744) (lf 6510256153) (lf 6510256153)) (node (lf 2023655) (lf 8560081977201117233194) (lf 2023655) (lf 2023655))) (node (node (lf 647185) (lf 10200776728) (lf 647185) (lf 647185)) (node (lf 16577454231) (lf 119852807749676) (lf 16577454231) (lf 16577454231)) (node (lf 1843297) (lf 6493929530858903093260) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 1237015) (lf 8634040080386325397528) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 1008926169741606970) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8781695141208057757862) (lf 6493974571253223391252) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178833)) (node (node (lf 6375596059) (lf 981901273039798300) (lf 6375596059) (lf 6375596059)) (node (lf 6375989319) (lf 9150639015030982262860) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090831) (lf 7231979443291280621590) (lf 132507192090831) (lf 132507192090831)) (lf 3506557))) (node (node (node (lf 9463472261) (lf 112159514787904) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 131955623329876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122060489244874) (lf 9371999958209550696550) (lf 122060489244874) (lf 122060489244874)) (node (lf 1711434936395595868) (lf 8560145030894435418160) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1433735) (lf 119856968712216) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 1026937269984591916) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 7010483400919983849484) (lf 15772459235) (lf 15772459235)) (lf 3227943)) (node (node (lf 1677910037) (lf 9150611964845915668504) (lf 1677910037) (lf 1677910037)) (node (lf 15637979273) (lf 963886874261880896) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803301) (lf 8781505944386189901844) (lf 136905372803301) (lf 136905372803301)) (lf 3539291)) (node (node (lf 35736342749213) (lf 1053962166686400540) (lf 35736342749213) (lf 35736342749213)) (node (lf 6107619411) (lf 8855446078252865290324) (lf 6107619411) (lf 6107619411)) (node (lf 8855513644349823500462) (lf 8781695096670051434518) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 981868290979348504))) (node (node (node (lf 1368199) (lf 1026937269984591879) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 139652607492186) (lf 16040468655) (lf 16040468655)) (node (lf 53332690034775) (lf 6051162634893771505672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 1080947480969183256) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 1035951066443415596) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 882806691430170636) (lf 125909316706469) (lf 125909316706469)) (lf 3391803)) (node (node (lf 6789122479188201341064) (lf 15435874332) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129206375243971) (lf 1144039658134208576) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139978) (lf 6493974572352735019030) (lf 130857656139978) (lf 130857656139978)) (lf 3228009)) (node (node (lf 1008894837821472912) (lf 475180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117112149942421) (lf 8265123247394833252438) (lf 117112149942421) (lf 117112149942421)) (node (lf 958563) (lf 828753601639006240) (lf 958563) (lf 958563)) (lf 1105964)))) (node (node (node (node (lf 286739) (lf 15704580202) (lf 286739) (lf 286739)) (node (lf 1324083581831888902) (lf 16107044922) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 999917328870719638) (lf 9372026971011221946454) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 1044936279626416164) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 1053962168901124186) (lf 1155085) (lf 1155085)) (node (lf 1515685) (lf 139654083887216) (lf 1515685) (lf 1515685)) (node (lf 140202833862815) (lf 6493920523659648335884) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 999906875724660804) (lf 3178773) (lf 3178773))) (node (node (lf 46731190542357) (lf 7896161310237346398232) (lf 46731190542357) (lf 46731190542357)) (node (lf 13758931139) (lf 119852807749690) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 675621313334919188) (lf 131407277777063) (lf 131407277777063)) (lf 3211591)) (node (node (lf 18143888187405) (lf 125351036977180) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713499443340) (lf 8412724216084984234060) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856897071) (lf 792716003158392854) (lf 62129856897071) (lf 62129856897071)) (lf 3408249))) (node (node (node (lf 1597603) (lf 131948911886343) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 123158993305676) (lf 129204361715875) (lf 129204361715875)) (node (lf 1549304248285167640) (lf 9150621011627589025888) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16712122600) (lf 7305766430581369323562) (lf 16712122600) (lf 16712122600))) (node (node (lf 647199) (lf 963853888912588824) (lf 647199) (lf 647199)) (node (lf 135252682408086) (lf 136347495432236) (lf 135252682408086) (lf 135252682408086)) (node (lf 53332689952801) (lf 8559964867118130970636) (lf 53332689952801) (lf 53332689952801)) (lf 3490077)) (node (node (lf 10256777031044749778950) (lf 8265123213309972791320) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12027736550504384708614) (lf 1117012562409111610) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 7453205263087864905748) (lf 1908841) (lf 1908841)) (lf 3293521)) (node (node (lf 10805829787) (lf 1053958868151468060) (lf 10805829787) (lf 10805829787)) (node (lf 14966972619) (lf 8412679184486756958292) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 8191210135125922136086) (lf 132507192058031) (lf 132507192058031)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 981896878281670732) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 123159664394326) (lf 3288719399) (lf 3288719399)) (node (lf 999919527894007962) (lf 9372063010803357253738) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 14093884496544902529086) (lf 891809488611885104) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695919) (lf 128653061865496) (lf 1695919) (lf 1695919)) (node (lf 11732417495893935505438) (lf 1144030862041055276) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 8560027917512914272268) (lf 15504007363) (lf 15504007363)) (lf 3162411)) (node (node (lf 18143619751945) (lf 8855491081263790243864) (lf 18143619751945) (lf 18143619751945)) (node (lf 127556637982856) (lf 1053958868151468096) (lf 127556637982856) (lf 127556637982856)) (node (lf 1117024664621465828) (lf 8781541973183208931348) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293535)) (node (node (lf 53330676293661) (lf 1026943867054456860) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295916691) (lf 8634103163766457532500) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 7010483408616565243930) (lf 1974385) (lf 1974385)) (lf 1053925885017407512))) (node (node (node (lf 9739988966106397196292) (lf 1053958868151468043) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701855) (lf 6493929528659879837704) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227913) (lf 1044943977549987910) (lf 3227913) (lf 3227913))) (node (node (lf 10805715081) (lf 963853888912834584) (lf 10805715081) (lf 10805715081)) (node (lf 13356277955) (lf 1035953265466703916) (lf 13356277955) (lf 13356277955)) (node (lf 1044961022799544484) (lf 1044936278015803404) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3162431)) (node (node (lf 828750302635278472) (lf 3892674588) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8634004080183119200394) (lf 8412670172889455689804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 7305631311597431685142) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391851)) (node (node (lf 2885984291) (lf 14362001452) (lf 2885984291) (lf 2885984291)) (node (lf 117112082825364) (lf 8855419057754612645974) (lf 117112082825364) (lf 117112082825364)) (node (lf 974931) (lf 792721500716531744) (lf 974931) (lf 974931)) (lf 524295)))) (node (node (node (node (lf 1138821) (lf 16107044875) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 14227767360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798001593970114710) (lf 9150593986731289870426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114800375) (lf 882806693175001126) (lf 17114800375) (lf 17114800375))) (node (node (lf 81000834017446539126980612) (lf 1053965467436007520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12349374612) (lf 117653516009516) (lf 12349374612) (lf 12349374612)) (node (lf 140202699579599) (lf 7305577262904345001996) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326229) (lf 1044943972181082182) (lf 3326229) (lf 3326229))) (node (node (lf 10268876947) (lf 8634031073187070640152) (lf 10268876947) (lf 10268876947)) (node (lf 125908377182403) (lf 1144026463994478650) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 6272586620770541846548) (lf 131407143526567) (lf 131407143526567)) (lf 3342663)) (node (node (lf 10478164982626875768844) (lf 981896874993221660) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1695823) (lf 8634103159368411021388) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 855785094336987158) (lf 69826438324303) (lf 69826438324303)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 112159514787898) (lf 1409359877) (lf 1409359877)) (node (lf 128654337392778) (lf 136353133035596) (lf 128654337392778) (lf 128654337392778)) (node (lf 52232909840411) (lf 9150621013826612281444) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712007864) (lf 8560199070791429079082) (lf 16712007864) (lf 16712007864))) (node (node (lf 1187975) (lf 1053925882802176024) (lf 1187975) (lf 1187975)) (node (lf 2039993) (lf 1008918473160097836) (lf 2039993) (lf 2039993)) (node (lf 15101313184) (lf 7010456379322219577356) (lf 15101313184) (lf 15101313184)) (lf 3244321)) (node (node (lf 10671562903) (lf 8412724187497681911832) (lf 10671562903) (lf 10671562903)) (node (lf 15503777987) (lf 1117018059967332410) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 828753600833699860) (lf 66528037642341) (lf 66528037642341)) (lf 3178841)) (node (node (lf 10671579287) (lf 1008923970718318620) (lf 10671579287) (lf 10671579287)) (node (lf 16040845519) (lf 9150548947436481200212) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 8191246163922941165590) (lf 131407411994831) (lf 131407411994831)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 1080976070084001868) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 136353804124246) (lf 4228243499) (lf 4228243499)) (node (lf 6241869853) (lf 1044912087619141644) (lf 6241869853) (lf 6241869853)) (node (lf 140204243271902) (lf 8781560002974881234992) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214731789) (lf 83567179038744) (lf 2214731789) (lf 2214731789)) (node (lf 17114325151) (lf 1053959967663112236) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 7305676342096147333132) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391789)) (node (node (lf 88520954929301) (lf 9372026936926361485336) (lf 88520954929301) (lf 88520954929301)) (node (lf 58829040083011) (lf 1053959967663112256) (lf 58829040083011) (lf 58829040083011)) (node (lf 109412288176133265261609034) (lf 1071938082557263892) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375461)) (node (node (lf 87046201075363972919820304) (lf 1117015860944044060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14698569923) (lf 8634112170965712289876) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 8191075029336124031002) (lf 62129454063665) (lf 62129454063665)) (lf 9328656412))) (node (node (node (lf 10268778629) (lf 1008923973604081750) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446959) (lf 128658162139236) (lf 62126769446959) (lf 62126769446959)) (node (lf 105784551419033653416149022) (lf 828753600028393480) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 122058139484240) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 954846689523925016) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 1144039658134208556) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7453376395475658784780) (lf 61029942616135) (lf 61029942616135)) (lf 3350935)) (node (node (lf 50031738740763) (lf 123151745122332) (lf 50031738740763) (lf 50031738740763)) (node (lf 1679437) (lf 9371900864724097204300) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 8781370837496880168982) (lf 7315742765) (lf 7315742765)) (lf 3244399)) (node (node (lf 15235063971) (lf 15435874348) (lf 15235063971) (lf 15235063971)) (node (lf 6376054807) (lf 9371954913417183887446) (lf 6376054807) (lf 6376054807)) (node (lf 679987) (lf 855771895499833376) (lf 679987) (lf 679987)) (lf 13691347020))))) (node (node (node (node (node (lf 286725) (lf 15033171975) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 524346) (lf 1351717) (lf 1351717)) (node (lf 122609976631495) (lf 9371972927815693402198) (lf 122609976631495) (lf 122609976631495)) (node (lf 16510632146) (lf 891800692518862880) (lf 16510632146) (lf 16510632146))) (node (node (lf 221195) (lf 1144031962425442390) (lf 221195) (lf 221195)) (node (lf 11879694480) (lf 131956831289446) (lf 11879694480) (lf 11879694480)) (node (lf 123710025195727) (lf 1044936277747367944) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 8781532989073698357310) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 1116976278525181976) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 1080992560946429996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 5682272796012252938260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567)) (node (node (lf 981871590588432522) (lf 139646432804892) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 51132727140365) (lf 9371909871923351961676) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693613) (lf 7010528442413815775254) (lf 7315693613) (lf 7315693613)) (lf 3375473))) (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 15435874368) (lf 1400875) (lf 1400875)) (node (lf 6510272537) (lf 9372026973210245202010) (lf 6510272537) (lf 6510272537)) (node (lf 17114783959) (lf 1044936279760633894) (lf 17114783959) (lf 17114783959))) (node (node (lf 112159649513604) (lf 1144040758518464614) (lf 112159649513604) (lf 112159649513604)) (node (lf 16577405079) (lf 139646432919596) (lf 16577405079) (lf 16577405079)) (node (lf 9371954918371161129118) (lf 8781316788803793485836) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293463)) (node (node (lf 14295441557) (lf 8265105198911463276568) (lf 14295441557) (lf 14295441557)) (node (lf 14295801989) (lf 1144030862041055290) (lf 14295801989) (lf 14295801989)) (node (lf 135805189808295) (lf 693635711844433940) (lf 135805189808295) (lf 135805189808295)) (lf 3375437)) (node (node (lf 6375612447) (lf 1117004865827602460) (lf 6375612447) (lf 6375612447)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 999900282413105174) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 131950724382778) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 125358553464916) (lf 59926403964965) (lf 59926403964965)) (node (lf 122610245066907) (lf 9150666049822886068324) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007725) (lf 1044936280431722544) (lf 1007725) (lf 1007725))) (node (node (lf 1433739) (lf 112160387203096) (lf 1433739) (lf 1433739)) (node (lf 11585104751532957909018) (lf 1144026463994478636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181475939) (lf 6272613637970259607564) (lf 7181475939) (lf 7181475939)) (lf 3227941)) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 15637995717) (lf 963882476215304256) (lf 15637995717) (lf 15637995717)) (node (lf 15638257893) (lf 101165002522644) (lf 15638257893) (lf 15638257893)) (lf 3391835)) (node (node (lf 14966841503) (lf 1144031961552699420) (lf 14966841503) (lf 14966841503)) (node (lf 12396716473473078755344) (lf 8412724220483030745172) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203773452463) (lf 1071939182068891670) (lf 140203773452463) (lf 140203773452463)) (lf 83572212203544))) (node (node (node (lf 581639) (lf 981901276328181844) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (node (lf 6241820701) (lf 12348989520) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 104465953325118) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 1026904284635430936) (lf 5435957257) (lf 5435957257)) (node (lf 175926222913568) (lf 1026940568519524396) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076773038304034852) (lf 7453277316283856453644) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3309873)) (node (node (lf 88520954912905) (lf 14630469660) (lf 88520954912905) (lf 88520954912905)) (node (lf 113813212455107) (lf 1035953265466703936) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962027) (lf 7010456384819777716246) (lf 131407411962027) (lf 131407411962027)) (lf 3539301)) (node (node (lf 1008894837821472912) (lf 1117018059967332380) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6241820693) (lf 9150639019429028773972) (lf 6241820693) (lf 6241820693)) (node (lf 132507124957360) (lf 101165405175834) (lf 132507124957360) (lf 132507124957360)) (lf 128652189450268)))) (node (node (node (node (lf 155659) (lf 15436144742) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 15033172026) (lf 15369281669) (lf 15369281669)) (node (lf 135804653068439) (lf 8855491115348650704982) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 8560054952304818077732) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1026940570868416602) (lf 1269899) (lf 1269899)) (node (lf 131953275027600) (lf 136355146301546) (lf 131953275027600) (lf 131953275027600)) (node (lf 140202833862871) (lf 6051198665889813790732) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 8560199081786545356862) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 8633995044390051610648) (lf 14161240211) (lf 14161240211)) (node (lf 11953940561512599404548) (lf 1144050653250650156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608643239) (lf 828744804740546580) (lf 128108608643239) (lf 128108608643239)) (lf 3260741)) (node (node (lf 18143888236565) (lf 116553870213148) (lf 18143888236565) (lf 18143888236565)) (node (lf 100344827939109294114897932) (lf 8634058123372137234508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574827) (lf 828759098526138390) (lf 69826572574827) (lf 69826572574827)) (lf 3473779))) (node (node (node (lf 1597579) (lf 119856096297004) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 17046683712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8120868889) (lf 9150612004428334268512) (lf 8120868889) (lf 8120868889)) (node (lf 2023639) (lf 8781442906086034505770) (lf 2023639) (lf 2023639))) (node (node (lf 253963) (lf 83565836730392) (lf 253963) (lf 253963)) (node (lf 16577257623) (lf 123151745286188) (lf 16577257623) (lf 16577257623)) (node (lf 6510338141) (lf 828744804203675660) (lf 6510338141) (lf 6510338141)) (lf 3277083)) (node (node (lf 10256524826167014998022) (lf 8855401009271242670104) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1630279) (lf 1026940568519524410) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 828750302298767380) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211601)) (node (node (lf 4228112407) (lf 1008922871206674460) (lf 4228112407) (lf 4228112407)) (node (lf 7449731143) (lf 9150666036628746534988) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 7305766419586253045782) (lf 132507192090799) (lf 132507192090799)) (lf 3539325))) (node (node (node (lf 10000343173) (lf 119856096297024) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 136353669906516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122060489244826) (lf 9150666050922397696102) (lf 122060489244826) (lf 122060489244826)) (node (lf 2089087) (lf 8781505959779352690736) (lf 2089087) (lf 2089087))) (node (node (lf 1695879) (lf 123155503644696) (lf 1695879) (lf 1695879)) (node (lf 35738356244511) (lf 1053958868151468076) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 7305631306099873546252) (lf 15369789635) (lf 15369789635)) (lf 3260711)) (node (node (lf 18143619768329) (lf 9371972893730832941080) (lf 18143619768329) (lf 18143619768329)) (node (lf 15570878660) (lf 981901273039798336) (lf 15570878660) (lf 15570878660)) (node (lf 16175145189) (lf 7453376399873705295892) (lf 16175145189) (lf 16175145189)) (lf 3162463)) (node (node (lf 35736342732825) (lf 1080983764853276700) (lf 35736342732825) (lf 35736342732825)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 6272613645666841002010) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1026904287253135384))) (node (node (node (lf 1630343) (lf 1026937269984591883) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (node (lf 69825498701915) (lf 6272523563778688778248) (lf 69825498701915) (lf 69825498701915)) (node (lf 3482023) (lf 909834889216999492) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 1116976278525018136) (lf 9731940489) (lf 9731940489)) (node (lf 5033746499) (lf 1080987063388209196) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 891813890684928012) (lf 128108474179749) (lf 128108474179749)) (lf 3473723)) (node (node (lf 720660063086346376) (lf 16107044892) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 129207314784459) (lf 1053968763756265536) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139946) (lf 828750302432985110) (lf 130857656139946) (lf 130857656139946)) (lf 3309929)) (node (node (lf 123156108083344) (lf 524332) (lf 123156108083344) (lf 123156108083344)) (node (lf 14295908548) (lf 8412697199984778100822) (lf 14295908548) (lf 14295908548)) (node (lf 958547) (lf 747685504442744864) (lf 958547) (lf 958547)) (lf 1138732)))) (node (node (node (node (lf 548883) (lf 15704612970) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 16643981370) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568553951382) (lf 8486511200076538052698) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523800679) (lf 828755801064947750) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 1080983766665396314) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515669) (lf 139654620758136) (lf 1515669) (lf 1515669)) (node (lf 140202699612375) (lf 828743704692031500) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 1071964470836330564) (lf 3195157) (lf 3195157))) (node (node (lf 10182728842672787832836) (lf 8265096191712208519192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14295802051) (lf 981896874993221690) (lf 14295802051) (lf 14295802051)) (node (lf 135805324288199) (lf 8191029990041315360788) (lf 135805324288199) (lf 135805324288199)) (lf 3227975)) (node (node (lf 51129237020685) (lf 136347495432220) (lf 51129237020685) (lf 51129237020685)) (node (lf 13758972044) (lf 8486511192379956658252) (lf 13758972044) (lf 13758972044)) (node (lf 69826572574767) (lf 8191147084731138834454) (lf 69826572574767) (lf 69826572574767)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 131950724382764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 125358016593996) (lf 95668988559498) (lf 95668988559498)) (node (lf 1549304248956272664) (lf 9371981940512506298464) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 136905708339384) (lf 8781532978078582079530) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 647215) (lf 981868287690506264) (lf 647215) (lf 647215)) (node (lf 135252279607446) (lf 954875276826345516) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510223393) (lf 8781325796003048243212) (lf 6510223393) (lf 6510223393)) (lf 3522845)) (node (node (lf 10256777031044682629126) (lf 8634058094784834912280) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12027736550504854511622) (lf 1144034160575987770) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243941) (lf 720657309608706068) (lf 62129454243941) (lf 62129454243941)) (lf 3342673)) (node (node (lf 10805829783) (lf 1117009263874179100) (lf 10805829783) (lf 10805829783)) (node (lf 16040714443) (lf 8486466160781729382484) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735759) (lf 8560145016600784257046) (lf 140203907735759) (lf 140203907735759)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 1008918476045942860) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (node (lf 6510321755) (lf 9372063014101892137072) (lf 6510321755) (lf 6510321755)) (node (lf 14093884496544902398014) (lf 8560181059691454447664) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7600842271574581133446) (lf 131951596797976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11732696719620923834398) (lf 981902372551442476) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331)) (lf 3195179)) (node (node (lf 2214797333) (lf 9150638986443679940632) (lf 2214797333) (lf 2214797333)) (node (lf 15570878600) (lf 1080980466318344256) (lf 15570878600) (lf 15570878600)) (node (lf 1925227) (lf 909808493958610964) (lf 1925227) (lf 1925227)) (lf 3318163)) (node (node (lf 53330676293657) (lf 1035951066443415580) (lf 53330676293657) (lf 53330676293657)) (node (lf 14698602707) (lf 8855464092651374805076) (lf 14698602707) (lf 14698602707)) (node (lf 62129856913489) (lf 7305631313796454940698) (lf 62129856913489) (lf 62129856913489)) (lf 1138716))) (node (node (node (lf 1188959098322862084) (lf 1053958870366240852) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451415) (lf 828744803935240200) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 1071965575314260038) (lf 3260681) (lf 3260681))) (node (node (lf 11879456905) (lf 1026904284635545624) (lf 11879456905) (lf 11879456905)) (node (lf 13624713411) (lf 1053967664244621356) (lf 13624713411) (lf 13624713411)) (node (lf 125909249589412) (lf 7305766414088694906892) (lf 125909249589412) (lf 125909249589412)) (lf 3244351)) (node (node (lf 828750302635262088) (lf 4295327772) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8634058124478226456714) (lf 8634031101774372962380) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584194667) (lf 7453205264187376533526) (lf 7584194667) (lf 7584194667)) (lf 3441003)) (node (node (lf 2886000675) (lf 14630469676) (lf 2886000675) (lf 2886000675)) (node (lf 14295793812) (lf 8634085150467459645526) (lf 14295793812) (lf 14295793812)) (node (lf 974899) (lf 8560081971703559094304) (lf 974899) (lf 974899)) (lf 1105984)))) (node (node (node (node (lf 1204357) (lf 16107266160) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 14362001472) (lf 11745419427) (lf 11745419427)) (node (lf 6510272597) (lf 9371954915616207143002) (lf 6510272597) (lf 6510272597)) (node (lf 16712130791) (lf 891813892429758502) (lf 16712130791) (lf 16712130791))) (node (node (lf 112709673787525) (lf 1117015860944044039) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819308711) (lf 119852807700524) (lf 12819308711) (lf 12819308711)) (node (lf 140202699579551) (lf 7453151215494289850380) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162391) (lf 1071965570347958342) (lf 3162391) (lf 3162391))) (node (node (lf 117108257235091) (lf 8855392002071987912728) (lf 117108257235091) (lf 117108257235091)) (node (lf 14295867589) (lf 963886874261880890) (lf 14295867589) (lf 14295867589)) (node (lf 127008828350631) (lf 828747003763834900) (lf 127008828350631) (lf 127008828350631)) (lf 3162443)) (node (node (lf 1302559) (lf 1008918473160097820) (lf 1302559) (lf 1302559)) (node (lf 5436465227) (lf 8855464088253328293964) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 882806692101259286) (lf 69826438291503) (lf 69826438291503)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 119856096297018) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 139651667968076) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 104576584825608357357961290) (lf 9371981942711529554020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040507) (lf 1044928579018293290) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 1116976278524887064) (lf 1302673) (lf 1302673)) (node (lf 16711622809) (lf 1026932871938015276) (lf 16711622809) (lf 16711622809)) (node (lf 15101313184) (lf 7305604284502109274124) (lf 15101313184) (lf 15101313184)) (lf 3277089)) (node (node (lf 14429659287) (lf 8486511163792654336024) (lf 14429659287) (lf 14429659287)) (node (lf 14430101703) (lf 1144039658134208570) (lf 14430101703) (lf 14430101703)) (node (lf 1621357445551800420) (lf 7453250299084138692628) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3227993)) (node (node (lf 12819095707) (lf 1026938369496236060) (lf 12819095707) (lf 12819095707)) (node (lf 62128917192781) (lf 9371909876321398472788) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994799) (lf 8560181045397803286550) (lf 131407411994799) (lf 131407411994799)) (lf 1105931))) (node (node (node (lf 13221798021) (lf 1117004867103031372) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 139652339056726) (lf 7449468971) (lf 7449468971)) (node (lf 6510321749) (lf 1044923082332766240) (lf 6510321749) (lf 6510321749)) (node (lf 140204243271870) (lf 1044931877553176624) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3288473613) (lf 918817891967926296) (lf 3288473613) (lf 3288473613)) (node (lf 139650795946142) (lf 1080981565829988396) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876069) (lf 7453250294686092181516) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 84122774184073) (lf 475164) (lf 84122774184073) (lf 84122774184073)) (node (lf 58829979623499) (lf 1117010363385823296) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 8560289130689348747284) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391845)) (node (node (lf 87046201075363972919787536) (lf 1144037459110920220) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14698569875) (lf 8855473099850629562452) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 8560009910810986151962) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 112159514787868))) (node (node (node (lf 10268844169) (lf 1026938372113596502) (lf 10268844169) (lf 10268844169)) (node (lf 62126769446957) (lf 131956697071716) (lf 62126769446957) (lf 62126769446957)) (node (lf 105785658228184424664121374) (lf 6494019600652427411464) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 127555697705040) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 963853888912883736) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 1053968763756265516) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 8560181039900245147660) (lf 61029942616103) (lf 61029942616103)) (lf 3408193)) (node (node (lf 85231410240267290920763402) (lf 125351036813340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535388921925) (lf 8043744298613848326220) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194661) (lf 6272631657866327261206) (lf 7584194661) (lf 7584194661)) (lf 3260783)) (node (node (lf 11476983971) (lf 15704342572) (lf 11476983971) (lf 11476983971)) (node (lf 5839052823) (lf 8486529212276024311894) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395718072385586) (lf 8191210140623480274976) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p31027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2827f7c6210c6933466688191031e327a668ccd1032634d27f6c0571fd7023407880a0868b01bc1a24fb1837612aa7cfc5ab0cc53cae7af86fb8eae1bea366c26100ca06ac7d886cd1e551b467cf86d08def09840d582c31e560b64366c6cd0f221bda392c6fd0e492e9e0288ba68103013c04046ab8f3e1aaa7f4c0ff029204ba7f3c03306593f960db80d69fc707e41084ebf8686106236bc6d704651a3e0488ebe81731a3c05c4fe180a23b5a7efc16100d6051400f8f808103057c040469b8f021a6a7aac061017201847aa4fdd8bb60f0a7edc0891ee93f6638986709faf0184045866b1f853f567c881de9fa70bbc7dc4f539ea602e27e8c25b1e551c863d087209f9f024413380d686ef024c1bb468980c202e4344879f0ce201dc0038f2e890719442414f5981723d64098437b81260dea546ca87151a166454a4fcd80da09a406b4f779eee077a7e3c1ab010e3f1a7e5c4ad07893f2607c84c09f8f040c7ba4fc5807602727e1c39f00c20bbc1994fc180c20cca346c68d01713efe39683c28d1b1a3433a80768d271a4c05c4fbd8ca20b6214cc29905693eee030814f02613ee62ac83649f6f12d47ce4fb58cea1cc27d9c68901713cbe797821680e7018401f80729f630b0c16a4faf85760ad27d6c061008201d27d5c2e105093ea625a83c49f4f02fc06886510b4a3e962ea828e9e7701847af87570da2085400a80071e753d7e03086790d4e3d7a7a9cf5304351be63c086f89e7f02e479f81de8db71d5c36d423f812208fa386c7910e193e8e2f18ed08e3b1bf438e4fa18bc60a3a7cfc7570d611a2e34580b89d9702e476583c09f3b02e41e28ecb9d961a227cdc26d0bc91a5e34b81169f33018406d809900ea3e5e33a8680845b0b0c1164f95811208b27c4c6091f113e4e16882e28ddb1e9c3764f918d461af27c7c7370dfa1a1a342c6db0eae1a127c6c0f3050d3d8604680f31ec11c063cb87009f1718cc32687950f4e1e927c4c6110c653e1e3da87478f4e1d1a3cbc7990f2d1a4634880b88e731e9c39c46578c3211c432b4f858a723aea7c1c0f11ea11ec63d987b11e1d1a5e34b87a10ce53e0607a816101013dfe07786c89e4b02fc0628f249efb05ac7bdc0f503c93d0e11786d781723d0c36b46d58f3e1b5210ec1f70a0a08727bcc7910d993dde35e86758f2219d27b9c0651ee53dd603180b91eb204da375c7b30dd51b8e36b86e305053dce01e80728cff1e8433f4f719e520a0a7b7cec10cad3db63048f0f1d83193476087b09ec3015c0504f578f421b5a7a9cf570d992c060328f608d93023402680a08cdb163c580466b8e3a02e433686928cd31b2436886690cd619c438d8f529ed71a3405c4f539ea601da7b4c2eb1ecf02e4199868d0e2f1e4438b4f658da21d5c38d4f63876a12aa7b0c1f7042d3d7e0398005025d1b8e3d086e29ebb3d6405c4f5b9eaa02e2351c7910d453d663518f578f221a327aac68f1dda04ba373c66b0dcd3d4e00483329ea30234792469f8f3e1a7a7a7c063007e038c0a78f4d80e63c9e05c8f270ce11abe3c086ae95ff2c1c2c98afe9e6f3cdc3644f4b835204ba7a4c79f0d913d1e03480808d5b1e84356423f83f608fa389c79f0e253d1605c86ad1e871e843454f4181723cfe79386b88313023c0c44f3d817e0a1a352c6a50f021b3a79dc12f00e63ce634f8f378f3e19c279ac1d9022e1aec799c7a10d2d3cb60488f2c9dc7024c7714f318cd61b423bac7a70ee93cbe36880b90cd61a42796c27104750636047818c9e5707dc10a418d82160632794c0b90dc23c9e3cf86889e4b01540504f23857a18da790c06d04ea07e4112478b8bc219be337878a9e3f0c941f74f1d811e063278dc3b909553ace3088eb29e3316c432f4f17863e0fba78ac2010c0d3c4e2a586349e2304fc15b419982f60662787c6111e113c3631182bd0c711c0e38182e49e173b9401b4f098c7e195a3a2c7b30e893c1e3a287b30f253c1607c82869e07154c31a4f01806200cc26e4eff840609cc11c4efd84e208da77dc26f04713be61b783928f0f1ec43d987869def07ec11b4ef5881a101c0884ba780d203dc040441b85fa106a5d2c09307660bf41bd4b9b97362e9429b853d174d2e965d7853917492e6e5d08b9f0a762e6a779c6c90f3e1b82778c3b9038a103425146f58f3e1bd2775cedb1dd61062777c7191ddb1e0435245178a1a145c3034eeb83763b6c31384a6819f032406780369dd3182c2738ee78c9a1d843cc87a89dcb07f43034ee3876a0dea770c0f5036e05840f24edf877a035a76ec10907c13b6e0dd84a29db3187c31d4ed781ea01a40b580808e9f1e7c3a741ef82ba041409541e983de02fc0f44ed58c3a18e2769c0d103d53b4607c828e9d9f0f04766c7131d971e7c39644a584da174220dc09307660dca20ac41b0c061052250c4a501a61282764c64d05c61e943d386fe9d8f083c10680369d8b116c321835f0af63b0e21f864d0e8a3b063d987a29d7f09cc11d4ebd83fe08da75dc6090c66139475cc7950ebf1e9c3af424b8c86116c2c4824b0dbf193436f878d0f553ade30181bd037e0ad275ac64308b60d7c2214eb38c6619543c98eb18f661ec2757c2bf0c71061e08781869d5b3ab45e6842117f13ab6212842b17753aae1e983d5006d3aa6500857d15193a9e13f85830495) (ReplayFast.packedGroup 6 0x153c27850d58c2213341b7844d21aa15b22b0c57d0f461dcc2b0441d8c5e107286dc62f0569436619283cf07e5435e19283f6a1ab162c2358652a1a71e3c3bc8562a1a30f3c1f850cf865613da866c1070309432e317813f05694326266856ca18f0dbc22650c58d6a1ea2393c7730e4d430e385872ea18313442678036a17f0f4422650bd8c2a18ca85dc1bf030942e62dc80d6a16f072c25e50b584f21732859c309072542c60df9074a15f1de43c750ad899a13ca855c7290e9142a60458089098e158a853c3b70b9942963138664a147019438d87171e623dac0088216a143022c1d5875aa13f023407880d68bff14243b485fea13b016405142d985860b6284dc37706f60bdc1cd50998cfe1c5284bc2ef212b0ccc7ec8076a12706d4841467d8086018c06e90930f1a1a7c33e5093832a0262848c0e500ed423e269856ca11b037c1c180470139422e020833321133f6403a5087809a028a842c1bd02160612841c447030d42062eb84fd0b411aee04c86bb03b541fe0d7812ea0fb13bc1f8832ca0f70f5c242844ca0f3041c83bc1b5030941d60c28189021e1132371c24103ea1b8a80dc0f9203541ce0db81eca0e30ff409b4ff389b63fca290c03302120d1428dc51b0a42181a837c4dd0c0d344e0ac81531a2541b607c81e4a0d718a432e5069891e12e2833c0f903ca0344143506586020bfc30350638e3a0cc236bc08904ba0b0c36b4f379e6e085a830c3cf07dd417e2db865c9e7b034479e505d83e601cc82dcf37042941661dc8344a0af0e8c3ad505580d6070c06b5053807601d2828c627091e1982827cf970135406e0db901aa09b170432e504b899a13c2824c5ab0ae1411e1368fa09fcb01ac7f2504584d63c12821c25f1ed541061d2875aa07f0b0c0d5817ea07b071c76f503b879e3c5a81cc4b7078140de17583308b5b16b406b503584d60a1a819c6fd0da540c60ed809b0d7719fc35d502f842e00641995025877a4092816c2ad0c0d40ae12a84ff0bb2168276fc2791dbd40a62668572a04f1a6434050258cb64032808d011022d1a5e06d8696a0470e1404d50218ce201da80fc4b703b540762898344a037058c0f250158eb61a4c338871d202940667728210a02f19d403d501580ee0024198501389660ff40ed8f910261404634f8694a01f101409b4fbf8eb63efa806c2790ba1402e1f48118a0130bd41a250079e920852802c3f909f60d127e2c0e51f89400e072807aa00301447a34fff8cb60b7a7fec2eb06653fee313865c9f8303d47e04ff984f23fde1dd80d68dc7094c371822e9fd31cb41e0479980761e627eec69f1e953f5e04c86810d32045a7e9c64d0e0a0b9217dc2fb05f2181a7e8c1ad0eb53f1e03a8f391e953f162ed83a507853f060dc81e49f77189c247865c8d2f1a5c03a4fb981ea059c7d9c04f1e8d3eae33a80769f53053c7a54fa7842a3cc433c80769f33015c0504f659eca0cca7b7c3b11f4d3cbe0328f2e9ea701947a94f6d8c7e3dba7a7c0ed1fb93ace1d38fd68cd3019c33447b383463d3a37bc0650ded08b6044822c8f5f039c1e047ad87463ea23d5c2571f551e9e0458fb88f4b022c7e944838762120a3d0c2611f8d0876033821c8f3f18fc7b64799810a3e623c8c63f1d651e360d18fe88f0b068c7dd478387423f023c0c0851f8901de030807680f3018403c407580c201d203dc06100f5158632085608ac719042b1455f8c82157a2aec6410ab910fe321843e82ff021c0bf421580ca085204ec085013908be044822e8303021c0c04183810e060a19ac06706690cce03383328133021404c436381160d8a198c06706610ce60338338866f019c19b421980ca086210bc065042d086e032821a826f018c09b413180c604c2099c063026504d60318134825f018c097436181160d8204dc08501350fae30683ea84670224119436581160d92319c6090c65194e31f8652858b191416244438c86110a220c64308810b2e32282ca8593191416442c78c8a0b1a32ac63f0ca908c6044823089cf182c27344e38c16138a272c60b09c9020603580808ec31e643b0477b8f4e1e9236ec7a70db91db63c8876c8e7f1e4439f46c78f221b1a34cc7910d311d6e3cf8fb280371e7c00d471f8f3e1dea383c79f0e3d1c1638387048de71c1c37946b78e0e1ada3a5c75b0e951cee3ad873a8e571d6c39546b58eb61ad23bcc78d0ef11da63c687688e531e3439447638f1a1d8a3b9c7b30ee51bf637e87848ee31bf43b847598dfa1d623a1c6fd0e851cde37e87368e231bf438847578eae1e0a3b7c7570edd1d4e3c087528e831e043a046bf8f021afa385c7a10e151b163d086c48c9b1ebc32647a98f5a19323d2c7a50c991e8e3d1864c8f1f1eac32646678f5219322ffc78f0bfd006e333801a85ab0b0c0d5825d05a93e060328fd09e97040c0318f4a9efb03bc0268f468caf18fc32b4f1380d23e0231cc1b91ef9187e30f8f128c43188431c4eff81223bfa77dc0911df53bf60488efc9def024477b437381260dca053c08d014d0dd6049837486f3024c1bc422580da089211bc091046d08e604882388477024411d4ebd81223af211ec0910479028e04680a2814b0234052414580d605120c3c08f030d061604781848317023c0c54ff582b6076a7f9c4d9006d3dce0728f729fe306dc0f240a1811a)) (q (ReplayFast.packedGroup 6 0x44ba77dc1ff1df547c602584e1061d41ae83582de8b970ed422484a68b93172406a85caa3df09a41124f9d81da17747ce51ed80b202828f5c385008e03841d082eb23d640dc38a87170e161cc4186842d078147ae1c2804701c2108c213830d21860f025e7c423084e10a45e7466b810e019c1fd81ad0cd640da8ccc58509c545ee30984c522f618ca363c5052331082634086c7041147a60f9919ea2733e5436d9138a3cf0f8430351e58c060ae28f1c1b1080a04c28f0c27f05cd477e33f8098a3bb065406e809aa3b7032c0128184999f010c06e8ccea3b318141fa51d780de01b4315852ea3ab092404e50b788d642da8e9c47d0eb21aa28e8c1f30429473e3548759090147360fb8f2e9603096c58047b18f623e228e5c1510346077a8e4c0cd017a0a3a8e3c5690471471638c87171dda3dac0078130a387131c2bc84e4a383132c27951bf8c0a180420c51bd899613da813c4491e3914c61308f3a8a5b14c4300852c9baf13bc1084ccf832a409a65fccbf1bae064c6674cbf832a063c65f46c58d3e04ba105c6730d8a082a8ddc6110ca546e61b7856ca36f0b4478751b585de0d82898c1a9226146c631391b0a04f026c8138118a12b00640039094a367196c15c5099a132026a845c2eb211546c6037806b235f0f3c20c51ad8e160c32352c2170d4a04da8d5c0cd019601b403582df05611ef638287bca35301b403582b6a34f01bc03691a5899614ba8d1c6770e320cc40048074a34315a42b58528a33f095479746698cd2085a8cec9bf084a27528cdc1f32333098c10b519787823eae7d587308053008c014802f006a465675583f2a3270e7c1bf8361061a1c3439151918186030432d85d2a31f0e448c6c2f706e51ac6080819303011a16314865e82ff0b0c12186b102fe001400a86848d631ac435786db0d0608b40038098a31710f40c14fbd836609947de468584a61a128c4c1a9020604da8c3c06303621a428c2c3d923070c14303518182ba0512604c44908352cae12d8216938706bc09b42c5a0d20b12378c6070ddf0edc2b2830506e90b2e8428416858b184c30a860f18120b2c5fa84890cc21974166858b0b762cac60782c50c961bbc1e88bbb08ce270a377c5f70be6113c226817906b60b1c377855c858b18542fb85f10c120b1456f42cb8c26185460485f70c1e17d42f9918316561bc432e858b0b760b2a378c2cd08d6460416386f10e96110422e89c2a30718542f9860f0bee184c604865f0b1616ec1658b2a8e931de43a442cb981e46041658adea30305ec4e1517f828a0ae28bec06d044a00b406b517b8f2a1d7c27151798b6245de312865ca2eb0f3c8b9c62f0c0d45c626384e2a2df06e4883516d86de0e628afc4cb22bd45ae3958764871f162404b878f0e520e3a8b4c62f0825459e2c684c90ab9459618c8329006d3f9e00f8fe6a2c7016405351618a76204a79bcf3700ed212e31f8641109645044224d07822a341a8afc54709e13c663128f18a2a70b3432f4d2f8af6454a42cc58910b1347e6978d1f0322325a418c093012216142bd8831205220ca8aec46908ba215275fc62b1d7d456e406853910254566049808d072d34ae1148cc69a3b024c047848908a1331e0488d1d198e06440c98d2a998f347404680911926063c6634de582f637928abc53509e5216604980910afa161c42c515586be10fa8a8c093011e4542683cd07191206446845153898e08a41af8562a2a30f442294de584520d7c6f2514f8a16181a8a6c78f0cde177a165c57d04520b2c2af86ef8ef21bba3c5c78b0f1d452e3c78dcf8ec6138a68ec08d0122023c65c8dcf032a347284bc3a7212d42be857855e9d833b0432a485990b640a442c44558126023c1eb849708a945060498091209134c669888a90b0620ca698c5770afa20da666c53d103d32f665e91411a62064c6664cbd997a37528a4c46f0881451e01d80751f2e1e028a2c8570856214a8a1c86708562232661c195031e330a690c0c701760a2a65ecd21032a32f28a0c18f0322326289fc549051d44f613781ff04491bae1349136858b15f411487a30dd60b1289dc2030c0d44e604482530d2144de0fc8224a26b0be41e78547065944ce2828336a263040c7ac512fa1e20dea896c08b07521d6a895c26103663daa894c1530269449e25884809c0712c425b8e02a24b185c32a512381f206e406b512181f2447e0dd80d6a23b099c77b511b806643fc755812aa00303d480050f38afe43ca3d8c7b10f253ae675c8632a22b01ac88a511987020dfc64d508984fe3b2268dc5e10cde1e6a689d0890661342e689815902a6342c2ac8d1aa22f054c6444f879f0e110288ac06f0829444e0788ca08dc7156437151118076443e1c0809aa21b10f41b04685848602643428f94a2173ed41e1500b8092402a884c5590b45441e048827101ad44162b78ba4a20703fc0818c8a9eb3018c7ac510180be00da87fc4d521fb18b430350fb8186030432d85cea1f3094c0fa8241045d43de1d784fd066543d62ed82849ebb068c7ae8134852309a414542898522030414450f3898a1392878c3d7089d43be18f83f6a1db1544875c3ef0c0a13c2874c3d11e2d439e1e883ee8eef1d843bb47278e4e0e32872c73b0f51438e1e883f0a1c30dbc83d50a98af242a286fc3d107e90b2616882c8a1bb) (ReplayFast.packedGroup 6 0x4aae95587a28cab1ef432a52e78e421cba972c0c309554b8e3da86548e931d2475a52e18bba3dc2946c64108b64a3296fc62b0c0e47de26a91f6a5bb0c7c1c952db88422ff296cd289006d4b5e21788cea5ab10a44a345fd8bfa1102969c7370d854b46212842b15914b0e2a492c2a59f0d0c1a752cd8b0e15e458452cb8b62179289cc25322714b2607685db04b23dc2963c53914e142ae2178421124d0e2e855838aa58b02e43a9847ca5870d0c2964f878c320f3423b8f871e1143ce22d8a608c6f1d8487942bf857e18da57bcaf70aee15f42bc8af897eb11bc2388bf4924b11bc23889249dcf131c2af466d8b3219b224dc6411dce45c21b4c49b06d2114219fc49d067e1052960c3b509454afe1db918306f54af63a4855c9fef01bc7fb5267806a0f822f7c3eb0bde45c25ced26717394aee8328344a4a7182c92952b9818612a295bc3d91d8d4ad62a88feea5670f6492852b187b2181a957c58f1a3542ce1ad90b2a55b09fc3c552ab8e8a1102954c27f0bc14a9e4fc92a584fe288a329c77b0f6a194a951c63f0c823152950c3b506e94a6e265929aa53f0d0c1ab529d899613d294dc34324b54a6694c85890af62b3a94ccb770afa2ada94bc4cb21f92eae3208baaa2930f2c8a4520fa41e15dc2be8ad0a52b190c3208bc2a5272e942095291899216342af528f91de109c5704e918186128a6ffd28f1d2212dc6ff528f896612c46fe528d8f461d1475a4ac1958215ec2be857715854a2e945857b0afa2b12945cb090b122eb28fcc5c91d01346e68d8f88984b164c29d85de975718fc3218c2485cf1dec37f82e6960f18948fc4ac195822eac2c48b0698830bdc1bc4ac18b02160c5604af79882160c2bf8af6988331042c38b06983b118c22b89cc93c7161c8bd498193c6161c4c04b99983a116c22b8b98983b30742308b92a51318b4943c4d70c0d4a1622b8966975318443098ba8a50718ac303497f8af215f44bf52758af249d2381c6b50e05277694189a708c22772941c46908c62e625cacb9508c2118c4d0528188d225a25cacb9508d2275293fc3d100be016c1fa49afa4fe115c22e89aea4ff2f0423189aca4fb162c13d85e89d7315e475c9170a4f7161c3bd527988ce116422f89c8a4ef166430b8652a4eb15f455852738ed2141a7c2c4c50c263e127cdcf9b0bd549c631682b6a4df0f5c8b4526d8c560d0c209516b871a45ac8b851838606460a933c57924cd49ae26485990ab949a604b838c985712d46154b9d973a161c2c28ac0973b2bdc2c48b9ca4cf15f42bd8abe849b1b7c1265265812e498e3d4872b071949862a784f296e749845b9899908c226ba5b9c46308d22dca930c46508be119c4cf525f83aa3f4a92ec4cb0a8613ca91fc57b247d496e3158528a4b30bf41d98374a4af0d3c0298356a4ab10845fb52538c82131c2bc8d059dce1392681cd0319d6177468252518c4e181a923c0c10186491a49ec1d5039e24f2927c62b0a653c1e30c84771ed92416482899488873c1c221524d837e0b7a910c13f0829434e182837a8bdf1cec3b24563a1a617b42f785630e92110a869c7a321a61d14910524b8c4a14ca924c30505ee13c2923c239006a0dea919c53b247a1ede91987b6a48b18143008412a4870c848af5241837a0632917c63f245d46168c2837aa1cb43941f5523f8992434a91ec6170b26194a91dc46f08e22ec291cc3db0c0d10761ed8141083948de0768fbea46b0c8427b432386460e6a919c7971f1144962c99124a46306d406b522f8ef61e547c44f5d80c63d72869c64121a53a562bb8c469c07184475d490583a22412700c60b1c01245621289149c0319042bc84c721a53566629857f188534e66ac84b1096e380c1f48d389ab3356474a84b31c0135661f48d59096634da8cbc0e7232d05fe12b817e871f11a41c7507d80be41f235dc0dd0d75404e0d390128daf06ac36b521980924862916c0e7240947ce1db91f28cd70eb4335517b8a7245ea8d1c0e72345464e1769192a1eb03b487a512b80ca44aa7fac0e31fe9449e1d1912685b3097416c5081875e4202290c3bb0a4148ae1d28f4e9d67039c7594edf811a3b7a8eac04523a9462e0d6918aa0e306c48385133875e44ca811c0e12045448e1359122845b097411647ad81d61eb23d5c0e90f551e961d387a4890706cc241421d84be08723c8c6090f2147d61cf91f48b9707042e552298382409a8eec04323b93e8e1368fa2a30306dc8c051678aee459a148c0f7052143ce29b90f28f1b018c3c6478181b61e02913c2711ded20c62c488309097191442550838382420a77fc5671dfd3af61378ebca44b03541ba52238a0a19a2910c5fb0885487e06080c3047200d41ba521d877a486e13980d6a4330fa408d50958afe138a10cd0950431485e0a78530866b0bac19a5215876e09cc2b485cc8cd3425433444a7877a071c32d84a6a427125c878520d88b2483259cc53d0a762ce2908ce7b1d0a1564719520f959e160c5f2520d88ce11944ce461b8c36185430c8c50a41718b42658528a41303dc14752078c5e103415b4f1b880e3c6a76fc06901de3b7a902c4b70789480e0f982610429421e0779086a403013c082815f025547fe0fd8210a3fb0f4422751fb838243320ccc45d033147e630382fb23ef135c01b51f585da0dfc1b051f38ad2))) (q (q (ReplayFast.packedGroup 6 0x15baa0ac4850971504e07f81329fb33f649c654118e261c2284cc0e1271a0e0484c540f8afe13148a5540d81ce3eb2a05c1e1092212ea24dc5790935502624e905e97932f24218891a927f10ac217893ea80f10ac2178942a80b4d842f25385885e24a24a3c1e3098124ee0249384924b249449d89469e5303b479454038c5a0ae2a00c343249d4ffe26993fd8b7615ba9fdc10724514fe60e384a2a7ef191476453f585ba0512181c303088a0dea9f9d305006d4fc61e883f122a7114c8fd844c85c70b8c2c59152a7df16ec29453ed80aa029a9f5c32b07dd4fa691c80368a8716c42a185e4a6c30ef49b053e78c4e127c33053e58c4a16ec2954dc9835206b46e453e3835206840d68d7aa7c30184072825301714f7e1e7862f027e10629edc1950086037404c858923b94f46868805d07dd45561e69154a6770ef49e84cbb89a64cea543d3db150e32ea9eec1070212113a9edc1951975302e605895108462f829ecc26104354f5e30182b2a4470ebc9114d1387fe344a9eac0db00ed4f4e0d280eb0d2517262e485cd077a19827b2c2730471374e30684670ef534ce64e8d330322348a665cc9b192232741d781f305d63d9265dcccb031e32ea543c1931ba514de53d8a81152614dc5444a7b950e29fc29d8a7a950f14e429e8a868413458440f4045808a092410491d4a7a309e42e74c7582b6054463a53cf844a0a9478a53cd807602629e5c10302614f260818180a78f44ec11b53c5876a11248c653c3876a46329e0c1ff0a2a08926afcd5f080a354a9dfd13b1df93cfe12b8f3e9acf06946b353bd8d7e077a9ddc3ff08654ee617783a706654ede0e081849e53096479490f49fab068c7ea812e8e231c44343501f81d6407a995c10b265530f607a81ec985330a45e9842b18794ed61d982fd06891dc627f919b0da61dc429f53b38026006479753b18b0615f42d053afa742114c22784f5275b0bdc95045a78762169a9d5c489089d4ea624384b8a74f04fc0ba53a5873e0f0a9a0c2bb26824c5a9d1c12707e54e86302844f08a60c1495052f3876a0dca470d2f311ca10ac470539f95a62bc421688eea5e710c42178aca95932b2497947b98ed21ee29cec45d0ef54a4e7719292a737017c991531785764c5a9ccc50509fe39d2346c0610d194d3601e8101031e038c0c0934d00e947c61bf91f0a72f06c41fe9320a72b0eb481b539387420ffc81b539181ea13029c7c09104de035a9c6c3a705de0cc29c5c10103420602101c23b046e080c2b64ff58966069c7fa5389821648a29c3c1a90261403e0d8900ea70b0bac9c1c3e906194e06266856ea6ff16ac2b7537d8cee01d2187c70d061d4dee3de9310a6f311843bd53778ad20dd29bac32521b947668ec84f6a6e701047a65371864a457a975c5251699468e1d091a2a1eb096487a42d983560b62689c1491a2549e62bc92ea9dcf15e477349afa4f226ba8b8c57922e13b7e0e38edea3ab037c8ea536f8c7e2cda5a1c63f1685460608291809d5f188c757511b806a446a7b7c2651edd3d6e0318f5a8ac319042b051c580c647129b6c3e906213d962828f650d8d344e0d193208f0b053c8d18eed0f0a005c0028d12a263021c898527b8c1649ea9b5c45b0ccd4da631285c70cbd4d9e09383f0a6cb187475753638a6a179285cc5b721714d861369120a6bf122425e4bada6be314c2c08baca6bf15dc2bd8baea6bb030406185ce873302340498398a6b705048df535982820ada9abc3a9087a46d29aac139056d4d4e3018110863b133c18e84f0a6a31164232885482ff037c0bf534f8c020ad29a6c6ad0ce54d2e2918606a69311ac25d5347838e0b7a297c62d0a5d4d161e883d51e394d0e0da8f1ca56313449304c0d8c5e4ac230dc61b18194d060fc8bc0a67f0a9c30353318b5e4cc42f450f1890a43c270ace1519ea0914719528fa51e2bc25a1c6450c822d0a59bc6430c8a2cda99ec31d00514cee2d4856e8bef17dc7845339a476179a991c09326454cde16882c6a66b02ec0638286a6670f5c8b9532781aa4c9a998c26704da15ba997c4cd24ba16a488e856ea65b099c11b532b837a0512994d30920694c9e0618286a047011c811532583f608f2991c2f7006d4c8607f8130a63f0c0c1b9531d856e0acc0e18144a63745cc95bd239256d4c661e281171e661cba972c0bf25c94c5e09f8bc121b64c5613a8224a62709e42e9531185a20b92987c2c311854c3615b930b821a181a984c0c1017e0b7a983c1c502e948ee06080c30ba52d3613b8224926b48ec49a48ff91fe2d3291cc62f24713c4623587b6978318bc7884935976611dc5e04925924a24d423b8926927724ec2368932a60b04243035303837612a2980c1b905bd1b5e0fb86d6a5ff0b4489251bb8c2a297a606c61318192d7e24584be8f6f1edc8dd4b4d96be2d6247fcb4d08422d3421788fea5fb099c14552fb84da0a2a1f2c6110c163ae41f2922ea5f3072c26052f787720d5a48ec91d084210bc496509b8852247a5a6cb4d085223f2609cbeb12b6108c6094b5f96be108c4834367872e426c1b38ee295932b24210842f11c52b26564842911c124765dc842912394bd61e5845925554bce5698ae1084623ba978c35724ae3d1a977c2490f314bb67dc8350a5d7131c2ae52e98c5a14aa5f4c63f0c822fa2781c6231e05) (ReplayFast.packedGroup 6 0x3262169c47109fa09642ed80ed0742019c62c8c5b05061db4199871b0e2e1dbc3ab87310a7e150484085a527623d3c1e2846124f61e8c3da877321523dac16984751e1d1db62ed825901da11c414184fd0742019c009876d066e1c6c38b876f0eae1cc47b585410b4a4ec47a783c505a611d4230879e8edb004c2ed825901da11c414184fd0742019c62c876d0e621df47b58f4f078a16949d8846108e618641698f6c8edb0bac64d80190012176c12c80ed08e20a0c27e83a10cea3de43b68077042e14fc2a08c6b1922137c0298fe3191e09046498efb0aae420438f872d084a0f12238c4fd04b2176c07683a10dca1b8437487170e3e1cdc87b8337210216947a783c505d20bbc238855706fa327c9508ca2998f406c6464cbb8696087464e477f8b4a449c3a9877e9973059464b4a878bae3282449c50505d60ebc19c485b8a22453a429d0b90bd12136320885a8603149413b83bb109a214c1a293b5060215cc16e85d290a721340e381c3037202fc062852504ee0eec19d82ab053e0b742e98a8710a618141eb83db0ae6106c4498cbb1971330645988b9085622fa65dc175069202841cd4cb980da00dc09581f9053932a602d812a9903239c5e3c58912192b1e2c38585158d2cc62c288de90a7213415588530c0d2a1e1e7841691c310bc2188bc6918b2a1c68f48a9948a28746ff8a5105a2282a451c40708163c5244bcd79096235ea449c02125d5213613b8525109a4ed41dd93e70ba615944494895961e2bcc2158ad49127050c8b9933321b648e420382bb097207a40c581c8911b223412282411959223665482431b0121f65558aaf08562ad2435c8e1273d2196208860690bb18bc20b485b8c861914598485990b2355c1c18ca090b30e141bf8c9e90a70804975485181ce3eac40f484d84ee2132427c14f0269213629283bb10964bac9f382010ae6174a425c3bb25d6149401a8344908f068c1ff8134908b0e8490248418112422241ec49320bd20ee1d2880c906f017c196483381b6451a417c37f103e1564416c72f0e420d8a40fc37f2749205e1318688901b039c1e28fb500e920167c783c29003097c88447fd9eb247143f4c017066112ee0f084ba8fcf1fa43f347f388be118c4b247e98fd2075c0e889608fd3288c0e789688fcf233c46281d511591f8e13482868fbf06ec0f642bf8c460afa0cdc0bb018e0a1c29a85eb03351f7616893f68ef315ec946428d879e4a0a104c6091d91066e666820906fa066a104c28d10ba490c104428d818e02ec14687788fb70c8427c47c18f8220b23ecc2070faf0aec14e47cd8a6a17aa0cdc0bb018e0a3460e819b011a024415d877910ba1fa44238837012e336a3bcc19b057602443fd87790fde09fc3f982291c551de660e88168d6b191432088448497092c210842b10f9092e432842510d5066e0cd87d90ef222a429a86b52842092c44b853b2382224a35ac7d90fe6137c40f86b483371fcc40f819b0fb2137c35ac7d70fde34ac3e6419b83361f5a125c7d90ef2081c125419b8226190c3ec8c1d0ef222a4304802b003a11740bd812b1a621ea435a819b06561fbc04b87fc8fb31de466647d38fd2211c6634209841222a23bcc7790f8a22a4217915110011f063ee8851109e21343f0883a8ef31f4c8ac87c10fb21fbc3bc87e30fb61f943ef87e704520d7c7004779909622a430488310f1e1de43f787fd100a224442087e11145201640288171a5e1fca3f0c2290f911f660488cbb10b11f063e0853510cd1f26049808d0122023c04b8cdf19720d7c0bd88448f83307440f802b003a04ac3e087e3105e225466347c1903e456400e802b025602ec04980910f921f043ed87df0fce1f641af82291a7e37c40aa8f4719011f2640f808d011e331c44687c90fc221dc42d88451066045404b817b19151f8641e835f13e11f4e40687d301261f8c3f0845b25ba1f7a406d1510fc31f84233846922b2214a3f0c7e108ca45643ef47d3a2b245723e6c817183a20323e4c8a901221f343e4835f0faa30743e9488d812602340478cd1111a37640ca8cc08fa71f3c65d85390fa52236049808d011e33446924867864a43aa195c32b0731215e1929060907f190c322883e90ab219c42b845710a9219e22d8461111921668ad88a89063216441889f0903f031405d81e48ac34d44433845b10a5092e60e88a90c12201440b881f0fe61fbc114916124861ff41af824b08b617642b04ccd901a33344545421a2a200ac00e812aa83f507c42452bd824e435a91fc12721a110fe1af857b257a10fa844c25d1eb53746114923e9a5b160c84448a991522092664c1cf1a5a33240c98dd09a67118c32281d505cd31ee1908398912b20fc1148894907b08a441f835f107931e665f8d3298db31e463d8c6d048231c263dc243048a31eaa0fc2291071507664784e1193522a631188a8a83703841c083c29ecf06440ed4f2380ce03847b34c7f8e2e0cca454c5351e45211e41b88a90452211a63ccc6f18f2092463f53ef8c4a134c9f753b7818e031416f52878642153c1cd84f91ec217aa60fc625250d262e01983dd08a64edc226498993162cb423189889317117422b898a93a7274c2318c1e983b0244049902893b330744ec845d18313fee24b8ffa8cab0b4432a93108f17182429d878aa833118c3bd541784f2)) (q (ReplayFast.packedGroup 6 0x50f46488fcb287e08927e5c0d901ee31ac07c8c8d287a32440608fcb193a51041124fcb81f2323407b8c6b029e068c04480611942036406180bf0f0a101403983f9194619c433d86750eb61cdca13825f1932329c812865b0baa3f2c254544181b203dc63580f9191a00d40a781a301860d141fc80730ce21a7c09a543f873e0e841d18c9f193a328c45193b4a87b053c12d905ca74b4e94635543b881a328a7dbc3a31f6d3d3e7a78c6aa87303d46468ca101ee325403f834b194a17740a885eb11ad50de049819b193e3294650943586963e8464e543389f614042e885e3194950c603480f701ad50be65183fb19461c4c9ec814701b20cc40098009192e01d415182a10cea32448958c98a85b328407c8c8d01b2030c05f8c9b22323eb4338867b0e0e1cdc8fa83c1087612b425a84a3194550ae0d282570eb550a60c28c8aa84f022412e8f6aa7b3509c9ec816382c6325aa13cca102ca04fc03583a1073e0e9464e8c9f194e4ed4a13862d0a4a0aca9ecc17705463244635813f028e02b41ce8177054e0a8464c8ca10742327403d92bb0ce213ec7a493d8a84f024c1d183a51946329c03f903ca84b325c1518c90a2030bec8805421835e481664b90fb854632227d0c0eb05de019c1cf808b00d23e8464a93c1240a1c8c3988f6b034a069c0d181a11932328c6448c8b108a023c1cf85d50bb6329c81e90fb0aae0d9421d92409f4303ac177839f00d203dc1a691192842328c7d081a50346068464c8c891916023c81e9039194e1cc438b83330a0a0aa46484fa1869a326c07b80eb05de019c1cf808b1f420ccc38b87311ed6207c1288fa49f430d3488c80f701d60bbc033839f011640e4397872d0e421d6c1b182510b363e846535423838a0512a10c34d223203ac1cf84b507821cc438b9420a40b1c5c9c683f9240a068c0d08c89191632e49955205a782019c045839f01d61d6c39680eb073e481481c53c184a2094c12a8259192632449e08ca6a39b07cc12a83a100ce03b41de83b71946327c04591cd191a069c25a919f0eb614043968ca507420f04902c34d2231473690291cca74b3254076803f00ee19c47a493a5192209548e853a5992a03b401f80770cf61cdc33c86e70ce21c4c9d284fb2762329c1de83b71946327ca10c3fb27194ec664a80ed04b2176c89e82830482324a9d2c39d01da3f0c64f83b7194e176c238c47107894e8601f915ca73f0e946535351805a07e4647928303fe0d2c6528201069213d4a0e928d1f9a07e40ff834b194a08041a484f5283a4a3414883010bc94a366498c8f192a09044fd5283840207fc649820701ee3254120834b0692329427a941d13f5498e8a78c9104aa0d3464d8c971fc2323c0f98ca12726481638d8f310429453e4498ca704ee14541128021229d224e9028c9502d6224a902c16b069a326c1d79161206e1c6c79880f5174e3d1c6478021240a09a411285491da1481664882630a0a07cc10b489381ea3d1c07a834d193645841d78069004601446478893192240dc65087150e2e176c0768f570e620f0c1e2837d10b212c465181bb076a4a849c7855721f2324a449c8930a0a1c6c798919aa39b4e348b0c3f907fe32240db8fdea2bb039c03b515b865e456c1a7416b82d6325a8adc053229f3b5c64b514781da17741e245cb84820a0a239c2a3192d11c61d787831f860cdc2388c9f08e6172c6515109876a0c0a87ac13d056943ae14f8c96a1b70bbc1768c9d0692326a797c0650d263cbc392801906c942a604491cca1133f8464b479f8a0a0ebc07685db20fa31ac64b8fe1191a2114398871706660cdc177847107f6327c3cf8ca2a10314141d787171ef20ccc00c86c6a0fb03b41319222a06706ec651502b81d2069c11d501b874232827dfcfbf19262c0436986fd0b42155c2ac8c9f08922e927dfc3b9038e01a488380f5191a068c8428c889e6f02a427f8b010da61bf47df85591e6e327a7dfd02b1f570e946504f4f82b601ea11dc5d909fe09547a780890022324c10b82710da608ec37e85570b413d3e12a8f2f23d207dc64792271925205e27f8dd9102d3cde05a8ca105a632747a78fab1e6e32627d5c1b30356328c2248c8a9e9f0bf41d985d908360dec1be8557078640ac3ab87349e6f32841698c9d09fe02d412a8f37191606a40d68c891946103422293b521fa086c26986d327421cdc1be8f4e9d5b3ab45494f378892328c0d88c891c57042c85d4e018542325a6f8cc8d01f6069481e8c989bb3000c0088f369b03022c1cf86889a7f043487e4d2b80f631aa692cc891a3f445c79d479f834606843cf4cdfa712322a3bec77d193206ac0d7879f99164e24644477d833e3ffa2e5c3a10b961df438f87170e5a0ccc7a782e900320bac1be879f1935172e12c85db01da0e842d085a50aae193c68f83330e2e1cc41e284ad0b96337a68fc2e91dc6112466fcc8b035606a466dcc9905523222668c64f09511e7e12c85db07424f0c95084490aae322c0d581a9193232241548c910a0a1684819821688e30bbc64f82eb1936004c17482d3194a09642ed80ed0742019c34986911f7e1cdc37e86db06fa0f1423885a109f61414648879f19464f0c222907d191e43e4666d13d19251e7e07685db0edb12c41e2447188c20bbc1758c5918b615ec93142d388e20b4c87a453f85c2) (ReplayFast.packedGroup 6 0x39c123c3a30d1908b635086a91eae1c7412381f103f207fc6478c93045a09047828c94848f089497584fb193a06761d68f54819732340dc8c990376328c0da8c8b01a20674112833509f6329c7a583b104ca1a9c065875701ca3d720cecc8d037232640da8c8b18b2316c0fc81ff191e324c16188c303c2283c4af8463033a1adc326824713d9458664a8a0da23a324a055cc6b1ebe0ff40558ca285ab051c3aa8c8d01a605c414f8c9905aa4d4419a834b194e32947de8c950bb20b842f38a2a85ab1d540b881471912323464e83ff108e1a8435386ad0df60b546518415096612ec52a42d5993a0a9414f8755191a03440e0910305aa07fc89e8239066a13ec2698ca722c214a216ac1c11916326464982c305aa40fc50681d50922283a8cfc6a90e3a0cda8b0c34d19361d546468ca1075e0bac0758f2b0666326438c81bf038e3bb4881900f19453ce63aa8c8d069a0d2c64d8c9d1942211c7779392815707140e381bb191202ac646433581a208949758c9d09f6067c19a813d19120ffc09a86a90e3a406c19b4335a5d63274068822509f602fc79c9161194607140dd8c89191a02ac1ff88471e8e1aa4029871d066a326a8b0d2eb193a0eb41fd91611196050c6444f398386071c644841519460ff4465430198d6067c0fc8c8f007e0c0464c81b9038606fc0e38c8d1912440c65180e307fa01d479c8130860307fc6498301191a06d49878c8a860307fc649825d059a31ac0fc8089191e00fc030819f01c63d341808ca3038a02ac6444301875a0c0464e516187fa067c068822525d613ec64e81351ff31aa438e8f549f8f3d7c63581470eaa323423584bf0fcd3dbe1fd939509021d4c38c4f5fa22e056c0db8c8c9ebb3dbc64a4f55880a0cda79bc28f19293cae0cf8265075e3cac2028ca30382322c88180871eb53cae8e28f5d011236060098c93067213ec89e40ab98d6038c0cf80ab191e00fc7e38075191619c40e0869f19460ff442740ab8156329c63580e31eaa327479b807b194619c40e0869f0f673ea464540ab98d6038c64c819f0156360464581c1194619443d98f2b19291ece63580e31b02322c0e080ab1932328c32883b10b16038c0cf8f5f0eae3dbc27d86630dd620a43d98c8e9e57038c1708f2b05ad3d560688525226d3cde0718405075a1e146504d81815631ac7d580cb8206021c0cf8f548157034c05f80cb18d602ac12f826504b2324c64c8c9522de070c0df8c8d1912322c0a7911d191e00fc7e3447580de066c06b910704ea09ac6498c91192a02240fb8ff901ca3cdc8cf430384c60e741dc83b30b4a328c6508c9f01ce360423a83c4850715bc181402783fe324c0fc8c8f07f200d4016802704be329c141903d1946101464e85251f970eec1a2428384be329c1298c9505063f2a10cc5010431453e038914ea2b70ffc644514f8a6a0cbc1ab5089835e509a838c0eb108e211439b86a89f7b03dc3f14dd7a2ba00e401f8041191e326c0fc8dd6999701b430382fb021a3aac1f04893873e0bb41b1480186963292148c755191a03ac197834d1936332c3bf88450baa176c1488c948eff0bac07583a100ce1cc439b8717066613ec89e8c930112097c59586928ee30bbc19947558eaa422464e47558eaa11cc0b54755992e224c652816b00d203d43aa8ca30376066c1dc80d704ee329c7e68c950bb24e3c6498fe1191e09042f38a008eab3224838877f09f605ac8758c99194e194423581af07fa1dc440087551f4520060b5913d192641c465383b121d632643288893194a1d5c7de83b31942327c2eb88009f7b1d5c37d816b227a324c0449071194e0ec48758c990ca209940d78063112632940cd80f51f9a32542ec8fbd0b4608a49648ca0a0e305ac1dd935125d51dfe65383b102d643ac64c865104ca32240d78893194a0ff465085d70efd3e8e8938ca08ee305ac87580d101a64d4411285270cca0d0c52f416b9922224c65280f51f46329c8388c9502d62e9c7a38c8f00a650745438770a0e305ac8448c9d112632942ec90010692323ca0e87709f4732444498ca51f46422464e907102d640041a4941d09f24a32844c89322b53e8e1368f0491270d2c64e8893194e42247d18c94a113406c1a68c9b229e32449e09161206e498c38d8c891e62058480091d1191d41c61dd80f500d202448b782731932035c7f28261037606d46448ca3220641c43538f3123a242227fcc19b0a0213fc64e8ff9194d42268448c8ea8870b0c0c15441835e018c3528f6b1eea3de400a82168d4b003c00886a4a87b176c076825104ea09c46488c930f3e323c5808ef30b9548de2ed92369657068ca1e42838a4a327428a8ca501b2030c05f80c101762cac63580f5286232846468c950bba094c12082830dd21cdc4224b2b8a2a329406c803f00ee19c433c8b2b0dce32541298241050650fe2ee8ca09657328459583a1074a32742928ca6965703e46468ca101b21a7c38984fb01122cac64e8783002e50fc059825d19320aa4644814f025d50fe03087b30eb650f664481a5245b0aa464c4b2b81f23234650803f22ba13ec338867b1e921cdc5958c910a4a14646538ca50bae48b2595c1f516553e9e07b8c6b007e328406c80b7073e0e841d183a5193e32746518ca7081a4ed42928fa719213f2e07b8c6b01f2323465080d90182)))) (q (q (q (ReplayFast.packedGroup 6 0x31ac0308575220a0f5c78a84111912445c0d893728aeb0e9464f88591eba1564176882c848f00d41a293b51f960e741dc8c9f194e328c0458cc7192207fc1008c930aea1564123834b068e31ac64d911909620bb441687ae848f07fc649825f03f2323c1008ca30dea30ac635803f048e336e0d881b319b530ae6528ca30eaa0d2464684bf09ea50746154cc781160ee4651839d0dea07c40328263198e32942eb830318d61d546468ccd834e3eda181c4ff04c6085c36987370dfa0c0a663c34b068e31ac64d9119096201048cb484f8aaa14dc652400f835e19d403186f5284e324c3388713001e005c3ad826104ae324464a8fbd18d644f427d85250f0632723bfc1af00c61bd40a7887b198e19c433a87130d3e213c09783f9001e005c3bf8ca7109632741d08783284e13ec6664cc78dea01d243dc1af00c61bd40018009000a00fc0978c8f0d521a8c375871d09f61e0c64e8525194e1dfe1d282651ed519ae0328c93011219c43ad8c97060332640d78c89034a331a0c6c4b5034e32741d0818d0a0a32447b7877f0b261eb20c6c4b5034e072c2358c9d05d60e8437a801506661c6438b87530e621eb42eb8ca5097e0fec7b7847d0b2e10ec180866b10f6322c0c684149077326c64e82eb0742019c04986f5002a0ed441d8ca71ebe32341a8806901ee50c47e68fcf04d632446498c990a0a069463f94269ebf1d541a84df1828e07b241dc3b5002a09b4a1883508a7f1d6438e8c9b096e1bd400a853f193a019c1d0884505d64e4c81b90390baa176c1998c8907f20fec1be8ca709f6328c3779215204a324c64c8089034a0b84a1586b903be051c0a28c97021a4cfa29fc4b70dea14fc65183a3034e1eb48a383c10bb632941be8ca70836144c21d93b507f211f229fcc9b096e37c41a5853f18d6329c020815b0bb620ea6f8c2fd096e1bd465285dd228e0f1c1d2837d194e1bbc20d84451be2146c7e54df18816181a29fc4b703961bd4037827b06960d1c63580fb1936056c7d686770cf61afc39b8f5d012637c481e853f03bd3d7637a8c9f10b20e7c1e04f39877600541369431033620023d9d42719251e2e07185a982b601d224cc6d31e921c743388333001201e2180c6f500ce1d541a68c8d1936069c7b4416b811209047b840b1a38a0cc2055c01504a20964a188c94802b328400a83a31946071c64c81c5191206ec64681c122061e2c64e839f193e0bf41d28ca70dea12dc0a8907f1faa1aa479c87370baa0f1c1be9259083616a424c8fca802b328437a80ab1922067c62d830102d6323405880151932070c0df81c71912440c65184b502a20ff48098f590262098c35487370e861d643d683c1086e10cc89385811ba61844971401599421bd418080b102d632340558c9100ca067c13080b90d7e005464481c5194612d47db85d51e721ecc0ef4f39817e03441708f368f6707147e38ca2802b02ac648806519421bd4058819f04c23dac7bc8217002a05447ad40b199421bd40558c91010e02c464581bd037e07046448c9919460ff4a2047a1868e326a0b5cca10dea0c040558c91033e05ac0da81b918d6322c64c808704c21a2237ac0e701d61bd2180c4fb0f16327465080ab1922034c068830118d61d54646834b0692329464d84ff096e329c3d0878b193a32840558c9100ca067c3d993b507f23ce405c875b0ea61cb41e0837d083610ec24c847d19453ce63c58c9d05fa02ac648826104b6326464981bf038e47ca3d9cca101563244032819f01a2327c42c82ed07821cc4397872d0e1a1c843ad91f106c6096c6478557047e324a180c7b3015632441308c991eba08b418047b39ebe1ecc0018f388f43022404580871926327c64593b50ad206fc9f385d28f1732841d0878b191206f46458087033e02ac6488065036e323407581c31932098405c87531ed61c5c0e28ca301a603447db85d507f6449c19b91330c9e13ec2e88ca68f1732841d080ab19220ffc3c58c8d02d606d40dc8c6b1916326407387a08f170ffc65083a101563244032819f18b603ac25b8151108e1aa4351871d0e6e1d0c198833722660f044228433086e004c2c084651ed609543c5484782a2211a7aec1b9038632340a78c889e9b096c8b047b3815632443d98ca300f619c433a869f225632640e181bf1912322c1fe9103270d3ce67af80ab192201940cf8f4d010e322c0de8d24902f098c40b47b3815632440cf81c5038e06ec64487b319313cae8e38c9e8f67485c64640e581d2039437acc8d0eaa31aa19ac0e500e50c060dc81c3037e32343d98c8882df0e8c65040ab88e602ac6448755191a05bc0a8833482df05bc64e83011e5505be652816f194e322403180d301a24d441128fbd0c5a147c64a85d9192e329c12c8755191a03a40cf829f1932181c17087ab0dc21bd485082d7193e1944651844508360d241cd4f2b8eaa32340b78ca719123ef464a80e91e561ade8758c98866b3ce464440cb8a320892055cc89033e31ac7af80cb01c602ac894822d9dda19dc03d416f991203440b7833525d632741808c6b029e32340da81bb0372322c8818ca3193208b4807430199120b563aa8151191905be05f802102de0b547a3416f98d605bc64686b7206505be6358c890396053c0b783008d6f07e4647803f03fe324c044819f191a06e464c825d1942) (ReplayFast.packedGroup 6 0x60c64480fd035e1a2609782d585aa445c63545679bb23d4a16cc1831912018c7b480fd0066159c134826b04ce324464c8c93035e022416c8fc71ed5159e0c18c891ed203f4012802b002a035ca1880d901f231ac646814f034604bc7ad8eed00064df22b2c183191200c40d881a30352328c6468c8b2126149c11244539f56329c292822485b31a8c7bc8137200a2c020c1cf6901fa00cc085810d1916021c16c86f90d12329c136827904e609dc64a8c991926324407282c300ca114c0c18c9d2026328c2b28c9f23160ea47a2418385b21a2465382771922060c139856683070b643448ca704ee3244032810b191609e464c827319260b0c0fb826d192a039437c80d5010e3da407e80330d963de47ab86ad1ed608cc0c183a70aae1b1a229c2d90d12329c13b8c9104e6324c0fb826d192a039413c8c9901aa042c645810d1ed213ec28d8c9d08a61b4410b468985b21a2464a826704d2324c64886d70d961d5c27d8b008eaf0b643448c9504d2324403286f90216322c0438f690dae3bd47e3868a8daf042c64582d90d1232541358c9904ce324c1618269192207dc37c80d51ed203f40198f570d5a08cc0c185570ab21b1e21d837b193d1a26a1280e50df20b640858c8b010e3da43448ca307621b1c63586d7193a1d5c27f88008eaf1b5c64e8755191a019407286910dce42a4649827119321eac2ec88008daf039428291e9191e1e7c65046c78df2042c64580871ed21b1c64e85051ea51b1e37c810b1916021c7b4868d102e01043d08ca48d133eac03280e50df20b640858c8b010e04347b480330d221b9c79886c719321a246358755191a1eac2ed8ca08d131be4032810b1916021c7b48f6b05b20354019868921023272344c40d068a13ec34446c781ca035406082710476324c65281f719761b1c63586d719391be616c80d50182042c645810d1ed200cc012802b015202d40d681a10356328c6468c99207a1d5413a8ca718d6324436b922319391b5e00a8475081a329428b83448acf3e0464942d985b230aa208cfa50b410b662398c9100ca042c64580871ed203f401881ab0eae3f1c80686af05b20e741dd83bd076e1a4c64e8ca3193e1c9421e918b05de0b0c7d1836485b3403435787571f8e042c64581ab08e63244043810d1ed200c400a82d909f6146c64e8453192608e420885570ad2328c64f83ad087a3cba229c1ab1ed203f401981f7058642a45808183074e1b2c21d8c9f1eae0dec2ab8232882308e42b385690c0e114c89342d9a01a1abc3ab8fc70216322c0d584731922043407e80330062219420882d9193e441411c8ee3192610eca2142d980661d5c2089013193a3f1c0858c8b010e3da40d584731922019408688650d261c9480686f900620bbc36b82390ba6324c32782d88daf019400a855706ca10ec89386070ace1b5a893c659081e12aa208c7571f8e042c64580871ed206ac2398c9100ca00cc08688650d261c9480686af01fa00c46519127193e10f48c582c3192608e42b385570c0e0d941778c9d08223f2a893cc8b220a113c1bd510580ca155c2b486d78dae324a432d10519460eb41d48c9d193e15967e5856510c94416809901b1939404e2068fcaa01b1d5c7e3810b191606ac2398c9100ca021c0868f69017205bc6518ca107420e7c64e8c9f081a3fe628d93b48eaf1d5c7e3c6f519413e8e2ab823919251d5e653810b191606ac2398c9100ca021c7b48ff91dea02e47b587530e2e1d5c1fc8fa3226632727d1c3f90216322c0d5840d194619447d147578216322c0438f69035611cc64880651dea1a4c39286910eae40346518fc70a0a13fc64e8ca5276a327c1a38ca1087a47d464d4fc78ca23da42d385571f8d403677a803320b232742398c910a0a042c64580871ed206ac7a94ef582160ec41d783ab1946327464f8ef527693fe63168ff89f8f042c64581ab08e632447b480311f8d3fe627d8ca70216322c0d58473192204347b480310c0e134c7e3c23919263eac85445278a3e149c3034f69a01a329c8098c9d1f8e3da405b80fd002a441427d851d0b7616f47b79239021a0f7c64484ab19463fe480751059ed20944819c03104494036132900d1931404e7b486b71f8e3da4019826504ba329c64985250ace48e47e5500da1d63da27eac1371dde4e327e3cf6904a200c411c8c9304ba1ada7b7c51d26953da664882611932096c64980311df915961db8565225d380670091169ebf06cc1508c98905b12c41d186f50e6e1d641e0837d083610ec663847c894b31ac25883a30dea20b464a84a5194a0d1c64d8fad198e19c433d874f0e6e11f43d7843b06fa106a252c6f500f60ecc1d186f50ce219ec3a78737078a0f042ea85d706fa329c20d84a50876193c23d482d98d612c41d186f5105a326c1a38ca500f63ed48a3482d98d6018425883a30dea01047d6882d101a19d464c8cc70baa176ca138ca7242a324a663c1b103663224615ce01193120b61d9804109620e8c37a8fad101a19c433d85d50bb61d3c39b8ca70f5e40341be864f083610ec23d450d80c212c41d186f50eb61cb43d78f5d06fa0bf41d9841b08764b141fc8345105a14341ef90fc905b018425886f5002a3dac962867507fa3eb464481470289091e12388a3194608042588ca703fe324c12f8089074a1bd41a3834b1936)) (q (ReplayFast.packedGroup 6 0x10040d381a11946322c2068c9d1f42409c64f44018d22100464a834d0f3e1db4651840d10751e7e3aa8c8d286a327a3b6c401192a1d546469437002a1ab4653834b069a326c3aa818d19191ab61db826d28611a460128015197205122ffcc8d034e068466f8ca2880310042adc34b19391006200834d1935100e3aa84b71919100617583a127821bd464b8067004a00540b2814507f20cc438b8f6b010e50a2058c1a307fe02c2160c3a11ff90a463aa8c8d07420edc1de8c9f19463e8425a91471949084e64e8c910582323c1098ca720fa0b4c635829119490b0612a80670dea0e743cf8ca7076e0ef464f8ca301160bbc1608f6b0e2e0fec19842c1834e32343aa83fb18d64e3438d871d1e6219ec356421384f647349d2416b994e0edc64f83bd19460bbc04581f100ce1bd41ce8c5918b6084c0fc81ff191e324c129824119b605ac3488f6b2272177436d871721f20cc4199855b0806100420285ff19120b0491646e3992a177407283bb0766329c64f822503f207fc64786e31925091e4328ca307461bd43758c8f007e205c1dd8ca7019632942eb80770cf61cdc3b640cb848e032a40bc817002a45f2432c01507722194134881722f921961dc8c9510ca0d141fc840d1146322488b86c70ce21a7c1128275026a06bc64c48658dea00d417482f505fa326c64f839f227a2d346498ca70bb620ba416c0151f9a205e07c8c8d1942325c3bfc2a3053e32243bf8c98900300fc3d0c0d900ed1df612a86751ef21a22229d14708a51d5e6528513194d1b5e64d804100e215944288c9f06b21b4633d87370ce21a7c12a80e5004a4ed41a383f9193620b4651840d1912445c3528c990aca1b44098922922051b4605a81a90a7e322a352cc89035e349224cc1af0ff9120e26684f68557069415540ad98d6039464a80ad004a0054136826904ce329c6488c9309fe2c04369871d09063274899849907f2051c0a29116890731ac0728c9504d232441368ca709fe099c6498b010d9e1d4c1358c9901c6323435281630673009400a814507f21034651865109061bdc21d83388d4b322488b80e5192a09a4648826d194e13fc1338c9316023d2433886cf1dda02a4097800500f10ce678e8c8a85b3069c89642ab85c2077a0c1c6750f15009616c8c9d203600943d08c8c804b0ce465382ab19461b446488f69004a00ac3aa936118d632540c1871b0e3a3cc433d868883070b6464e8339194e0aac651875518d6060c6448f6900c61a9436b8fc70eae40549c6877d193d1e8636b8339194e1d5c7e386a5030632247b480fd0346200219cc2ab19461b5c7e386a505b232740c18c891ed203f400f802b002a0ce464a8ca10f4232340d1878518d650c407b83b51e8e327c0a3808b1eb11e8636b82ab1946009419c8c9500564c9c890433985b232743688c910a0a3f1c352818319123da419c81a3191a1d54635907d19411b5e35286d119220b6464e818319123da47e386d7194e1414a208c9904d63254a1e8ca08daf1a940c18c891ed203f413c82731932324c0d78fda8da3060c64482d9193a0ffc3688269192a03940c18c8904ea32640d7826f192602247b480fd1ee91b4635282d9193a060c64480fd206613ec19b87191dda270c35b46a585b232740c1915a8ad732947de82d319290aae3528c910dae060c64481b105b2327420286d11916043c7b480fd1f8e3dd4044808b1926327c77d856b0556181a36bcc9905b2327407e81831912403c354871d0d461a9464881b1080a018c7b48fc71eea509c6c046a585b2327436b8ca70a0a060c64481b1080a3da407e8fc70d4a3dd236bc6d7192a060c64481b105b232742028f6901fa09b47e38f750eaf00c4044808b1e56324a36bc183191206c416c8c9d080a3da407e80e50dae31ac3aa8c8d0f42329c3ab880182a23d623abc0310ead1e860728183191206c416c8c9d080a3da428283388daf03940c18c8903620b6464e84051ed200c419c8505194e1b5c3abc0890116324c64f8273238d1b5e0c18c891ed206c416c8c9d080a03f488b8f588673428c9d983388da31b5c3688ca7030632240d4808705b232747b480fd004a00ac00a826d1f8e1d5c06b943101f231ac6468ca1029e0e847ad47578da2329c0c18c890352021c16c8c9d00c63da41ce83b7077a1a4c64f8ca30e3a0bbc20283308daf0b6464e901b192a039436b46d19f8e0b643688c9c8df3196c97246d1875e1b4236bc2d9193a1b460c18c89010e06a407e8f6907fe3dd2353c67100f515962ea85db204a329a29fc0410dea21441e18c9f06fa3022116c22d02610b5616a8c8885b3060c6448f6901fa0b641ce83b90766328c64f8ca10362022c37a83fd1ee90b660c185651dda19dc29f8c6b0d4e324416c8c95222e1b1e072807a88a70d1c65242d980620b6413484528d4f14fc63585651dda19dc3538f311ed21a243638c95015a0b6229fc5650d521cdc3aa8349191a328464d84b71eba14fc64a82d91e724e7a363cf690d5b169403b4689a122169600382148acb060c64486ad19321a2405480b50362068c0d48ca3191a322c3aa810f18d6159464886c70b4a3282363c183191203f41fc91170265169616c8c951ed200cc00a834509f6146c10d8ca70da6176c39b86fd078a16942568cd08acb09d42b246898306322407e86888d5b) (ReplayFast.packedGroup 6 0x43ea12fc269004e0ce463542198156066c00a84ff0a02329c64e80ad84da3fda055c0ab00de3274013914f18d502ae0558ca7033614d40138c6b002a0a141488c910a5a08647e780d7192602b41358b0119321b3c7a487530ce2097a148c285033600547e68341193a32840138c6b0336009437a8291191e07e4316910119360b0402084018e3a19ec8ae42858336009c6358285192220b413486eb191e3f1c1488c9d0673091c65043039e2a0892148c02718d600fc1ce909700ee327c33883b50e26328c7aa9204850b02ac653819b004e31ac00a826304323f3c06b8c93015a09ac5808c990d9e3d243a98671050a32741d78668850b009c635825f80f6051c19c91168433098c0138c6b073a3f1c3348c9d1942175c18181f7192644740f98c8e8157066c0138c6b002a09b465080d70dea0eec1db8c9d193e3f0c38d8f310156425c01f8c8f0dd632445808a0c8157066c650802718d60edc64f83bb193a3f0c38e867b0e363cc41ce86f501563244291915d004e31ac0128041007e326c647818d83f24402055c027043231aa013c01500d20634652819b0156329c2ad802704be3254136859d0b66035a12fcca1004e156c27d825f193a02ac653818d194a066c034801507421774365827701ae0edc1488c9f0e620bbc63f4027880232440c68ca501ee325465085dd04be32741d08755191a009c6448403228e1cd437387ab2459009e2008c91031a329407b8c951942177412f8c9d074203642ad84fb00ce1d546468069004a068c14291470e621cd439687170dce0ccc16083370f56004c1778c9b19321d6c64f8053004e4c8a142c55b0156329c2008c910a3a328407b8c9501b2030c27d825f193a06346528755191a005425684b519460a1412b8c990bff196c253933309510a160d183a100ce0a14389875b00260cca142c1a30bba0e84370876b050a15040eb8425238a0cda200c25f193a06342008ca48ab7097c64e818d194a156c64885ff080303dc64a8ca1080610022ffc25f193a0634652855b192214040558ca703361d546468069002a17fc3658c9504da1ab465080d7193e0e841de82ef19460ccc76687ac8d97324412f818d194a066c03480150d96035c1098ca08d970634652825f193a14040558ca70eaa32341398279192632645808ef30f5517fe0c68ca50baa1674a1f8c948b3b02ac97d8ca68ad7014c7a3455b8156329c0c68ca503361d546468069002a09dc89e91371656324c647855b01ae32842b585d50bba3cda2b5c755191a02ac6538ca1077a328c37a808904be32740338fb704a64c9c64a455b8112097c64e8067031a329406c80f7192a3284129824107424b8212fc18d194a02ac6538f39192a097c65085dd0ad61cd4373855a8ad715ac0c68ca50156329c79c8c9504be32842ee80e50eaa32342ce8fcb28721eb42ecd43b191115ae0c68ca50156329c79c8c9519421774072819b00d2009427d8525192209542b586e50dd23de439b821703e207cc6478051006e167617a82fd0b3a326a2b5c0ab194e3ce464a818d194a097c65085dd0ab7156ca1c8c8884bf02ac65383bb031a32940cd8069002a035c3aa8c8d0156329c13c8c9904e6324c79c8c95031a329413b8c91194217743d586e51ef23e02055c18d194a066c0348025015613ec27f84fd1922327489e8c9319421bd41d285d704be323c02881f9006e0ba417a82fd193620bc64f425f831a329405584fd193a13fc64884fb04be0304941822484bf063465280ab09f613f464e8ca10bae0e9437a84ff192244f4649825f03361d5464680150692326c25b83c50aea1cd41d986e71f9a172c64a40ab8156328211dc2591ed502ae2b58811047632740c68ca50bae1bd41d7806703361d5464688450e621cdc38b8333066e0bbc1fd83ff193e328c64485ff076a02ac349456b847632742c5818d0ad614b22cec81f193d15ae0c6856a847708ec1a0823b031a329465085d70eaa32341dc8ca3096a167425f8c328b3b162c0c685e484770634652819b002a08ec648859d192a03dc7e6459d847632443aa8c8d21d632640d282e119420e940c68ca50bb209ec2c58ca10bce207440c8f2884770634652819b01561d54646823b1946069c2ce8c990d9a325407285d90d961eaa366c23b19461d5464681a707620634652819b015601a400a80f71f9e1e7c649459d87620634652819b0eaa323400a902b192a09aca18423b831a32940cd80ab0eaa323411d80b5034a068464c8c8b150e3efa11dc18d194a066c0558755191a167464a80e50bb21b2c3d58c991f5608ea365c065031a32940cd8069004a1b943708f792142085c8cd8c9f03e2323c17e8051006d16760c68ca5033602ac034801501ee3f3ca188c9304d6326458086cb0e42009400a86cd0b3a1bdc3b6459d96021b2c7ab81f705a208cc2ce879f9f8e42a2366c025002a1b343b6cc8b1e3a10ec2248c9f0756436c3d346918742077c96991468ab71d5464687ab1855100612a83a10a02451c39887171ef240ba0c6c55b031a32549e08ca10dea1d546468401191202c61d081a302a20ffc05880130ff902c60a880b0831b1d5464694370d220634653469199421d5464680151e721ab464e8fa1193d06361a68c9b19421d54646834b193a06347d08ca31076327a200cca10d221d546468025002a))) (q (q (ReplayFast.packedGroup 6 0x943178039194610244008077191e01047729101193500e612a802718d6001c1d68039034e3234889915d0d12002483186d28073001c06c802718d60184650901500064572008d4250156325401c8c9d004a00540a293d9028e001c06c80c3004e31ac03082550196141465380fb03c601ec3be86711e9250bc10a84a90022196c7b58c99035650a2065c0ab192a09540138c6b007232740128015028a4f6400380d90cd102ae615800701f2323401c8c9d004a00540a293d9028e036406180c1004e31ac03081a508e63244130905d191e02ac27d85050a02329c65285e32866032c64d942d1f5a327c33a92150f65032e2779365109d02ae00380d9004e31ac13080f9191a06942b340399942009400a814527b2001c06c80c3004e31ac01c8c9501f232340bb877f05420a9c6488c99257609840d284fb0acd00e60138025002a0514003827b02c603ea003c0cb193a05f400383b9198e328a003c02718d6001c88b80cb193a00e4648817d000e32240d78c99002a01bc8838c9303ea19c47a48f80800f0394650816b0196327403780ab0072324412a802718d6009400a8145028e07d43388f491f02085410d8c93000e13ec04893b52012035c64f8c9b04e6099c65341f5804e31ac36380aa81cb032c64e834303ea32640be8ca102d6032c64e806f004e31ac05580391922039400a81f7191206a40d88c8b1946023c81e9117194e11d403d8ca5068e1b5a0fbc1f519320fe4650816b0196327401c8c91015603940138c6b081a328c70084b1094a1df464f87310782114c88c41f582fa032c64e81af036617620becca102d602ac01c8c9104aa009c63580e502fa326c020816f0d1a19c4008900682fb07d4649809102d6032c64e806f015600e46488255004e31ac0728061002a05f47b5808b193e0ecc06b8273194e07dc27d8dd883ef032c64e803919220d1c40884ff194907d60b580ab0072324412a802718d6039403080891ed605f60138c6b015600e43be8c9082df01048ae416b994205bc65180ab0072324412a80e5004e31ac0b586a51932032c64e806f074a0e7c6538c9f012640f20b5c0cb193a009400a93d9028a10340b78ca28197328419780ab0072324412a802718d6039400a907d04260e8465380cb1926024413980d700d632240b587bf00c23dac3468f790b4905ae0d781f51931032e01c8c91004e31ac05582550742039433484fb20fa329c197821303ee032c64c827902d607d46449055011e024c6458c9f035a0bbc651865b26261df42ab86d90e4608cc0be836483eb09e400a81a91916023c8ed80d682d700e464881f701120e840138c6b01560954072806102d5032e01c8c9103ee02241d0802718d602ac12a80e500c2032c0b5cf6b1ef20852065c3a1004e31ac0558039192209540728025002a06bc64482150da63d24338909100f600240a3814507f2418a01cc0cb04ee329c0558ca104de324c04482751932094406380e5004e31ac0fa8c8f074a03940138c6b02d607e4036802718d6009401c8041006e326c18c8fe283eb0224030803f048207d403b86710cf21b5437390f91f2a086414082cf0b221d6a0b5d4210d19032e650806d015609ec0138c6b002a032c652819b01ae05ac3718c9d05a6329c1de83b71946327c66d9205080a3f549c68005080105ae652816b068232720b5c4fb073a009c63580ab0bba039400a82d3194e0ef41db8ca3193e3f0c38b871d0e6219ec8a387ad00f612b46f88c8c819702ac0658c9d02d613ec28a8ca7043a009c6eb8c6a843b176c1d0802718d60394338867b0e261cdc238416b81963274055827b004e31ac00a9137191e00fc8ae86790dce4ec4112816b22f9086612985ca819714640658519002a0eec8be40ab804e31ac64a80ab194a08746508219192209a428c82468433328464a821d00de00541428219074a0e7c6538c9f04da024c06b4219992a086412f8c9304b6328437a802718d6018414880891ed63de45804291992e0a4464a428584be324c12d802718d6325c65086f5192a087410c806101aa0e741dc83b30776328c64f8ca7050a3d7c0d88c88850b156404486930dfa104212fc25f192908769938c9d0156329400a8ca1043a324c0488fcd19220ce42f18285194d087610e8c9f193a328499380ab194a00541808c9104d244fc8be43018432009c635825b1d66325c148d0350601087664e8ca10742009c63586f5264e02ac6528061002a024c7e68c9105220ce4649828f208e325c1358ca719320c04a138f7904390ce600a91c91f9d0a46993801501263f346488c9d015632942f18ca719420a16131802718d61bd4911426790b22144176915d0b1a19c4383836284bf099c1434219815632948238ca7043232442828c9d043232440558ca5208e329c131801500de0d1c6508c9b050a3f3c1488c931946022412f4291802a01bc7e78c93004e31ac0208ca10dea086464884fb074a0a4404993b501ae103413591170cd601d2148cca1074a1bd40138c6b002a327c42c857505da156425684b706c6323439181ed0cea051c7d6428587720ecc6518c9f0116097e1a38c9b004e31ac663850c843313ec00a8269264e45f2055c02718d6066c05584fb0432324441686eb1f8e323c01f825f193a13f46538077076e0ef43388c9f19461c4c9c68c97080a) (ReplayFast.packedGroup 6 0xada3c2c32107251dfe3058d328efb089437584d109e51db61a183508ed70d6480483568eaf162c3db44818b0212022e7c4cb234a14a413b85ce8eab088410247258c320b447c987bd1e111c6e22e817b2555173e1de85ce88270d0c31583cf08251c46304922e8dfb153c2f546f787a249fc80c466d8cda163c2c9827f16dd19b63368afe8deb1bd4627859918a51bd62c7859318951ba66288c570b1a3152373c62b08311b962bc858715651b7e83a8450849f025c23486df049d1b8e2dd908e8dc318a415993f5056d1b5e2c494188da70c8486e46d1977e10bc49946cfa80a17aa366c0891e8517862f0888d195514262c991250f721422181c2b5056e09d418146cb9bda360c0a78c7c8d8f0d7c3a4855c8d6f0b3416246a58c8a2a92346c047061a1c4404d4689838a12a2341c2d10cad19ae1d087848cd3068c0ed45ff82ae407a1b7c155269902de1e8836f22a60fd205ac4cd016e120c8b681fb00ae02d22fec625092617be2e2865c858f3c3c3da86ed0e8e17f416345e1812a22346bf82491b09176601080310255172e07880a48b5f19143bd45ad8a9e42b22d2c3a92219167605d80c503d507ce11481f28b2314d427985368aeb199c2fc84e28acf0c2c2f74565a1fe4b622add0c5033114fe08393428a630154051450d87be0f7476345058c4e197a252c5890b0a2b9a00fc031003e0842240c3bf0bbd11d62d5865e88e716bc2d6447186164662229c5f91d75104615d812305390b1615d90ca854f298430a82c5054e3eec529440386ca088c200c2bb2196502c16f438b80b601440b9437b88d21604333436585762f02153c2a705890b56110923922010b4e1a191a4859f4c2482a42c58c2229b2153c2c505a60b3c2d882a705aa30642bb858b0be60d942f087890eea157c596822915c90d96572827f16c10c061cd839705ee0dea16ad0690c2a294a167c613182e184c30a82ce85a7185430982d5054e16c416942d58c2a184c1698a610c1e14d429e830105aa0ce624a82dd0cc10c068d3888e85ab17142e3819b0a6a185416a848f14a50b5606b8a53097e03d494f42d3982e0b3e8348bf0858b16ec3098a64854f0b1460d4291961a2bc41df8ac485032f3c140842f08622eca142c93f1791090604983b5223d00460088ce919aa09046704281979e2fec5e7842d177909be6d28d4704cf052c642426388da305212fcc1b17ea309a12ac1b5187908ee11d89451242107c498424d83824b02123c2471a1e056463b424782a60534639423b846642ac48b42338856245210ec6030569086e042825304863dc210cc45b0af60d7c1c59154842f20f44a380d6842b01b40c642138ce24f520fbc58924c907d62c4809708d209320f9c577252105f619283f30c0a43720b5c58b2701058e34c811881cb42b49d740cb838e12a205bc36f0ae502d605080c11df208e2057c6430c1a4bd203bc601056501ce1d181b30eb500e60838f1c804f03a411d40259aca06446574015874603841c0843d03021acc35787250d060d84004809a8023004471682451c21004612482431c1d003e0759056800f0044644802718d601dc646814f0072001c06c8025001e325412b8c9900f642ec3388fdd1915003e00a8c910d6e001c650801519220044644802718d601dc646814f007202dc05980d904ca21ec65380750ce2003c3624015802a00e412a8289192900560088c89004e31ac03b8c8d029e001c06c80af191e01cc33d87370072096c64982611932098c6538ca1016e030c00a85d51dfe1eb41e28ca3095a17fa057c03904aa3d3203bc00701f2325401c8257193209548758c90807300e403b8c91016a0044644800701b2009c68f8c6a80ef328480d8c9d004e31ac1d183a51946329c2928864807301dc64890eb007101de03b8c8f03e6416c03b8c8f004e31ac01f80ca80ef00440138c6b222e039464a80390022322400380c1004e31ac00a80af00ee06c40d18ca3191a444c0b186710cf63d2439b816b193a41f47ff8ca682d7001c0088c890346323488981b1194606a46458039018602f405d802718d60094849816b193614fc2ee85db0eae15920b5c05f05ea00dc0f88ee5042e102c27d900882c7001c06c80271a5501de03b8006815f0044644800701b2009c63580af1e7503960088c89000e03640138c6b01f232340d18f3a80ef03640138c6b00c21d6c3534039993200e403b8c9081971e84003407780ee021c6458025002a061203bc011191206bc00380d9004e31ac030875b1ed619c435180cb00ee05bc64d40cb80223224003802718d6009400a9113191a3ea4a144077802232240d7802718d6001c06c80bd0176009464b82a5031a323c01f868c807300446448c99035e001c06c802718d614c416a8011800e009c635803901f232340ad8473192201dc7a48f8119261d3c003803901f23234650801107f203640138c6b223a323c0f9905d24063e9c05982631932329c984865b0c9e328c055c4b5090101de3388007007203e464680d9004e3d3a01cc011007232742068ca3004e31ac64a84731922001c06c877d0e6232841d184b107820f1422991472232176c64d8ca5193e329c0b785130da100e600883f9007219c43898c9508e6324412a8f4919420e841988019042900e60138c6b192a11cc648801107f2001c06c80bd0176)) (q (ReplayFast.packedGroup 6 0x68c07f8c8c826f09a489b834904ce321428e862d09f6068c0e5812d053601440fc8069122a0c848438c411e8e02ec7b79101021e03f4628857319121bf444781370d521a8c38e86bd0cfa354c65f85fe826f068c3c68d5f026d322607581a319120524646c78d1dde2162620c2bb02e1216633e8e391d163a641cf88408cfb0e8464842698692099c128827704ea09a464680eb0346018c25b80b11c723a2c751808905c20e947a091ca84cf0d2474e83ff0536356c68986a90e3a4e3475281cb025a01440348c41174e3d1c7be80c11a0244dc33e862d10b2099a620c1f9264608440b884ed06420a946198c510c0e4e041ef8c4099273dfc67f4c9187fe0cda647d1651fc5323672b80b11cbd3216642891499170ffc7ea4c899a96356c6a98d4304ae02c2642d20b0692457a63fc4c1037612e263bc3ed1db910fe22d84c90b1a10fa639d2ed098131ae321845b281d31a62309280968b18fc3228b44845b054c1164c6798ce06a40d181af1ba9319e63381a1035635c2633cd671ac1316e75e8f2d05653166210909a98af18247c54c5580da00dc11283df252d31461db8b4d231a0f7c7b74c4f876e4dda619d13d0c5a21668d08efa8fc7024490e46c5810e3f4231cc3fd0f550b661cf80eb05b23fa2243c9710a7225b219ac38506691146034804f27e50dc6029832c85bf0f5c20b417982f218e47e0816105be09d41b88601056d0dc60bc82df04e2505a0dcc1b903d50b7e07a81b903d603d40dc80690456035c68e82de84570dc411543ab87a20f7c0954335874a48da133ce3f1a02090c72f422b890e114208bcd4718ce31a400d90851bce040414e826719e6010c0c98335022e1a5434c869b0d561a0435e83ab059a489c718822b1c8a09ac82282871bf203640d08f3503b64f6c8ee84611d9108ae02180df048608aa1d5c1930202021c73381ab207e1ac4718843b223a3af477b82731c8a388c15980d101aa0944740868501be019431780b909560ec473e433582ae05646fc8ee1190909be2068350845704040c98fd6803708ac722801b0d8a351c6d280ff1fda3fac7bf8e1300b232141378e71066a0d763398f33243108ae00d8f610539006e14e8d4719e6010c3628da501fe006c72280f90fc608ac1ae8e6720fe1a8479981170326379c83b801f05120a1c2a78f9a86bb216431482b68457051c5d3826e8037351c6798043010a1b146d280df003607ec77b8efd04e603441288e671d0206bc1158de70326313c07f90111e9508ae3628d471b4a03fc0c48c4f1eb60eac1d88c54803733cc06f827b1a8e010c3628da51c62090c61981931bce41dc0da810f031210ec6278c510d021c8c04e837d003603d40f590e3097211242448e79211a39c41a68fe7069217ac81484ed1ce61e9487e91f880371a043628d471c6230cc0c98de7036a41dc6278189021e037c0218da501fe018c64280750ce219cc34f8f3302360f8c00d84491cfa06c48f186f5026239cc1d883f91ff23a0200dce310486351c02180df013a0df404280ff00c639e48468e711fce40a44f689ff04560d7400d4c559cfa112473c4c5199e619d4628887b1909314634c80ff0e2e06d407a81eb097248642248e711cf20d2473983ff2719313e0a38f7b04dd30ce12180df1a8e010c6d280ff01321a0434c8117028e400413746c59a8e369407f8df902921b146798043032a045c34a869f0f191b1614e826780ae02840788df91a8e03bc6428155007a03cc72280d904ce36948428de70202063c0d081171e6a1a6c17086771cce3dcc1548e2284cf351c0778c85007a099c07f8f9901b203c403a8df90ce2068c3624c2b9dde1eaa37ac08904a63daa374c6f50dd1309e044808519b930661fd83fd1b5d30261cb91ed07252fee5fd8ba10b122bea5fdc5870b0a2b125f8d2cd15f615f462146c7879a05ec3634bcf89821b3c25c4bc9876e46325e0c629091219825ded3eb0c0a433a2d7c60b0afe16ba24dc60b0935156e0e08188815f05ec32280af0966156a381c57f0ccd06663818198858f0b441634b79806e136c8ba47bb8a8e47023a6c2d10e011d2e5f2857b16f11bce23782c68bef1d343a586f30f7617da380c2e50e023e225d9c6050282044220cc62f08310b1e0bd845d058d106620c8b6f843a09d43cf4b61810e10f41d492c4965b0eac7ba4b2b88c6497a2fbc5f7266d0b2e1eb90f1090a0b2a580c1d526212bfe7338e410bb639aa573cb770aee2de2559cb530b322d5232ac1d50ca904ee09d91be950f0f5c24b92130c4e0b2a130c26104ba385a532c3d724a108662d58ffa824b0efc10c411f823e049401b47b383421eca4c5c58325510dbe0d0836e846710c411940b181d602c2422c0eb10890dae1b5898a94a7116c8aa4a0d81124f820bfc1ab02fd270e1d391b4927f0dfc4494917874240da48ac0511fc51ab604986ac911f196c99d488d89a64f9243dc0db20a5219601d93d490b309ac9804851829a4e5a427c3fb272920ee0c7938a8c3718c430d482d8c4e502240ec3cf27a12066017911a87cb15e41f245638c86158a30dc6110c35205e19290ec864711648a4409f813e0c8a400d1d326411efe2b685730776486a3dec0f121391ee607880a2849b112412647b580b63c2a3d9c0dd1ecd1eae0d493ca8f4f090c9e647a184e615a411f479f8c06) (q (ReplayFast.packedGroup 6 0x5320dcc12d03464f8c0d88ddc829b01447a386f9097e0d3476c8f7d09f60d240a68281198105360a68c7882a30d3409b801b20022e9c7be80511e8e0304034819b226e18b41a4818d03721e3429492391082181c08783df01ba04b407e84fb053e319c15f87b90bba2e9c0288f47018244dc27d829f025a400463387b91efa32f403180d903f21e9411c814d19ee086c71a414d829a05423dcce4b029a35023d2c5bb25ca12fc6ff89688f1b01447a380c1226e18b40cd8069031a17fe982826989963f8a0a8c26907fe05447ea8d34829b053413442bf873e0e846a78cfd1c0a06542ff8f910f1906e600d80511e8e0b3406091370c5a04b4088c2950569006e1a6813703360d2402881f900d2051c08881b923de44f41129315169a179c15f80d101aa094429b885909da0c841929165247203f44008fe11f720ad400d935303b21ee43d285d70bba340c7178d9b1c9e038433e47a583b203f42f381471d5a12b40c4843b0f4a22d405483c50e621cbc38b87211332368c6d082ef138643dc1c08cb6933304cc0d783ff1cc922d609781d91b463684033808b1f3a0bbc0458d9b195a13f479147a583b21a8435487210e6e451c1e280e119ce336467587a519c920060fc8069069a04dc0cd81b9057e2d348f785e70a6e459408888008957197c2554801823a31020dcc11100fe0d3409b819b069207e402880690c5a097448a81b922c91dc64cc89a70842266a134c269025d1b9e210842b14a915662ee8d630bba365c6868d6d195a364c16ac18f002906e615d811d056a05c481e84b9037109769058fe283b30e841d2839f1d35006e1a6801b26a504461a68137033607e402880690221067e50e817f8842287a088c2110272459206ec01b026e066c1a4805100d240045d38f471efa18b406c825d054603740888c6702fe1e340a48cc30d461af40ec8233116a067c1ff82e11ca908ce31691bf05a905fe63380ff1bb6381c6fa8cd31bfa064c0a683ff02fe22d47ea8df30dce0f5c70591a1248d04461a48137003609740289001174e3df40cd82a301ba03fc7a380d90c5a01a414f8ed9031a044430283d507b614a442082331bb6381c70581a9191508ce0d1878d02921a8c35e8cc3117e08cc0ed40dd9ad236546598d790342055c06e82e11b660a7c6d242a380a218b4034818d021a4a5c7f1425da0023df40fc805100d2349c69b80070322097468a82a31a8d09760d08d51025a040c1ff81511faa22d46ab86e707b64c8a0cfcdb307fe3a2200dc91504ba067c15d801a8a472a4c501827f145909760fc8069026e066c8b2810f09da01447a380c121fa44da0cfc137033607e402880690a4504de09b819f04ba3712291c10b191d09761518e7e81bb063c08080dd00863cd20cfc0511fc6156413b81f9169a147427d85231f7a223c1a4829b026e20041d0805100d20c64190819f0122459491c8c55108e332c68c8dc11b3235ac3b880ed0e2a19fc12e9087196909760218193221d067e192831903f215645a684fb1f7a223c1a4829b026e20041d0819f011e023412e8d191b8236646c58d6b196a1dc407680430486064c8ef871484bb014405d8f47005607e45a684fb1e260aa4151813f1ede0f8421d8e33190a37dc72d8e4d01d609746284c8581da094c73d8c51811a020c04783a100ce1dc438a87170e423dac4e1838119f206ac662419f8ab207e45a6851d1f7a223c1a481371002014403491651a7e459418c8b4d0a3a13ec13b83a100ce37046cc8d8b24723154423808b0ee203b41298d6b0e2e3dac0cf8dc903560ef4255865b1b6d15667de888f026e01440fc80690bce321489e8225018e03047a38211057e13b4192938122ca48e409c8dc11b3237346c585590bb6314c607842117c930ce2ed8eac911f2104447485985ee2162447c2f703f20144642913d044a0354108885986424e041ba484180a201a40fc932318a20c847f148019b7e0a8c73a4267874a176c1e2413785360d2402881f900d204dc6ad8e9d029a0ffca0982110d520c64190871d271a3a949918c3318a2482c9c09225044904de1a481f900a201a409b91ef227a089498a8b4d018e030406a8f47028e084418c8321270245941ba80fd04ce3a8c72b8e391d160e94076867d835e2102133c8590742018c35486a30e3a0ffc9c68e3d1cb63a3c0769088826f13ec13381370d521c7433e4137990a147409b829b00a207e40348801111e40040a3821119120ffca094c89908e34a2447cd3b01fe053442cc3ff026520061ff918884cf321428e822309f604dc14d834900a207e40348e091aa603d47f0814d04220c641908801108e37ac44781a91e961aa439b871d1d320e7c2b980ff029a01a413383fd10b1223e04983b718aa0dca133c0ff029a01a42b98e9904ce216675083bd111e06ec84f885901c233fa447cedf111e33fc2ea941a84cf05341334847811e459408790fc90030c8418c814d0c5a04b40488c4f22ca43f474c82b5021e0e7c81e8deb1b923a841fe8267887a12c4400413785360d240d18267026e44f427d88470f1a1aa4351871d0d7a32242ff81951925322627d867c908f354c1d0884704d30ffc8cf41378692099c0e5812d053607e40288269226e13ec6428137174e051c108817106320c8414f92090baa16cc9978375191241c46a94c8981d6) (ReplayFast.packedGroup 6 0x1b42aa88150c5a0b52034c2af0c2a14d4037806906a20c2475c880a819b02f418382ae817b0abc1bb88210a6a0f7c2a9880b098a1fb440d80cd017a0a3c15f87c300de01a41d786ff0ebe0d44184909487bf0ddc1ef855110410f7e1bb882100de01a41aa8325057e3fbc3e187ff0846200a1bbc2bf0f860ddc8e48613103614ec319879d0e0a1fb41d7c7f700d601a413f8c7523c10dde1bb83af00de01a41aa854f10150ebe1bb82bf0f86202c192842f0ffd0dde1bb806f00d20d421bbc30913c61fb215fc2bb057d0cd6321936a86230c2487343078a92203a15fc2bf23550b662628dce85af069c0ed42d589a614ca15fc62923510abe037806906ad0a96037806d09a616ec92542a3a3721814863428180da01aca014269824e438a11dc06f00da475c92785350ead086e1e8831f07e9076626881f909e506be16e93e6831b4b4456c8421159505a68b8877724f105464e489bd08ee277a099c08f246104be0839026822f11141da931e8153467c0984025896a0b6200ac29b0029006e1d78336802b054402881f9044a03047a39315003604b400a86291f5d00560fc8151169a44f4028822501823d1c108938109be051c98a91ef003604bc01283ff075e06342a8854f0dd2005417590370e2a1c6438b870b1dda1cc41348133026a001405481af062235246a0842b04cd00560a8805103f208940608f47042206342a7812f004a0ebc00d83ff04762d3489e9381028e094498a91ef002a3dfc08b8ce31ca2392404280e10931045e52f866d1519009601281f902a2014411280c11e8e084498a801b025a005415d8169069639b2012c12f0476054402881f9044a03047a3821104a2031c5a69315227a47bc00d801500d206341a5854f0576086c7bf8c2700c6045c0128e4319de06bc19a412f83f205445a6913d00a208940608f4704224e0426f814704a2035498a91ef003600540c6834b05023a7c72c8d551d1a38ec74980ed01fe0fa402481af0cfa04bc0ec86a10e1609a418982e906fa0dd2140c3ff05460a047438e531c6e3a5c0d780ed01120e843fe42a3a82604d40d78d4c85030bac35086a90e161c7413493931ab906360fc815100a208940608f4704224c5400d812d002a063212ed1bf03bd08ee0a8805103f2089406093411e8d08ce305860d17b102761cf838107823e3c04e41df981a4fa2014c281047500966a28e6315fe39941ff83e91775006e00a8051004a00a40ef801b03f2014403482250272084406390c109e1077e014802502a207e498a801500a208440c6c2bb02d34d3c2784151802a014400d414da62a03765a68684805300a42a78914805307e406e822501aa05a425680d103be18a431784a90c460a9430086030052031c5a69315227a47bc012834b002a05348738150829b15549c084ad09520a8c01983071e3a0ddc9f5814d031a09742588fb904650a8e2568069054605460c6815109623652151c11f07e50546256815083bf00a40fc80dd262a3ebc012415182a23692014c16903f2037411280d501a2031c5a69315004a005402880691e26057c1578139027e08448608037037200a42558665095a34e4454416983f2037411280d501a2031c5a69315004a0054028806902d208442a884eb03be3c4c1578139027e06e401b8029095612fc33288a914aa108453b41df804a05a40ef81cb1881077e06e805103f205a41088b4d09be47bc1a5801503be3f846bc8d6d1a1235d46be8d7301da012417583e904ce430c18841df9b4a363c07681df0e1a1cc41338daa83bf36846cf81df1a1d09a61f480490621077e02482eb26d905a60fc80dd044a09445a69315227a47bc012834b028e00547dc815f02d210641348da11ade019c15181df1b8e36546c48db3075e03a404481a51e7d0a8e6ce82e11b1d077e07583a100ce077c6c88db91b5a361c6da85db04ce0bac044872d105e1d6c6d893fb18cd077e07581a503be1b0435c86c30df61d6c39b82d7011220441e285931b1909a623584bf1b420fec52a40dd80a2037212ec46b0966225a119cdc71ad236ec6c48d150ca20fa41618b2684373aac9d141b98c0e04de1ef8136831b370c6cb8c331b9505466198daa829b36cc6c88c331b7104de1ee8036821f10ac52640dd8a8e3f8a012c0511e8e030489b80150037457c7f1401580a201a41a681370336006c7a380c1226e18b40c685ff029a006c0288f47018244dc316834d026e066c03481f90692063407e82fb1efa400406e82a3021e3f8c15a84ed2416211c62a923910821be46b78d651b4632bc6d3802503420052087c34d026e066c028801b1e8e030489b82a301ba0534316806906922e9c0c680d9018602fc7be9001046605440dc810f04ba3dbc1ef84c1094506e61a6888e821f0a7c0878db51a2235c46d78db11962306402181952131043e25f829f01fa09747b7810f07be319c2ac81b9043632b46cb8d931ac60b54686421b896e0b8410d8d171b7a055c348421b85c2095c3d687350e661bec35f82d703ba077c6838934837335b46ba8d771af6358412b8067112e0fec5b0415180d201441a68137033607e475583f0829b006c0288f47018244dc134834d00a2006c7a380c1226e0d2409b8069033618b43c680dd025a063407e8f7d200214a4303923910820f5408783df02a20ad437c81b9057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b405b853512321de496590d11287128426089c91f612466248860507e1216614b82b68f9b18b40cd8129024220041f686068a5b02dc8bc852d0a6a4ca42f5452d8c5a12442098859016e066c29a86070a5a194411082b904763cf43e648598922066c26b89188ef30f4430346e78fba0fd22d9c17b0ef114b61938359009e0fda248c0b70a5a124437385b30b624d8a2d9c859038e066c9b185b31285216615d862d03363c647d782b3038a088c42c85b326c5250e2da885990b212a2373c52d09221b9a49ac01506a51b9e25c84a68d130acc0b282b8894f1b9c5208425148912463168535068604fc24884a68a5b02dc29a89c9126a18c4014852d133214b405b85350a3a1792296c943126a02dc29a852d0d124b2c06546898c5a3c6434482b88a5b14d405b83430a5a14bc2d885b513ca4d1ca0149e58686066c29a814124ae20024a1c943126a18c401449e1803e0f824e4c5b30bc9250e4a180b726c614744ccc2210686066c29a925703bd250e1a18535248a14ba49ac6d1016d24ce011871492474d8c05b49198c0a13543ee83f0922b066c29a80d71f92179a3eec1290fb922d626b860509aa047c1f848418a4a10523ffd2f905c91b460cd8535100514a636884210852248a1a0c5b3068214b2163c2c717fa10c449942c7884a4b5205bc6310a6e0b1c05b8529092218bc29e819b11ae0d0c2178a4d079e20748d781410ffd14a605b853d14ea14a421888d68a530b1c1a1862f0a6a04fc253cebf244246fc1eb8529094e0b12163c6310a6e02dc29e8a5b058e10a446b46ff9fc6154a163c0b70a7a296c1638609033625bc2108a4d0dfe049c4548a6926de28544208477152922a62fe881909291bce083818a877b0ef413680d6858f02dc29e82c70de602dc29e860914ea296c20f8a4d024e28548718645108211b45344841a1de438c51d8a690b0a2102379c0b70a7a25ba163c2c717f210a44a142c78862109449740b78c6214dc05b82c7092218bc0cd8535068622a4830881d235e0c5c0a0803710021bca454c8d1085e291a44bc48524dd124609f819b0a6a3afc1a18605244214bc248848d0446035c03f929e849f162412747dd824200da163ca7b058e1f7452b42c7858e02dc40c85fd0336125624a8858911f10a42108918858f295c16387dd88522342163ca83144a25ac3ee8a6308ee0b1c50847dd83361bfc2108a468dff0f4487190e725120c5c08f46f3844214ba2dfc1370ac902de53780b714fe25ac30485bf142219142128a57144a2cac21882cd058a234236bc13902e5154e986931c816f154c4478a6f016e1b5c379853b0c1230fc5b38af50fba2ce2379c4d3051a225a36bc60916762dac62489e515f2191458082d10dfe1bcc36b8c2121d22e7a452c34327bd1f762c1827f0fb9223e537842b148d154e53788a9016e18c43048535114a223c5cd88b50a762ce42c08b6713c2154c57a48b58c122cec5b589e515f219140ea85891fa610941668c0308620b144a540b7972a118c22b831f016e272a454ca6f0a6a229445486310a7630a2454c42b17ad22964468ebd27fd223e81d888f0a7610945ff4897884a295a447c425180516fe2bb8a7c877f041c095438f877e0e3a16fc48505bd16f62de85bf01ad220689d823c8e93182c8a543cd82f60f343a444bb88c6315a24ac49509751d263a48d2e860f11d4183865c8b93172432f4859928e035a3ecc1270fb1214e0bd8eb4908f189440086069087049c3eb4841879a1c6a413c0c11da5208606180d303c9127624e80d69037206c410838106fe33b2410ce6f070a33c240dccf31cf20e0c73845ef8c4e12742f7481985b64da240ac61518ad203e07980a480d301a48ca47e380d21f8a099c06902650976034825c837301a40dc413780d204da0efc06903bd202e0348b788f6b01a43da411f80d2047a401c069179d1efe03487be8d9f01a4367450d80d21432120c0690481200603491f68fff01a496f456580d2159210bc069042d11ce03484728ffb01a488047f780d24e6a3f6c06910a51f4603490c08f8701a485c47b980d24d823d2c06926451e3603492b68eef01a498d475780d22c1a39ac06922c91c76034916e8e2b01a440c46fb80d2448237cc069220d1b0603491228d2301a484f467d80d240f2336c0691d8d035e03480d6806f01a401b465180d23aaa2ffc4d9256515668c985de8aa709fc699427184723d94138865e86cf12e4260836701e23fac60480231dc50c1e1838271040612649df4307a0920c1c9bf416986be05a22a5c03124cd14ce9f7841b0dc51266301931f022e4132211c5c3046d10663098c56882f181c1f9c0691fe50f7e24484b8875f078c9af437789121972183c4d925e505ae113816a85d716ec8bb42d5892e105a15fc6431d850abe18d83ee854b08849744281820a051211dd30b02890336175830c817b31b40a985e080df16344c5406d87420cc2035c5871f0901a615780bd101e01a42a5882080d302f415780cd0a6a01bc036806b00d20a944019115237e18ac11d8533104e196c140423b80de01ac88a91bf08d608ea152c7f71102445423582a5114a1ec41688842854b445415f91b1091e0a12066c547101d01a60668069055e14d416a8281102a0b341528791104d0b5605e82bf08521f42066c0690c62162c15780cd00de) (ReplayFast.packedGroup 6 0x259a594c46908ba28ca3b8c771136a11944d1477188ce11a45bb452da41a14b43b84b0792d611a451b4affa0a242d47dd4af597ae10846014aed970a15ec6074ae7917611a44864a8d863e0e6a524c42b084a2ee24c0ca8d08564b6a494c5391251250e4c08942890f121c3264a458e6a4372474c8e908622bb251ccbe3085e254a4a1c943136127965f1842b186d070e0e381c3082926e64f289b908ca26a24f2c46708d22df24d2cc69146a118c4b1498188ce11944d046e58dca49d45b4405b80b600da4bfc42114bd25b653c842b14a118ae4bf89808b9f2ce423385ce85a718ac16947f3969211a44ca416d82da1fcc5224935863e4b748748b6a912f25b42348a3888bf025c22f482188b6118460b474b8e96269422d89ce8e9711a422e8b908dcf272c22d89a08da311745c5445f822a001a0b6c46708be25a2087c105284502de05b816d021e225c19286290336083410786510c0e133c37344bd8b7218a419c8216842b19143208aa282230b7487a410f82da043c08880b7042a2cec1068629033614d415d84bd09da1ff498589e4897b083c49a4215822202dc0878b0716750446524816d0c5202dc29a85fd02221b8c2dd904b06ee0c848c64111816e05b494b819b0c62043c25e850d109a14d452483391032132c31485fd01ae0854144820f24861b4411d8821159604441668ac10c12029c3a580fb03963f4c47f41118c520442368c07f03c61b4253ec5c106e524d615d893494b34c140954a49821e129a3a5d20d16711a2657385810e9516de24a849309710856087816d016e066c29a85430b724d8c2db8a7d0d12066c2a1862926c616dc95d85b90a6a198452c8215038a292437e4a7d82da066c05b93630b6e16e42a1810f0a6a29f4344c2dd0d1217aa503c961140e05ec5104a7d833602dc29a816d26c613cc2a184d114fa16dc2dc810f0c52198415c81c50dfa1a26a18876a842b18a427685350336181c9b185b70b72150c3308a59021a07140a282150d121daa52cd13705712926a188352821f02dc087819b1652225e29a877d864a13e2087c16d14b21df4834810e90bb18a42e488970cbd1df652c816d016e066c29a85b90bd61df442e8a4902da16e429a819b035e17ac41680d701ee0d6242ec5350bca18a49308af50c0a050415c865b10b929660b68629016e066c29a84cb068648e48d282210e6a1ddc94e4a4989da1dda48fc2850a76107244bc277057116e616d85b90d09219e83d9259112d1b5e4aa857d11d91076a038bcd0862247a0b6c0b70a6a219c0b6841d0dae2bfc2178a488daf107405b8b07268205b452c441d8dae02dc0b6841d16751b5e05b8535099613cc107820d057618b4278891b1596047436b4b7986421e148258b6b974a0d3a524ca490a76293252ccb670a7629242108a5896cf29342108a5a96772cec520842911912cee210842f11952ce6518846912c9173e2328962821f043c29d85ce821f043c53a4b29a1b2048452b428b81a202fc1454aff91a614ec46b4a7b8282295a49ac53514f613c22e7c9c914e113d615d93550cd91076265862d033614d41a191a5044213d439a8aff0b9e107227ac93509e9208605b84cb0a6a13c225ec4cb22ad0b3e41084bc82db02dc0b685350bca17ac7cd82872476133407b8f3d215a066c3bb82ce82db02dc29a816d0bd63e6c14380f71e0a066c8af862d24ba132c194820d03724a7c97284bc95ff133491c416d816e066c29a816d064a4dd418e860509a21b9a167c19b0a6a1dac1ab80c3059d246e0cd853515fd05b605b891b02e2066c29a82bb160e083c1068a7b09e21cd409c811d02d92c1e15d853509e6104453d4aff8e6a1f442784af5833614d427c92b10e6905c60b88a45086223220b8c42b25ad05b60b8816d104e05c498082b094f7066c29a8a7b02721f4248dc631016e497457a9371123600a257ac535016e132c57a915f06324974316819b057619b408e813902e24c047d74af58c5a16d4111852a95970d2400a91a4951b2f442128bbe950b0c8482587db2486083c1cd80a11ec24ce253fc20f082105b61128015104e05b253ecb4d0bc929ee30089e494af19b4267877693cb0adc15a81d92629248e06180d303d5246e265819b0eed23de7809304867318a419c48b5965210a447b488f911e4e145da47ffa2c6421c1ac47bf8f7e2edc214891a8f7f10bc210892a8da3029c07d46558b0a4de2167d3b50f7d02de05b86d1059d121e38287fe859f0b3c24388b50caa29bc49180b7142216ac53e8a250a6a17ac13d89e50afa27ea4f2c6091a6625aa32ac923059e121c45a80b70a7216ac54285790a6a17ac13d89e4890f121c53786111246162c5088a250caa25aa243c6111246162c16786310a724b1c5098a270caa121a4f2c6310c1214e49638487142634cc51349c9885629224ccc035004608424a1c46916e922d645a8a829233295c2128a6e91c347f41da81c8916b14e454547cd850a14e438ac8e111a107261e891528287050c0e4452d88b626b2248c0bf25710d06218842511950b3e31680b7033614d4248852d024e0aec3eb801f259622d41f883f70ffa0854152834105661e7c2da82ce8a5b124405b852d12321f340cd81290242200429a85b10e2a0a943ee47cd8a6a066c0948121100218b43bc89430f9a4b3a48cc52d0922)) (q (ReplayFast.packedGroup 6 0x1a920e4c8e12306072215ac629056a508c33047e191561fac424883910be1f8444c4a7d92aa29f42b94b599272241e05d894a88bf117c4834b558c1a2caa22fcab5132e2d2c22f8b58932b07a430588bb18bd26265ec842d185d1a3e3478f2d0cbd0a468a692ad052125e611b8efd01a203542e184ab0cc9008e01180210b86170411b83730ae524be20482a10cc106fe0c481bf0382198244dc5890b062eba42ac2fb23cd01de9db8076907f2b1c6094821a49a4d1c22747cf8b0e25e23a5c5ab185217a4300932d26fd07ce426875d0ec61dcc3c78989104227643a581f3182d1d86304883f20762afc42a86670ec2138c3e784311135247e3c4806e83c3035c0f084c08adb04742b6829c8f0f18c429488f311fe2b24497899525fe164c3c342e38c5202dc4d7828511da0b8c309891e962b0f7c54380288adb04e49aa801502e5108e1f98037230615b4211857283af075c60c431b8636460c1c942e38c120b8a57cd151178d1b7e2f988ee893f127c5aa42e38f2e199c321864515f22c541718a9e89132f0419c848906ee0b6c85386de96c72d8c1c94ad18afe2ccc2c3842b15a1189e616858315d50c1e2d5862704320c1a614c5ab060d30660e7897c957b16142c38abc956316245584c139746162457e4b8b894a2e2a5edc5850b0e2aa25ebc63f1655278e14289e30e292f1e1f987788f0f1e1c4c5491f923e18ca5cfc05d06a52e5e4978c12956f3064586857f15f50b663c782d9156d2cce2c3857f15dd252e63f81e5098123b64a58b3311d92e2626188ee96eb116423389ba967f2cf41148afa930715fc2c3898280f300fc03c4b25a0ca033c95d4ab78936312a4dbcbe7172e2c922e8c0c1018617420f1c1e302e9194e31f86529327264c2c28587156d264e566858916e911de23b8bc508ba26da4c7c993131d277e2c38bc6927319444ef48f988c62e22477c60b1a090f364ab88bf126224e447c894d12220f344774b358c86191459a4b338b0615fc4738acd085a2baa4a5cbd7129523b64768ad1085a2bba597c6430c8a2cba57cc6430c8a2cca2b3d145085622742b3889a910b10ac5ed424b849621e4450841f11091f2e218842b0f9525464a88be1085a30d20a7cc871bf6053c6d44ac38c8a2cfa55fcac30b0616042bf8abe95872b0c57c8589173d2b0e2c285871585256e5f5895b085a30e260cc5830b0e311a4a5c5830b0e252a5ebc5830b0e30b42168bd6863b0c74336411b81fe046a280cbf5151d0a36269828c89ff025c1af8c1882a7054c6c144fd89fa13fc2808e7689fb387c27e8e2897f3183412749558ade15c404983f291d7017452c42459c1a335c1228e1684c725542c188ea841700cc011812a80f3082c03c4007807a00ec003425f84c6097a5faca3d06be29aa5cbc22915a511de233845913a1097e5fc8c3b08ee097a131cbf504c6097a5c6ce771c52140474242df8c5e04fc16f499b96fe11744cd482190422e3422b8b96984f11848794c2189720e4c63f8f628d9f12e426085490d9d141e264859924ee0fec2834b5b87ee0fbc25c8c7318fe3c6a433d0e910cd2d1e6038429129d23ee5a3842911f52406480842916b530662bc916a982f305c234845b12f5305e4bc845d15752d3e4b3845912c90dde3148376931f263c22e8b4e976b1d7c3ba9171216649e2448cbb508ce26fa1d7c3390bfa20641d780d68fcb45443f2845d1121267e22e845b133d275e4eb845d182d30364b4845d14c12d46314866091fb23f4218842f16a1302e7c184c08aeb18cc3ca87970ebe15d216ac3d70c4e0b524c9c46713252ffe05b8c5695c710845714bfd824e43ba5f6cbdb0842301a5e8c20d041e01a242ad15110a92f3e92183210f0a0e6c9da8f7f06a1264e22c8992979b153c2f58f9b1e0a13025b1d3b506a12d5e2bc8c56927b190449e48df8afa15ec46f499d863e26724dec9bd08ba2fb25a9c54f0fb5240e185816891fb23f42158902921b15e42bd890c83a307445574b3b89960a32588c2290b323b9a47bc8f702552aae22e845b1351127e5558b5716a607cc588449d893e12724cec3ef0726442425c493d8afa5062482cb3b133922ee45d893d120a2d8a133c0ed04cd1e9e06d87a688a717c422940ab874602aa141c3b5050523d607588f48cd7038c3354bb18a8e4a6a3bec54f0ef90b4e2a382d2854b135c1524ba7837e062217cc2f918ed2c7e1358ed08467182411949d58c8242ba2bac60b0ae920be31f8fd28f1b0e7c41745678b0a159a0fbc46903ed191e302878c88a7191c22940e981d250aa007c1a7001d02ae0d380aa932b1efc60548f5874240e245dc9951176075c4ea48f391e6108421788f491e723cc2148b1e9737243c23488bc91c307241ba80d3219a23825c8c2fb00ba0cb24efcb1b07dd135626a92b293a7274c22b845d13bd2e3e4d5845d17610b8e3ce87050f3619bc13f82e313152e162608028939b09fc7c949a3970a273422d89a2970b11742348b8e96370c9c18b87dd131b19441f842158c8a190410a8c5d131a025c58d4b7787de0fdc1e987dc96e30f4c3364b6b88d612e2167c48f059e2bfa5b4c3d507e12d2687390e927524fc418b83748dcf1b9c368c4690da12ce61eb848524d924be62c8bbb085e24ba296d20d0a5a11a422e8b7096532ca459c89629677115c4cf4b3988b6) (ReplayFast.packedGroup 6 0xb9649088bf17f224420b4c0b7123a23cc1148e2c817b02f41a0411b91c64a3a05ec6e30c0a18a41ef8477107a4aec05e811b0e96255a08dc4770c521b8c3028339047649841068c1908ee1b8c302829524c102f61ef86e30c5211dc41e931f0b7200d43028339047612641e483d50b9612e41fb846b06121efc5ce80bd040e44dc98e82b9098225e4166865b039624540b489a7079a0b9451e84e70eba1d943a2872b138a046c280926885cb2bec6218ba113ce1984685809718dd05a6426816909ce1d743b387630e8a1c143cd90bd05ca240447d8b1316ba214c4c841698dce22d440a8609137e1c6c5f7411b96122ba45298ae0817b1efc1fb8309067212e42e583e30c5211dc41e92bb0b7200d43718605047612641ef81bf095a0a7458a89790bd2162c32d82b922fa03642f58535017a20dc60b8b9d109a2ebc40a8ad7157205a456e40bd8bc231b405e800700ea19c433986770d3e3ccc3a08f4b2776046c691483795f62c24562816915d11efe371860526ea11de1ef86e30f7e11dc41b885d9332278241bc4770f7e00d42e58c2e89330f7c30284990ae511de31486e30c0a0ce411d803507aa12e408b857310ba20dc25c86e30c0a00d408b857307ee0c242e587bf0a6e155414483df002211dc4f88a0113f627dc4fe860918d51efe31486e307be06fc01a90d70f7e310624c9028987716ec9c048379e4220da61cc20d052a3066302855316de08923a5cfe710a9008e2b7802314f91b8e1f880290dc618a430384d30e960f7c1b34beb94422fda371c74b0dc618a45f58ee50422015c02f839a97d71d2c37183f100521dae01a83df067212e4249876b06ce2c545bd476b8aaa14dc1448ac900223dfc3b54b338c523c545a68bf68e970fc43a580288fdb3014251828701921fb23a5c3f10c52181c3a584d30dc60ce458a8c1905cf0f7c426852d04662e7447f8b9705ce2b2241bc29526391d2e5f586e30c52181c1ef83f118723b944cc8211106e1374028874b166530e61f8833907be1b8c3148607006a0a7425c85cb185e16e46148b151e0205142f493cf236530be2aa8537051200445644c23816e2d22602c0bf1d212fde14e829f0d0913fe42689a5173202dc27f4a219ede2d3227fcb9d041228944f789611436288427f8a288dc71b8c5f5c3f100511b8e3148607252e0fc43714be7969a2de698a865e8dc70ce4371854f0bd62c5683684c08b97172c26046e38c520f7c0df84cd006a1b8c5bc87bf969202dc4268ac10a5a10643df497980a63b5c26046e3899e12e482c84e912ad04960928c42806b00d4175c6290d1d00d62e18b15006908d617584450dc500d675e85c30c0a18a44bc803500620f8411a90ef0932080c1a08629067212e411d91b2962b0f4458a45c38c524efc9e385c30d092f86203835086830d045fb88d8978b25c451e809714052d565f88b548f8703ec3e14b7b8b5617a25aaca8f149e25c45168a770c822d5256cca8f0c822b622b8c11d024600da236d3b50ae104966028c23185e11b45d08c05188e308c0928c2e93eb01fc06b45719f9615c24dbca4f140625c451e85011502025c1858cfa920727d421089f28bdb3b94837455f8eea1dec30685ed17ce26dc2af443f978a2fac5f08b7b087e2f9a312c6250b760bac32f890327f12e665cc8a89142e28f45408a030a022a3c3058dd0986b28d45308a731bca27e2138d13b04e130ce05b842d949e29dc21688d8985b25a45c9c42b12c9230e21888c293a30f3c2669250934f2e4c4e8845b134d2e4e234845d172530662d885e78a92179a609c5830afe27ea605c4cb0ef12fde53b842714b92d261448a03151e285c4b8852314d608a40bd8de292070ed437146c7947a29ac5408a8f1206293a23bc477151e2a2450b8a5d12e22a045498a3d098e16343638b4914d52f660f487e71bbd290e5258a4314612f2e92a8bca967f161c2c48b80948b08345224a3b967e28042c48a3a978f04a409087d126e92f0600887ee95b3293c51e852314062fe44b848e395b210c421288e295b323942148ad886830d0452a8429119d290e5058d2f14852ebe473842915b52d3e5a7845d08ce290a5c4cfb909812cbe5478a77150225c4231849a901f203c2f444a7894e29dc52e841f149d29163e88a4496433bdc95882368eff29dc5408a2d12e2285c291877e962f16ac2f493271e7a128c7cf826b20d526264c485ac93d7190c3228a9e8bf318cc62b87950c8617e43228b2f0ebe2c842388b1689030c949d1429191360a442408b4a938b27444f58a531389226e44d8ac50b022c324a0cbf70852250259fc5830b0227c259ec5e91ec244741cd805f12a92626266898880d30c940344b35a67a2662599c55506b126269bf93311ded255e1a893911295228602f83f690f30a74303820717110ebe68e83ae85ff134c2dd902d24960bfc1f048499612314c4ab89eb04fe3322173c27f25f20b9a10dc3d10436454460f87dc8c4f2ccc31344779ab215e474a41118c520442057c4770fd621e44248899015e22824a6c85509ed050e06b849d05ba050a31bc233156e2cd423b895b128e254431b8666928f26244a64821a1de0c7c605839a8d4b4bdc3b5427984f220820f0c94703c10b6630582d88ac72e745d08c43167a279c611866102f60d7c2b14661967e310a148c2911316))) (q (q (ReplayFast.packedGroup 6 0x89498a80c120a23d4416a40cf804602f404f802916660a741eb829f20a2033a011c09f004616e40b4d2b10449008e05e809f005218a401185d917cd008e89e862916662fdc14e860507ae0f641ed8277053e48d401185c8817b027c014862922ea0f3c1008a2116f1027e04f829b013e08642ec820b02d202f40148629052e23dc26e801d009e017402a9173056a07a41ac81af0c520b9c5f0865c852f086404f80bd005218a414b82b7028204ac02e82858a9e13e2138c8df11a9086610c862902d202f401483cf150e20b48ba90d320d216e404f829705660b34138827b1f1a0e5c1f7830909fd09c6014903b0c5200a483481e9079e45d441681af27da0fbc13882fb005a1372138c5b901ae17ac1a680fa84331df405e4169805202f404f86290bfe450423a85ab04320b347dd823d02d226bc5bd827b085a21ac119871511fa161c9fb88c3141d08f68ba84db0fb902f604f829b0512027c0148629017a0b3c54382850aaa14dc13885d911ee08f402a82d5802221aa138c0292076027c05e8029059e2a1c1428629079e09c429b8555132a2bdc426828927da004460b877b0f120b54148cb0d16122c0c578858d05210b5662b861311d10a1605e809f05aa00a416782850fb61bcc2ec823d18460b92142c0bd109a00a416782d5135e027c37985d9047a14d44358b49083a160c14242e5909a26bc37985d9047a2b045a4828588320a1216ac857005102f60148a870052027c2ff80bd05aa41a429b85550de60b8e43588ed03d20a243f38bd90efe37dc503827f08390b5629b855505120484094880b0122080e0468bc0817b00a431489d102d1027e01a80290c52027c05e82070406266415a82d50bda0b74166806b16a90b7631493d7125e0ae216ac029003e0c1c2d58b3c80d721ac38a806b05090ad68348028840700a404f8a87017a080c11dd3350df902f6014809f105a16e40d780350c522a1c05e9069043608ec8c282b50a6a066c2f580d701e60c0215ac84d135e0ad45f8894707260c2416c42b5909a26bc4358715050a161c20c423b806a027c0148a87017a41a410d81af105a16e48a08b7b01ae03cc1cd8309085a278c435421b80520c1c10d80b71731086e4268b9d135e08cc10d86c70b1614142f4880f059a09ec764845e84370a1430985f8817b027c5a98029013e2a1c958821b0a6a066c27c84f3017a1cd210dc029150e027c01a90690b722c84958886b24c2153c3ff8011017a13e499a8734813f00d40148289013e081c10d85550a6e2a1c83488ed0c6e26bc4358715083a0a1447e827f098a3194477421b813e00a411d820318f6086a11dc2d508aa29ea10dc09f006a00a410180bb018a03240cd8561183a1ad441887c103ca2bfc10d87d30c121e3c337886b050a1f2c037889c84371f84101ca57017a1dda04fc03500522a1c04f9069019f23b4171877e813f00a45438629019e48d430280bd099a133c63d87d1013e4a4c60440cf8c5200a454381bf051200d406780bd099a0b3c175884d135e080c27c853504360b344358b490c12107469688fc843726bc0f48ac1109a06fc2e4865f0182162c052886b0412256c4a8845f0abe247c42442098c12107495688fc84071344144916309d221ac194891b0021033e0148a87053a0a2401a862922e613dc279892f22c60d341a38415057241a432d8117059a0b6c0f489af04064e0407d884d158212743e987c10fc221ac3e592a5041102f63148bb30282062416e82b8806b4344014c0290b7200d405e85d9019e08940e4c5492595033e11d80bd805216e401a8629024204a405e829706361b8415a8ebd05ba0aa406781c922f2086c3f641c98c520a5c18183ed029b0e6c7bf8b62819f18a418d9159006e08043bc937f06cd02f601a8129024200a431480bd03920b948bc8f1912660b740a682210fba033c05d894b09450b9601a8629005216e40a682251e2a0fb4172834085cf178c3e142e58c5220f495d8c72829b18a401a8121052e4c7205ec12902422be46144029817a00a4172814d006a02f41058629067243341738edd0c0e149c2878b851f720d5a173c5d9041618a41bb8d1d27560eac28e85150a4a11445cf423b805208ec01a414d806a02f42ec814d05cb00d405e8029047718a419c828110b105a626688eb090502f605e8340829f4fac5de832b16e102f64108035017a24cc5c48121067205141ef82890c524fb40b48605047614cc347829705361d543ee80bb033607940a7423b87be00d431480bd02d20be430282970aa614644ab4169825204841f789070ead053e008814f0f8d02f601a8b89067212e42498121028a0f7c31492bb02d2155405e82f906a905a631484b909264aec01a83df1e3e0be44ab40bd8c520a5c1814035806a05a40144035817a1b8c3028035067212e4249823b27fa206488482e4805f00ac01783e085cb0e5c34884c084770f7c05e86e302d208ec42e876b017908ee3148605067208ec61c923482d343bc05ec0bd02d20b940148f1905ba16c458a85e682d30b940148035017a4ffc172816905cd0b961a086e302d2181431483f705ca0a5402f86fe85cb0fdc3718605006a02f43aa832716b105a61a080350dc602f49ff86050c520f7c19c8543109a08ec14490d70f76081c47f8b97159209fc2a3816922be2b2c1728295048d) (ReplayFast.packedGroup 6 0x406202bc02900460aec3149355025602f4017809f13320f8460f888d15ee213410388470ffa015c1cd8b4f15b202dc0928879123104960148023057618a415982db0249027e265809f09e104ae05e812b005a007486b82108257008c15d80bd005200bc446884d0c520acc16d8ef726aa04440c48207063a2bdc09290ef07ee0c2461180dc824b17f424a402f817a00a4092812b005a00740179297042104ae0148023057649c431482b326aa049417f884d0a6a02f4095899915ee0f844548c1f108e26bc3fe805710f20e6c48c85628257151c0144125817a00a4092802d003a151c1084125804602f459a85350c52081c01484f5115243bc31283f7157e213418480dd934a2cbc7748918817b00a401187d70822047414480dd024a088475e812b017a16fa095c023005210443eb812701ba049411083af0c52143c12581b8824b008c1d782bb0fae047409384110c520acc092824b100215941028136824b3cb411a85c281bb008c3eb8127094e008c06e8ebd00521f5c0938289024a02f4011802901ba17f41118494824b18a42878607005e22a206ec023057600a43eb812724e2057426084a680d73dfc7c193a68053008c15d8029247e4d041b2913d0c5204fc18183d7262e08042c887d702260b14166806b20d226bc119855505122dbc088833f22fa01fc9d381cb1f06004443e80dd13d63f4a06ecab70c4e2b4406ac42b159901ae1eb83c9040244f40ec923509ee31045608309069a0d1c4269069274e48844d781cb08d601ac21f860d21c901ae30487a30f521dcc39d83eb1fa6127a014c02900d63c840fc80dc80d703542aa802900460aec08886290fae433407d812506d60da409192bb00d645f2092c023005203ec1ef828901aa1f5c09382330a6e155489e8abf27da2dcc0088125042a1e3c337818d0521049606a80230fae18a40938b9100520aec08e84110aaa44f4088895504ee2d3442585c1005a27d41aa40fb8fae049c31480fb0552197c5a6854b1e2903ee15d8faf0606152c98a40d58052008c15d81110c5203ec790820d226e083c7d78b4d018e035409c86650cda1f4425583dd0c0d03ee01180290c521f5c2088127023a033c07d894c8247031c10f8570819f08043e880c7044900a60118029019e0a6c2aa86290576049c15982db0512048c2db84a68247024405e40cf804600a409380cf01f70f7c25340cf804600a409182bb0c524d54067820d164a049c04f82b702be0d42067c02305760a2431482b70052057c091812705660b6c9aa894d0c0a1f4426893c7017a2c94274835080d701fc1ab402980460aec31482b302224d540c2802900d6129c16d8489045634740f0406b80461f5c03589990aaa00a415d862905660b6c77b935507c240642f6805100be11b41aa406b8052008c15d87d70c524d54106820f00d6033c244824b0fa206e2067c62900460aec9aa87d7041a083c592802905660b6c04f834f094e18a42758607005e16da04fc4ed10a901ae60e84228053008c3eb862900521de437b84ed21bd00a601187d71142435c29b802305761f5c31482b305b63bdc103811126aa0614108901903fa00a457b884d006a027c32e8283180a02840f5806a813f008c15d81110c520acc16d87d721ae00a401a884d15ee14dc1039355030a4afc2e680c312460284035cc0907ee0c2403589dd05b20492035caf70c1207cc27388c5233900d6108802d0b6d00a601187d721ae08440fe862905762cd415982db1dee4d548778a7c8047008c0e48029150e00d43798289004601ac11180290bde0ad40f4809f009e015400e80fa813f00a4011806b006a027c3148a590256147c9ad409f851201ac75e80350046088401484d522ea1f740d7850f017900d601a806b013e3f8c02f801500521db4011403580d63af401a809f004608840148beb17ee0f5c1ed858b0b76062c57b9069186606fa04fc03500d6008c014929707ae3af461d884d013e191c05d80c5033634c40f287d3019e26bc5d892430b161f843e08609255a1fba067cfbb20a2123c29282a90829027e5fb8515238101ae01480230286027c0118029035e01ac00f8ca9056a01ac0148023019e2bdc04f9325035e007c3148a87052a062c42689af186606fc2c594010c0a21e438a8946837f21ac4d7884d04122d220d7c62916760f3c40e9018813f008c014809f028716c4961409f80522a1c0a186050052008c0d7809f06863afc9ad9201025601741a84143835e18a404f8a5900aa013c00e8023005250042e285c70de60a2415a81e901f703ec0a141af804607243148029150e06fc04f806b20d206bc61982e2835f00a4011829d068606bc302850b0d0a0a8475f41af8052008c14e862922e6500449782dd0cb61052067c4d30b76500204fc02920d2008c8ba84d709860f3c146806b09aa18a4440803502521f7405d8455266a3d1c05e85492076027a05ec19b0405027e0cd87e10ec20c243b6406b80460b4c0144023805218a404f80bd0046081c0fc91371e422d3406380d10b72414485284970312033c0358636819f295c3bb814105322eca011c0bd013e44f401486290046033c2dc882d044a08042ec933326fe2fdc14e92bf053e41445a888a304360c041c98f7f06120d5c29a886b13c62cba067c023017a027c89e80290512155429b80cf0bb2)) (q (ReplayFast.packedGroup 6 0xc8a100c58b176907e63838fe883d30c7c06a41e181da3b2a0cfcc0d08c64a12067c0cf08ae11744ed40cf9836118c4e7407f87a246e4863858b1e2100c60118031146e00be0118031160e02dc01180310c62007c017807f0e22301c30a81f318ad00be318801f0b1201fc011883f0c2200c405b802315b610a406788430fae044c01740c586b6089c2b9407f80fe067c0f08023006203143738867172907860188023128603140cfc1e100ff00c4011807f033e03148ba84d90fca07a20cfc0310046250c062c0b70c62007c3888a8280ff067c0188023018a210c0fc88bb016e1624318801f004601fc57e41f9879e45cc26c890703d101fe3a6807e818b07e42c48031004603120fcc5890062008c0c58993085e239a0f9c63f1585067e01180310c62007c5b686110c7e1fcc05b8ab118ad062e162818b04ea0d92018c631003e067c4b18a3f0062210c0cf80b7143628243a681cf118d07a611e90d0806300c45b98631003e067c05b81e90e2228fa0f4c631003e008c41f803116e607a405b8f890f3a1c14018819f17b6161c54c8b01157907a6318801f033e02dc4d487cf0e2107860118b9c8063067c0f08631003e02dc0188b7d13722c743228c57084210bc5d48b870806244a0f0c19f0c62007c011883f0b0e2f6c05b8f890f3a1c140118a99157e0b447c9927d0f21067e0f0819f08d218c400f8973016e3e243ca875f08b611a42c28967062245ec27184c30ef218b444b419f83c218c400f8585016e067c18490610e22439c9b791bb18ad0786318801f0b0a02dc0f08b730e2225b20f0c1e103d211a422d8465135907a6318801f0b0a02dc388819f061629420f0c631003e173c2c280b70e22067c1858b270c8a315c30a8613177e2ce45f141c989a643f20dfc46901b906be3228aa6833f18242ba85f30be2452a0c5c14108010616613890482fb4564367416988ae267a0a1c3d3055d05069b2801e827306b45b041378076084a095c0eb19990496176878c82470d34565411192821094218892c81f7156493c40298052257206ec4530dbe315a06ad0e716b5033e64089df1661031606a8aea817b0f4487e40af82820c0a03cc07908421a2204ec0e10139027e31f8641182101e603c85770b022e0a03cc68908422bb203bd3f121c6439c17b88e080d711a41c640238f7618c400f80791686027c05b860900461f5c03b84f324c248d427b85cf14760c641a687a3019e3ac45b384a7097211ac01a80c5247a289a01ac631003e00d2011c631003e01e404f80b700d60a1405787870c5e008c0b682cb169d008e3888023085e483a035c079013e02dc19085cf015e1c44035929880f318c400f809f016e137c3048c1d099a120c85685ad246a0c641a68a3b0b9e458c05e81470fae15c40f880790c7e1e8c75880cf018a067a067c2bb06ca0b149d381232601031631f86310c12240c5b384a7255a12e42c9846b236e284a03cc289145e28144b98a19152a28fc322827f012e093c03c8c70817b027c2d684cd246a173c51d80b70e2202be318801f014f294421788da80ef134426782bb0fae104408e8571019e01da04fc325237a0c948308843064a476409481210c62007c27b86010fa2033c06293b722fd01fe58c8589154101ae217827080af007c54b402f9f121e5439c864b132600bc21085fb167e2ae41f5830b15b500d64bf8a508063173c388402f8c6610843ca8b3f0ebe2b6c2388ab8805b18fc3228a18805310a460a40238dae15dc131401f80520724011801f005220b409f8365057618a498b9341227a0c0c10087d707ae4dfc016806b060100b601182bb0052007c91f8365105a4c5c9a08111027e18a418187d70062061489e820126fe0f5c8c29069256200840538b91136e08cc5ce89af109a30b43d18773005a10ac61a8a0e805b27cc5218a46803f00a40e4802d0c5200bc00f83df0dee129a016c0230fae007c1ef8056803f00bc01480230c52027c00f8999006a00b41f08b170bd900b60118029005e027c01a8629057616e477b8111024e0fc4302937f0fda0fdc32e905f00be4afc108802d01ae01fc1fb8309109a081c0bb8f051fda0e5c2f58b9d0a6a037201ac5b9097a007401a409f8c52008c15d87d701f60adc0ae84c100af049c253402f80ae00a4017862900460aec2dc913726aa027c107824b1489027e093817c80af00a43148023057616e4088823b042d00be01480230b7200bc0b487d7023a049c20882bb0c52015c4c48c5b04961f4410281b880af18a44a6824b0fa100be01485b902d2008c15d87d70c520adc0ae84c08053008c014802f06ca04fc11082bb013e015c1c5821080af00a4011802f06ca3af49ff809f15ee0aec91f8233027e015c11084d5058a1f5c0898571150e02bc049819b0b3a26bc0ba8ebf06860f24302922108d6196c92d834d072645148a185671d8a21da04fc029004600bc1b2813f00ae0aec94b87bb002a191c2ce93a680af3eec2478840805f008c05e8629005200bc02b83af094d015e60586f6805f02f414d80bd005e0054014802300ae3dbc095885d005e00a401180bd0c520aec092812b0ada027a095d0d711423f8a092c0bd005e005401480230a2a0a6c02bc2bb0d0a0aa40b9402f805e0a6c05e402f80460aec3149355017a00a4017812b013e26641f08057003a) (q (ReplayFast.packedGroup 6 0x475411f8e0c81670df41c28c4f05ee3872055ce2301b20f041e2914706fa0e042ea8e270166388204ec1a7004a162c71183a301b2030c6308c6300e61cc43a883c106fa0e041c38389070a388470e82f7231a313c21d826108fe11f430c8ec080e700ec0c1402580ce388c1d180d91c5201cc70c80f901ee37b463e809d1c420bbc1c083c1004a1cc4397816f0e420a7204ece2900e6386407b8c7d01f237b40338e23017e02740ce87ad0e621cb433a816f0e9e21ec2cf80ab028e1b2c0aa83f9056506760398e1901f237b40d380f718fa388c1d180d9018616542cb82751c3a05bc3988751078211fc1be843b231905be05f87170cea006c0ce887b07f2360c0a381550565027663e803b1bda0214711800f0ce21e2a039c08500ce388c1d180d904b2099c396875b00e61b140d88e1b056a3782009c0011c3e38940098e2101e237b40798e1901de31f40338e231c4a0e8c06c809d1c3a458c1be83c1004a1cbc12b87211c364d5c8588de0813b0e8c020837f232d016e63e93a11c19004e0788ded034e03cc70c80671c460e8c06c80130ce219ec33a87130e6e1bd402d83c104ce385c174837d189e38a2009c0f11bda069c0798e1900ce388c1d180d900260f041e2914704ce0df42ea8e271c5202cc70b86f5013a1c5c02d40b3989e48542889182813b03c46f680ef18fa00243c5405b9c4603cc70c82671c520e8c06c83c106fa1bbc1e285d501e237b40d380ef18fa030c3c184fb242a174470b864f141a1d4c23f843b263e18a4303401381e237b40778c7d00ce388c1d180d90e621cb438b805b001e0b743628013028e1b2c6f0833107f24caa02dc0f31c3209641298e291c2e15a490f80ef18fa02cc71140019c4638941d1800105b6388417e805b19ae03bc0798c7d1c320964129809d1c52385c3988c4f0cea02ce1c8816e80b7389400082db1c42388c1d1805b0d021a1c33a8737013a386407c80f705d5016e712800105b6388417e80bb016631f407b80f51c3237b412c82531c52385c627856906fa2e948ea91dd1c1a34f49ee81fb00b502ce16d8e211c460e8c17c8e1901f202ca17cc09d0e620b8e33a886481670b6c71080b31c460e8c06c8ded05c619c433b867b0e9e1afc39b83c1078a0df420d843b08fa11fc1fc8597276a38a428d844b1fea0b960c88de085c70b946f642db9c460e8c16d87310e5e19d439082e31c3203cc07c80f719ae0bae6f68c7d05cb00ec3c542e39c46095c1298e1b05c6335c1728e1d10ca0b9e1a48c7c85cb47d421d843d174e3782171ce171c4603bc63e93a1244e38320b7c16f1c390b6e71180d907820e041bf8cd71c3a03cc16d8e188003388c71283a30002335c07780f301e231f470c82e3228e02747138e21068e09c470e42e398fa37b471180d902b60b7204ece2301b20f041be809c85bb0184398872d0cea003c0018074813b106c71180d9078a099c8a385d51c52389c28986ef276a29942e840019c4638941d180d9010a00046c1806303621d6c349872d0eb20f041be83811c42106c21d83fd08f900060428e231c4a0e8c06c80011bda03d463e8061013a1b140398de11c56386a16dd147059f0d1c713409d80760364810400d98fa00ec71183a30702465a000c0851c4638941d180c103960b3c1fc82db0e0e003c0308001001a31f407b8e1905ba38841c0809d06c6092412185571c1a08fc70b42dd80c231f49da834b097e389c76c80b7113d0b6e71180d90ce21cb41e083851c3a0d2463e803b0b510b3e71281a7010a388c1d180d905b61d6c962872d08760f041be8381059d0b6e0e584bf100d0b6669e82d5825e3882167c41b1c410b362b4910910b64642165d1ff1c2d04be0c8812f1bc10b0641991d5048638343d08e16856b38ac6c142b3850234f2158c66d00450abe0398fe885431124979429f8112410a14ec59b06c50a6e9bd868285330a5401142918512386210ec0b71c0503962bb80b7255d034e049924901ca0de41b980c301a60872072c5eb01ca112c94b829101ca42143758298800f001c03a429189e61bbc2f240e5852213cc04980e50a1a113a148d2490c0a1334950844e850f4ccc0a240e58892045c072829d0522024c2f28f9b0dde13c417b8607053619b41439353081e124214ec093100501ee071807a85330a541584297945a285c1688a9685230a4423a861d003d0a4614882f7060a13c42a6801e85230dd495083b70cc50a3608282fb0f690a0e05b80dc84ff02dc3088c56840317ac2f48535040109de13892e723e909d61c28ecf0581037e06f86f484e30e7c1bf87ae84c71a7c3898405075a1fa48f1425d808201d4a0680e31bdd093e45684671191082663f82090971092e0308067190508f617c8350847702dc3c84235a83e22aa0efc19b0126024490888aa815f083410781df006f1814267862f015e00da08fd3df0676047a115c62f26b1089e30b850884134b941044225a76a42fa111ca930b06280a110cea90b0615dc4ff421d88e6179210dc60b0ca90866168846f040605ec2fb42179d6e4d120d7c63f035d03460688144842b164c3294169984e05a2109c8ad08ba23320c2c46308ae10944dd4169830a05a447c42099ec630220f1d4110199070e09f8ebf068608743cf8b6f2442070c110848d04ba035c03e81e2840b29245e5420382f6) (ReplayFast.packedGroup 6 0x51c01c90671bd9006600c8c7d1c32335c17183850d021c8c398878123aa48ac1218e0d1c52385c0fd87a104e608e471085571125006666b8385008e016c00e8051009e383469e807b1c4e13840598e1923aa01143408019061d02ce1c28047007237b403980b30e1a0fa418940b3870a038401c8ded028e1a0439890230782064c25682551bc101ee1a591eb1c3d016e0a3805a80e70e941d18e290f72389201cc1470002056c63e80391b0605247d98d3c80b700047a3403f870a1a3201cc03902ae34f201cc15b18fa0004040401387020f02006c38105ee3882004c36f1bc1001629f843b089247d47104003896e056c7bb878a8003388c06c8001001231f40068cd701e603c470c8ded096e056c0098e1d000600fc00280390f16386c33b82e1034a4ef201fc3a507420e7c7148e1f1c42101c20583910de100e6001800d19ae004c70e8059001231f40788ded02b6388c25b80f31c32000406c80050f16203433d85d50bb6177439b8e291c4e0f04812837d226a216a002c00307f2004c70e800d19ae03c46f6800918fa000471180bb000a00f401f8d3d1c1a00e470f866b1b06103c204828c8073000c1fc800d19ae03c46f6800918fa000406c840d1b06068c1164003802638740048c7d001a335c0788ded02b6388c25b80f31c32018400080d9017e02ec02d8e1f074201cc71482590bb6099c058880d0e5a360c001803d007e03a43ad8d3d1c1a386c0d08105055a378417d87b5088e00e2039c00d19ae002463e80f11bda056c03d8e23001a335c0048c7d01e237b40ad84b701e6386400080d90cee1afc03982ab1c3501ce061865b0982032a02dc0131c3a002463e800d19ae03c46f6815b1c4603cc70c800105ea416427d83471c4e177480186790ede02dc2a04013801231f40068cd701e237b40ad8e23096e03cc70c80010612004c12e867b0e6e099c1388e291c420bf490390590a260d62006c00918fa000471180bf001a387402d814702a605648f58d3d1c3e1034140405b801a387405980bb0186000406080731bda1bec70c800918fa388c43d88330ce219ec12482430e0e1cdc7068e171f8a08fc71485570ad224fc710400d816602ec0618001018201cc6f686fb1c32002463e8e2300b621ec419867b0492090c39b8e0d1c2e3f1402f91ff047e38a42778569001a02e61cf8e2080b702cc05d80c3000203040398ded0df6002463e8e23017e051c0a981591a7a0a04082840f08120bec3da805a816702ec0618001018201cc6f686fb1c32002463e808500c211ac71180d918c20df41c0838707120e147108e1d05ee4eb49e182a10aae37840598e29074a09642ed80b910f619c438f875b0b4616840d586171ed902e60048c7d0176051c0a981591a7a017406f810507e502ce1be80011c460e0471083851c3a0bdc1508de1275a155c9e181170176030c06080731bda1bec70c800918fa02cc3778e170c0e094c1218659017208c436a813681bf02fc082828681730b0c13c8e1a80e7002463e803b0002388c25b878b02b619cc33b867b0cfe1afc39b87b31bc202e470e80df06fa0e0403940df9c46036405f91dd01360f0469e839f05a902e60048c7d00761e2c33d87370ce619fc71184b7000202fc1c2902304e2477416c40098002388c06c80bf01de03d466b8ded096e02e470e8385001206540c88d3d1bc204bc01c80cd9c4210ec1cf81f923e900260778cd71c4602e470e83850012387c07a8ded096e03dc70c80d920461a1c39b83c70bba0d2c71340b98012009e1a48e1e801303bc66b808501ea37b407b8e190002388c06c80bb019a3874029800906fa0e0471082f7022e4eb49e182a1087637840c881a1004e20ec0c08d3d01fa040c20b8d83081e057ca1140278742019c25b86b30d5e1aac39b80b90d72211413e81dc8013388c1d080f51bda03bc66b8001017e23d4398872f0e2e1c8433f91dd1a7a009c004833107f20ffc6c1815f0501009e0778cd701ea37b48ee8d3d01b202fc04d8027032210ec01c8de0819b03d46f680ef19ae388c1c2804711ea1cc438b870d2726033449d8d8307c6480469e405b9c32383402d8f9723a902766f08073a78a3882013c0d9017e477404d89c305b100961fc938c802703c46f680f31c3203bc63e8e231c3e0e8403380d9018603040208013211601d427d86710cf619d43838737004a17542ed8e29204a173470d8557034a509c49f8e170ad23882012ce230e26245c1fc80f11bda03cc70c83a100ce036440f83c51c4212b41268de1010e068407480270dea386c71482cd1c2d004e077830906a500067118e2509620002006ce2301b2389c43285dd2215000671280011c3e004c66b80731bda03d4012800d1c41009607a8c7d0076009471183a3232e03e470c80f518fa02140338e230746036406180bf06fa0e1405986ef1c3a385c17b918d04a60dd42ab809d0db23d5c36d86750d16461c43d81ad1b06051c6f0810b050d0276121825300ce08bc87c81f11c1a1fdc17180df035a06c46f0810b1b0501ce04280671c460e8c06c81a7013a04ac0078f6b0e5a01cc1e08c7d070a03dc70e8e190bba02ae1a68e26813b009471183a3013a31f407b8e1904a6385c05587310e5e1c5c390867f02aa38841778381271a16941b084051bc210ec9208d8282ab388c06085690166))))) (q (q (q (ReplayFast.packedGroup 6 0x2761f683e31c3e0e8400184ad00320fe4219873d0e7e1c4c398938d1c4245a424283b525e6463c1be8cd701c20f0201dc2e71c46027466b803b01d20bd400184ad003221ec33d873700e60df41c08e2101260ecc20d9259026220342ea81351c52175c1674135895a00041a38e27228e3864136828b01ad04c600083a3074a38947148485091616f41a24073803221ec33d87370cee1afc339867f01b6000c25683c107460e941cf8e251c52388491480930582378470c87b300e637b2074c003095a00040748cd70a6200e4711412f9c4600042988003095a039c05c403980320d2463e80e7007202e2074c1051b06041c6f081a9010e018c0158003095a00640008349068e31f47138e2301b621ec074867103221a7c6f686390f5638941fc81bb0772148406b8e2904a24102095c7310cea04aa096ce1925f638a2066c003095a006406640b986fa0e4405c83c080e3036c00c887b00e219dc71286bf05ad03be70b87a71c3103a60d4803b01b6006406c887b06fa0e04338867b1c421aac39b93c9087646345e4839d1c52175c1e240d990f6036c82740b1813a335a002c37d0706421c66b40039c46001425b8ded000602c471240058006389400280b1837600040f5400f8702335a002c0051c3a388c00c80011bda003c1a4834d0102387c7138d8307fe0e8405881a304a2004c3968845228e17549048e1880271c4c34f8331002e04c2007ce231bda03ac0018e25000a387402e801918fa027466b800f10f601c40ba867b038a1cdc0978e21073e004a04ec0011ea101c60758019007621ec33986770cfe1afc04d91110f660df404e40039c460e8c258846b000a387402e80d90032000c6f681ef1b060ff4074807118fa0d240b38415124d01c600c807081d30ff40d880190d3e1d3c31c847d1bc210ec29f407181ce1a9a001ce23096211ac0028e1d00ba036400c80031b060ff40388927077e10546f08349026e18e2038cd8307fa072c258846b02ea0d2420a8a54801f036400c83bf05ca22e2001c1a71c4603ac1d184b1000a387400c8001010231f403080710f5a0f042ea837d213a335c042803b10f6000c33880ef001d01c607580190073405c39840059c46006400080051c4a12c41d180391bda01c46c1808118fa0336a06867b0e6e0522038c1a701d60e8c25883fd003203c41e087310d4604d201cce23000a38941d184b10032000401c8d8307fa01c40d88de10a7e06d421d81e708fa059c3a88c7d0cea5032038c0051c4a388c01c8d8307fa0e8c258830901b200640d68639028e1aa47768e1f0e861d6433b843708fa503421d843d18fa38840b3834b174a249c71392cf20961f3201cc00102ba41ca002c0711bda3ee4000830900e237b40668d830376388c00c8c7d281a079c338869f0e0e00146f087ab07f200e407440cda302020413740718612388c00084b700e2360c0408c7d06a20d64778840d087609dc71093b5088a145a038ce23096e03ac07880711bc2041c0e09229019a3c72038c001003201c471184b70f66042a038ce2301e201c463e84b701d61af436187170e6e4e4c1e083c71c3e0e941cf85d5069638a47108e270bba386414586ac80e304b471184b7039600640388175119d052607887ae828f30ac48b40f180020df4078413798fa00640008eed0cee04ae43d810b9ea2335a077c25104fa0a3c70c40e9894210ec00c8c7d281a19c438391f51c420ed498193070951037e84e8cd681b3388c07480df01b23874873810b1c3e0d44077810f87fe043c0af8d82821700641a58c7d281a19ec39b80f904e238849da841b0a260df471483a50f5d03be06c90e71c3a037c0748e2307c600640778e1f069631f4a0686770e8210cc07cc4b7096237b471283b91db503be06c8e1d1c460f8c00c832f122e0d4438c8741086612dc2588ded1c4a059c07c40d981be03a471183e300020c7c18b834d068e31f470f80ef0197006443d86770cf61afc39b80cb07f60ffc7128d83230237b425b87b311ea37841c082a11c41032e00c887b0cee1d04338869f019610cc71084b7096237b47129181054203646c140df81d2037c70f903b07f2388c1f18019000214c466b810b1c3a0c5c1a68c7d2346032c77687411c4210cc25b84b11bda38940dd82a103ce37840ae87ab1b05042e48b8047070a078a06fd03b1c460f8c00c800106960d1c63e8e1d21ce0104a06841b0a6219cc710881b0e16037a07acf7f072903a60938e271c46006400080f5021604ac09b834901d2051c25b84b11bda1f7c7124147816e2512074ced51db203a43528224826f389c00c8e1f021e18f405b8930821f0fec1ff8e25021e360a095c0f50216389c1f1800125e2000484e8cd707f200641a48c7d10f619dc3a080b70869042e71180191c3a0d64873834f083638841bf890b096e12c46f68e2501f306ec61e40f59e2e40ec874860301d218ec00f40f3a81a0dfc17691ad0ce503c61c280ef8a62335a074c0190942249471240df85da0c3206cc7ab1bc1032e7ec887a816744c46c1405b925624a449840399daa007a00cce23007237b40a3800103ca00640a38f7d007237b40db8d83003231f40a58f831a79006602d801902a631f200cc0191c3a051c000856a80f709b41db8fe480b700e46f68147009f00047f8404581c2201404d40198032) (ReplayFast.packedGroup 6 0x18cc23d82f107ce1b14221400d9c4612c463e83a30032000c69e803d00ea19ec39b83c106fa463421d8c7d1c46000c69e8019007a01d4338869f10a2360c004867b0e6e1d3c38984b1074620340068e1f06ae0fec29a806d066e11f423d82f30366089a006c047059d00260018d3d036e06f40048dec800f388c00380271c32003471385dd12dd00360138e19001a31f401f801700be0064277879904860b2a013c00d18fa00fc00b805f000634f401381011bc2023c07f8d83001603f40038e2301c2010c00c800101b221ec1be83810cea388417b87a5054207ec7128e17074602146f6807b163e38a470d81b3053d003601f80071c4600041a68e27001a175c2ee812c801b388c01f801700be009c0018d3d01fe360c1a48e1f07423c4c6f68043015a00340224017800e02540008e0d002e091412492fd1c31005e71180e1000634f402180990d021c5c0398e27007e01c402980270202378404780ff1b06005c00c80011e260d246f68e1f096e1aec1d08333034a069c27e8e1b0cfa3892039c071069a00fa038c00700e231f400c8798804f000c69e80430032009c34b8c7c80e30254000809d25fa0912013c03f0692388c01f8027000634f402180191c3e01c41be807302321a5434e86ab0e86026c71283fb096210ca04dc2f7000634f415093c32542378421d883b0d6237b40d581791c3501ce71180e1000e009c01f82f71c3e0e84038834d00e6389c04d85d70bba38a470c826d2411026e7118e1f074203840018d3d0086006498c407386fa006400084ad096e12c420f8ded1c4a09040dd82a104a207b46f08161016501c67118e1f074200fc01380e1000634f402180190002026c02286810d0e1c5c34c873702320f0447a84b1083e37b4712833704820d3471385dd09fa09b470c40279c4603840018d3d00860064710838101361a0434c8119007e00640018d3d0086388c710838101b231f4070809b0d0e1cdc1cf83c1083e4264013403f9c46387400c80031a7a408c340869901c20fa48058017007d001e71180e1000634f40218019000e38741f49023007e1a0400b8162800f175471180031a7a010c0038e2107020e7c0224007800e175471180031a7a010c00c80711c4a12c41d1880d05cd01c60038e2300e637b425b807105cd01ce00382f505ce017604980031a7a010c00c887b01b20df420d82a1087601cc6f040078baa388c07080031a7a010c04a80191c3e0e84022837d0702388404982f7015a37b402e82a1022e4f0c9508de107e210ec0588c7d00e6001a058c2f702f20dc42a780d280bb388c70f83a10baa00640008e25096220341e28c7d0e5a098c02e8d82815b0e840018d3d008601141c08e2106fa038400c84b7108a1ccc35f81db0f66069c6f082a11c49027663e8e0d00324bbc70c4085800634f40ca84b500e1020604280031a7a006400080ff03623d6499082510d4204cc33f91dd1bd901ce0018d3d0326040433886730d5619fc0c080031a7a064c00081ad0356389470d83b50e3a1b04077405d82c215aa020c0ff080a473c8f1400f801e0d24020800e80b70df41c080de8083388c63e80e7000634f401e84ad003200041a380751c4e18f433886770cf6066c34f86bf0e6e0104023839d074a402406b8e290b6a02dc1368e271c3217745494047833600041e291470bae38640568e28808312b40018d3d0076389425f8851036e360a01dc0031a7a00640e281bb0382360c6f68de1031e19a2009d40d1f6a09c2007c0031a7a003c6c180ff1c3a388c00c8013006731f41ae940c802738740018d3d07d20d2c713863d016e293a007c00f036e3f7c70e8e23095a006463e940d0cf60d6439b82711c424ed428985491c52099c148400f897e37b470e80031a7a0fa4007817712ca000c69e8001032a063c66b8de1009a028c9c480f4801f000c69e8019265622cc0c78de080070004001800f1c3a004c6c181051c4603c40199201007500ce83091810981004e711804118fa00cc0838de10026387c0078e1d00320334a0683a50ce238a434f852107f21eaa020c033000204747d94033806637840d480411bda003c70e8003095a00640008e2301e203ac7a88cd7008e06448184041801e38740008e2301e23ee401dcc7d00e6042a019d07923f612fc001402580821e2a009c0010216388c0078e1d000612b400083a101e2038406683c118fa1cc404087172726360a007ce230076387c00c80010742003c398872d0cea00cc710802519ae21ec63e80811f66059c6c18ded07fe068c0094025872214c2007c03b1c3e009400783a100ba000c2568019013a31f4073812f00b60f0466b8e2106fa21ec196867706ae1afc3a084ef006210dc1fc83fb07fe38946c182a1230237843d98dec813b000c0008fb302ce1302007c3a100020bdc1058e2100661cc402d8c7d02ce0c546f6909d001e23d202dc003095a039c097800f078100ce00c87170cea4e341fc810f18fa21ec05840259c3e0e8400184ad0002027401982f70286388484e8cd701c20e0403983c118fa1cc402d8717004902761f18e1f0032000404e805b18fa04ac07383a1000612b409783c119ae0df4065405b87c6387c1d08003095a00640878433069a18f418f83250e7a1cfc71387130e62451c9c683371c32388427d84fd00b61ab45e4816716bd)) (q (ReplayFast.packedGroup 6 0x2bc004800100060fe4047809101060234049819b19ea321c7198e7b1bd2036c12d8007001636a474281a902062cb2003c13f000600241698813000202440cd8e3304b6321c0468cf501b6023c6f480931cf630740328fef07f2002c00381df242210343ea8e83086204e2005cc1d0192031c00482d31fde002a004c00307f2002427d83430496003c0478091011a024c0cd8cf5190e38cc73d8e751bd2036c9dc83a70e321c5c77691891b520aa473481ab284d003e00484cb0eee0012004c005226e031c057400580463fbc50187db00463fbc51e80050efa293c232860d24c242b4547925d1512130c0078009152d003e7f7801e8013166451e857b13aa08a450b400589f23fbc3ed8023215a2a3c3dd8a890c82280c51e8309064a293c306800512e22a4c0fb835b20f60e3c53b4005947a11941848a8f09922f145d68a8f152628f45fa858d0e4e1572001cfef000a008c0018009033602340488d21002220e2004c0050012003c1a4801302ca46fc2794013800a3df4007856b01ee0c6485687db01860dd400180231fde007c9ae8bb10a461ba46758e611cba0e0451e400f800a13e2006d30905710026002800900fa13e4279834902761f42004c00509f20024002832909e647040ec803680133df400180050fb6008c8568fef05a600242b584f880132a2406080c30b9a002451e834924b2206a001c005050a49841a4832900064d6c3e84003800a0a149308349237e008c7f78091005602340cd80031072059470a400b803e174a002c005002a0d92002c00500a23d1c05d87d109e200140288f4701760c643364009801a001e9cc8b8c800b005414a822a800713e427983290ad602ec3e840018002001c710800f1c3a388c02d8019001a31f40018d3d007a002c0078e1d1c46039c03a867b0e6e001c710839f068e389c0028ded07820f0c2588e2503760022007c0031a7a0fa400c800d18fa001c710803d01e6388a006c00b0692388c00580071c42000c69e80191c3a0124176837f07d20c348c9870f08761d041a58e27016e10e421a84ad07f203e2005c0051bda002c0db800103d6387c0028ded0016001c71083a7095a388c0078c7d02c20032007c0051bda001c71080031a7a006401e80e7002601d470e867b0e6e0f041be83810f7a335a006c005009e37b2005ce1f1b060ffc0038e211c3e360c9c680031a7a006438c8eed282500160028e23096a03ac0038e210752000c69e800b1c3a0124176837f07821cc438693828017002c70f801719ae001471184b5000200e484e400b802e335c0028e23096a03ac0038e2100020bbc0068e1d07f601b438b800a801b001c71082ef000a388c25a80eb07520dfc1e08731001a1c5c036400b8e62002a006c3fb000b001c7108005073e388a002c0051c52003470d81a51c4a001c710808b000634f4000801b18fa00f4071878b001e19dc13086bf0fc600ec25b8e228037000400b86c919ad0016002801719ad003e030800e800b003470d8265034a001c710808b000634f40028c7d00c200f4071800f9e4e1e2a002c0051c3a003470d82650692387c0338e23000e3884045800101d612dc00793d2801702e484e4005801a386c13281a5000e388404580031a7a00641f4802518fa0014031800b1b06009c66b801b000e388417680031a7a012400c830d0e121c3c383869b06c2046421d818f24823782013c383199d00160068e1b000a03ac7114005800e388404581a504ca009463e82ed000634f41f480491ed61c34002830c804b01840718f270049006e1be9086801b001c71080031a7a00640008e23002e03ac25b8cd7001a31f401e80130f16387433d800f80b21cdc05c80a2801b005c66b8e2301d638940038e21000634f40078e1f003638741bf800d004d006e71180011c4a005c66b808d0cfa38a4075800f1c3e001c71082ef003602aa013c37f1275006e2eb90f70e2e1cc4422400f8002023433e8e29038e001c71083b901ae1be41358e171c32176c09283491c3900260cd80010bba175c70c83bd1c51001e0018d3d000e335c00783911c3a388c0048de10202000405080031a7a00640268032801f001c66b8001014900260048026801b1c3439888f48013388c0038cd706b63dfc63e80e70011001e0018d3d000e003c6f64007800634f40068de10326001a006c35b00360034712844918fa010470f81bb076a036c0018d3d1c46001c0cb818727123bac01f8d8280830d6c00d800d1c4a06ec63e80411bc211240c4404185fa000c69e819300b9006e00d83491c3a0ecc0018d3d1c46001c1c281931bc23b846c1802701c20e8c1fe80808037387c0018d3d0032388c00380e10326065c6f08ee11b0600fc0208e250962006a020c449076a420c775403f800634f400c84ad0036009e71284490ab5006e1ff80ff074206c413180a900821cb439e83c5078210dc29d85810e21005e0018d3d001f0654003400d98fa036c004ce210126000c69e8c7d007a018400c80011c4612c41d18075101a19c433b867b0e261a7c38f87410e6e21441e08d8306fa005c0068e1d07d2213c2198e1f07f2496420d93b50aae10ec871835909f6144c0048e2901ae09442d38479001e21a43ad40178e9e1c4c1d184b11c42000c69e801907660edc70f8e2907f6175c00d85030b2601b421984370b2a) (ReplayFast.packedGroup 6 0x304460387d924a500d6019803b0056001400480b7179a00d43888c11180e126c9298309040e439c6108030806b00ec5e68005006a30042c38adc806b00ec5e680050af2012a00fc03b001202dc44388830e2215e42be857710fe2f3456f4005805600a40048631003e09a45d58005024e4af48778b9c805700ac210803d148e00ac210803b0082185400480b716ae00ac2108615016e18cc3ca803b0082002493d8ace80570024318802b003e013401a8c11004e1e5493d8adc806b013400480350af200fa026c631003e00f400480b718022fb4388804b8afa2b6a015c03b0c86190404f83df005500f601e8bcf00762f3403c8009016e18c400f871114bd00f6210803b00822f345e78079007901065f483df252900f630a800917fd00ee318801f0052002401d8127257a0aec42183f1040e085c30183f700be3f8c9eb82b7261204f40f580a1118a46743158282807718c400f8009016e08144c0800f031900a600480b70c6200ec0198029058e003c08d4029807a01045e680330076190400480b7009600a42bb8c5726e2186a025c03d00822f3400480b70e220c941f783d5029e2b02020c0330076010401e8009016e2d1c38881e9121a15ec2148b80807700f4020803b064a0fbc1ea83d300460134214804a809b1f54336404b910619b2020c03d001202dc02081110066012c2148c110e2216140f48b82809702dc4ac87110b0a07a44874041809615e400480b70e220102025c03d001202dc24d8049861200cc06a403d801202dc48e803d111e15e4024403d809600f2024c7110091012e2178429148101260198528808300cc163403b980210a44a4402b97e610845e14009809200ac01d80410096108430a804d00120c240198631184214b2026cbc308ba26d2020c03b0056012405b80410852185431987950ebe013c02689a317fa22f2027c42908ba013c4d18bfd126d013e05b86150c661e543af804da386081c4ce8030808300ac024804108d211744ce8b7e808300ac02489bb08b626744cd403b80560104025804d137626fc22d803b13350136025846908ba2dfc01d8bee80972dd45c7404180560124214842100822d3c4ce845d08d21b4495e89088083010445b89cb257a26b2020cb4f08b6267437392bd116100ee0a1832b27d60f54158402b808210a430a802b21c6439c8748309064a00ec004812715cd00ee1348b9a80570104210804907be2944020803b0b9e108430a804b00921924026804f10de26c44368bd3005605f457a404f979a490c5ef887113662044015404d816e16642648615004e1edc3cd83fb24e5012e02486490c9602dc5ea877110e621d44da8bcd06fa490c5f2801717b900ee020842100920f7c0278a4b004e1e4c758879b0cde1da43ca87750ebe012430a84210876192c05b8009238600ec025804d16ce163c07d404d897205f41008bb508d62c8c13d87251565010602483df0c9602dc020804d1122013c0288611004e1e543ba805907ca0024029830917760e4c0be835b24d62eda02cc9c108ce2ee2029c64907ca26ac4318861005501464e38467177d013e32580310ee226e410384c704390136026804f24860532027c0410b9d013602083210b9d0126026803300910136020816c809301240c289d3016e1edc4ec816902da16642c789d7019e152449a404982da2eac05b84af02d2274c4ec8151137a184422e8633111622243cd879300561da4758825f007624d42a489d6808f011c45788dd03aa2392023c1d703a225da022cb1b16ed010e05b863280830f4478b8076805715dc05b8f890c22163c072827f0f3612ec3c887b704ae11a4337802b0bbd00be021861f0082093c01e88d111b2007c46d80b7005d010e020824f007a2344469804311b2007c29c88db005f00bc38840439e060104127802500863c3446c4043807a23442bf86310a7a007c38888da80833c3446c80b7008222b4234821321d2231a020c631003e236c7c487950c7e00f4468927b118100f63e2804111b2010c01e88cb0082108446c40439192435c19283ef02120f4c15840418aa2188c31a403d90ae00f201fc63f04fd00f602088d9016e00f401f906911b6093c388403f807a2f3401f802480832324306803d179a0094127803f007a3fbc2a288d3179a009483484b911b611ac30b8214807b233c02088c9007a107c465403da56a00f2020c817007900fe2c188c0807b00f442b8340807b05c446c402f8b0e2302012c02f14b6009454982bd0c4100be0128a93005e29d42138eaf11ad00960128a5b005e109453a4025945602dc318801f152a00bc53a896f004a075446b86b70e0100ee30b8506807305042014037841e2912017c02f006e235c7578a9305be09a45b340379e1a0092017c02f152a00ce786801e805f25bc534845d145628540bd82d11f0e296c0198199022600dc017403392de28ac0e78032806f25bc08a80338316235a017d0d11499009600f8a95152625bc05b8a2b039e1d3450a40179f121e6c33785930f2248cc00b8c2509760092015c0ed07460aba013c0b71f1100960d983a304ae078200dc6330f2a1e6c36e866f1d4e05ac4c5401983ea03140fb40178b2614ec68d401386fa00ba008c4cd26e9003e2be8710801711a42c48666801302dc75c400785a208ea002c0b71029000600482d3000a))) (q (q (ReplayFast.packedGroup 6 0x137c0198027003a0034010803123fe081c0fe802b00721614003403980061e543af80b70c12139c18490e70072011a003c4df0b0e2f6c5ce8ac70ade2a642c580068057009c00684df00561614025402b8c1202dc00187970f2a1d7c013800d0062081c273805512c5009e0138961004e00cc4af804112e5009e013803300061e54015803d008600b493d40438066119c5058a51008302dc020403d804e00ac01980b7007a119c56a8a9b00830b44021403d806606bc01580030f2a137c304877b0af200f456a883f16164384571403d80061e74382803d15ee016c551403d807a2a6ca0a8421153900f6001879d0e0a1e4c7588007236e3e4c2c5846b04f60a8c2f48abe80572874a0a817e804f00cc05b84df008e4dbc013845d008200ac3728711145d00ae22e803300061e5c3ca860924f600ac01c8579154600f4585402780664dbc001879d0e0a1e5402c8b4f004e49ec4c18975130e016e003927d1f2501664c7927b12ed0106019936f008e000c3ca80b708ba016450e805b0e2249ec2178bdb0082237202dc033145d0166023845d00664dbc00187950e8e1e5c93d802b004e161402c8aa715aa05ec1e58b6b0881016601980470aae00f454d8a99085e00bc020c4c10082082201ec0030f3a1c143c98eb10f2a1bb405b817b000e1d348db8f93266e0b242c583b104b207340e9827b052617a441a86cc802f000c3ce87050f2a137c0148a0f155e00f4019816d002e16bc0038f9324fa2bba01ec02912fa000c3ca8609007a011c01c800d157900f626f80b7005209a45578a0f007a1d340198af280ab0c2419a90e7008d0116019843b08b2009a00ec00d008a0074108803080871c0485b87b0808300cc02182bb058a01049db81c2808700cc4139301058901061b29317058a087c980402b8c161c0a006d0e90056003418f92dd174a0d42015cbfd1efa2a32006cf17001a0c7c1c9836d17fa2a347be903b0c0a15bc02190ee801b00ac18f83f507aa2a345fe903b001a08dc0688040801b180c01081ff014202fc006402b9e2e2a3402a831f07322ff481d86030ca207fc02a80a11e4a003601580330019010e11e804306b100ae140802b0289014e011850d21a90146012801b1409013e3058587105d011e786804714d501362a78a84808f011c027928700061e7438287931d621e54023803314da18fc53180510052013493d405192f62a7c5569311236e2c040e5846b097e2b92027c04f006600944fb8583004d013e0238033033e01360f48b4e808f2ca40238033004d00661848018808f28ec0018795008e1754304804d12ce00944fb8a67179a24f4530404d8046081c266803314da182431f90dd0da60c244b389f7003228ca007c0b7001d012e3e789a0808f2e2c25285871575010e1dd901c80833bf475e91e48073190c9ce400585320012013c0030f2a02dc304877b0e222cda001c033016e000c0218f892375000e0218613016e3e24013800320d200e44539061103a43441e7860f0bea1824090903b062e105c4f488e1168229b45d485b3189900e6013903b004e000c83480b71f122ce4536841308d62aac013800320d202dc7c48039167229b441f906106120f3c02185f50be217cc3048749057e2e8c1af81c9188900e642b8026800702dc7c48033007201040018016808300e40198027016e3e242188041114a23c4014894e8083000c01cc033004e0f3c05b80430c26183c7c488a7160a30dc0148431187e254c01190d91dca047a013c0b70086184c7c486310066009c01980390086184c05b8f89031628e201cc033016e3e2401c80a6804f279444a80030052221400bcc3100522bca00ac027002d0016265854709e218b43dd8123063200140cd92970996005433640058a8e132c27984cb0a8e0104002852e8083457c2a38001064a3b641a18041179a129a020ced90512148c7234015821a4c141238173005d00060008547099614bc0118005802a0d5a000c5470002010426580230c5a0cf4292930d000a307433640418996008c2a392430c5a14ac90582a5002a00141ac8c1d21920ca40dc841a807b011c01488ba806b00d48a8832b10721fac60e889910be08d43e44035864a00f409481211e3e1f441e98034807b0c945e891d8806b19b427b402b87aa0fd2013c02b007a1e540138034807b00cc3f886ed0ff2021c04482c9105100d6019882880573c344114029805600cc01489728057161c30880b70c7e315c0148961004e1e4c758802912d2257c25791b68053161c01480b7040e00ac3888035006610ac5288843007710c40174035806629e2015c0b702da118c019884314f21f9c511874d141d00a626f8029016e161c06e8463006600c401587950ebe470c27284c302da02dc0cf8a7900fe29ca015c0331f1229e2014c587016e0374231845d02da3e1401486330c1e1bdc153402988c6161c3ca875f09ca130c0b6819f017a29c2009c013040e00a42c280b7037e00a44b48013040e16142308282805327ec01981f30b120df45ca86090c9a1dec382879512d600cc014802716d900a60198a6f14222c04541401f82422da2004ca2d12e22a5c5eb8a768007151c001929e800b00ac01480050066007c01a80090046049c53f820d13190026004803b180215fc607403b8af215dc6014009805600a400480b70e22) (ReplayFast.packedGroup 5 0x4a4786812100ae45ca00cc04d0c1601543d18773006600a40078b110031015e01383f2807f00fc76440098096002200bc003002d011e1eb8046806b205c01a405580aa11a40164055802a00340168467000d014e01581d5004100060008a8080a3000402b4035800200d2004c001001101360008a888097000414b40458002088a021c001113501060008b44807f0004291403d80022fea01dc001254500e6000928a806f00045b2403180022d2a016c00112e100ae00089848053000454b402780022092012c00115a5008e0008af08043000455a401f80022c3a00ec0011549006e00089968033000450b4015800228f2009c00115c100460008a5c801f0004501400b800228b2003c001149d00160008a8e80070f440234001800a000c000803300460084106800710561944240803a800f003400084ad134a02dc0118711106228ec00f8036800b000c00084ad000e00340098a368007000c5c9800080070004001842b1415000e019802d0002000c012842b000212b40b68033000e18245238a510046153c10389f3009a003c5188a4b099a006482540038066000400385d5000600145238a510c22490c51d80b7097500162158000800700044e485d50002184c29d84bb0b0628ec4f986130a7618cc3ca87471826160c2ea803300020c841108a05016a080c023400180061e5c00882bb016e00cc0038609000a28943fa8a2f14462584000863f0c222f344f78a27004a002c2c18014800b00cc00380051506006c012801d1421006e003896b00662a0c31f80030f2e1e54304837b146e00345238c131ba500160028023040e00cc0018797016e182453c896913f218fc00d800b004a013451a40118066001c0138a6f14f22024011820f041a081c4fc80b7003600940088a730afa00fc0b68bc700d1006e4fc8611000e29bc51192a7003603945394011800e29bc26680110da605b451a8589007d009e0138bcd004a008c106820f0066182400187950f261dd4758802d000a1fec51789ef1272160c50e877b008a11940238a1b00a61e149218a2906b6459c513400580061e743828bcd004a008c10380330052001401989fd15162734509402980061e4c758879b0cde02dc01492ff0b26262c4f640298c26000c3cd866f016e2814028806f1521009e003896b0066001c5418a25005e073c05b874d142100861078022803b000c3ce870500b5005e2268046800f001c256802913da001c256803300061e4c7588029016e005c4bb89870e9a12cc8db4017800e12b401980030f3a1c140148631003a005c006887c803b2c04502401780522abc00181af1552086c3ca4007802e)) (q (ReplayFast.packedGroup 3 0xb402a803d0002013c0038005039e00bc00880550002182c0038f0700064d9a004c63f007a0154000860b000e0014010801300563f4c30c8b2b03963db49a48022800f001c00580330c1a0024007804b00aa00cc020803e801300245e682330016003c0198041009601542434009800e00cc007860d0011003e0078033008600f401c8bcd002a162400f801d004a004c26680210032011c8b94025979a00940114015801e0052012c02100a60a6a007c0250002161c0074025a50e011200cc025003a008c10c802a800b215c7868001079e43440948f0d001a00f409080330052001401d80270aca0062014c3cf21a2) (q (ReplayFast.packedGroup 1 0xe00680068003002431f803d00aa00043058007000a1e3c3d187291d62000c50f801b006218647838657012e3db401b846b0092005c1ad806a8007) (ReplayFast.packedGroup 0 0xf0d000200d4003400180a2000c00080330095)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31027 : (runProg 6 (evenMask 217) (s31027,get4 s31027 0) p31027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h20 h28 h44 h64 h84 h90 h91 h94 h100 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s31027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4152 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5070 u20 20) u84 84) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2200,Z5803,Z2200,Z2200⟩,⟨(R u121 Z2955 121),(R Z7463 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z188 u84 84),Z4602,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1203 u20 20),(R (R Z5181 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2426,Z6823,Z2426,Z2426⟩,⟨Z3375,(R (R Z7762 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R Z4830 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1701 65),(R Z5304 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z7029 u104 104),Z2623,Z2623⟩,Z3616⟩,⟨⟨Z621,(R (R Z4933 u78 78) u86 86),Z621,Z621⟩,⟨Z1928,Z5719,Z1928,Z1928⟩,⟨(R u62 Z2786 62),Z7204,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4182 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z958 91),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u44 Z2245 44),Z5825,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z3047 121),(R Z7591 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4668,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u91 Z1373 91),(R (R Z5229 u86 86) u93 93),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2448,(R Z6896 u104 104),Z2448,Z2448⟩,⟨Z3424,Z7830,Z3424,Z3424⟩⟩,⟨⟨(R u90 Z476 90),Z4866,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u100 Z1750 100),(R Z5543 u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2656,Z7059,Z2656,Z2656⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R Z5006 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1984 7),Z5741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,(R Z7250 u28 28),Z2848,Z2848⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4400 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z5148 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7688 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1458,(R Z5264 u86 86),Z1458,Z1458⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z6926,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,Z3473⟩,⟨⟨(R u91 Z535 91),Z4885,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u100 Z1797 100),(R Z5580 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7119,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3729⟩,⟨⟨(R u71 Z746 71),(R Z5025 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2052 u36 36),Z5761,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2865,Z7281,Z2865,Z2865⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4553,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5165 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2362 62),(R Z6409 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7726 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4774 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1614,(R Z5283 u86 86),Z1614,Z1614⟩,⟨Z2576,Z6980,Z2576,Z2576⟩,Z3545⟩,⟨⟨Z577,(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),Z577,Z577⟩,⟨Z1893,(R Z5625 u96 96),Z1893,Z1893⟩,⟨Z2743,Z7173,Z2743,Z2743⟩,Z3778⟩,⟨⟨Z791,(R Z5042 u78 78),Z791,Z791⟩,⟨Z2131,Z5781,Z2131,Z2131⟩,⟨(R Z2900 u64 64),(R Z7322 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4164 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5104 u20 20) u84 84) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2228,Z5808,Z2228,Z2228⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7472,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4621,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5185 u20 20) u84 84),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2430,Z6884,Z2430,Z2430⟩,⟨Z3382,(R Z7777 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),Z4851,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,(R Z5308 u86 86),Z1712,Z1712⟩,⟨Z2635,Z7038,Z2635,Z2635⟩,Z3632⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4971 u78 78) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1940,Z5725,Z1940,Z1940⟩,⟨(R u62 Z2792 62),(R Z7233 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4187 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1032,Z1032⟩,⟨(R u44 Z2252 44),Z5838,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7596 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4712,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1384 91),(R (R Z5236 u86 86) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2452,Z6903,Z2452,Z2452⟩,Z3430⟩,⟨⟨(R u90 Z486 90),Z4870,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u100 Z1754 100),(R Z5553 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2660,Z7066,Z2660,Z2660⟩,Z3675⟩,⟨⟨(R u7 Z716 7),(R Z5011 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1992 7),Z5746,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2852,(R Z7255 u28 28),Z2852,Z2852⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4416 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R (R Z5152 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2336,Z5861,Z2336,Z2336⟩,⟨(R u62 Z3182 62),Z7697,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4758 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1471 u30 30),(R Z5268 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2518 57),Z6935,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3498⟩,⟨⟨Z547,Z4890,Z547,Z547⟩,⟨(R u100 Z1848 100),(R Z5602 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2698 100),(R Z7140 u104 104),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3738⟩,⟨⟨Z754,(R Z5029 u78 78),Z754,Z754⟩,⟨Z2083,Z5769,Z2083,Z2083⟩,⟨Z2872,Z7290,Z2872,Z2872⟩,Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4563,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5169 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2368 62),(R (R Z6551 u28 28) u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3318,(R Z7739 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R Z4779 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1659,(R Z5290 u86 86),Z1659,Z1659⟩,⟨Z2589,Z6990,Z2589,Z2589⟩,Z3551⟩,⟨⟨Z586,(R (R (R Z4914 u20 20) u78 78) u84 84),Z586,Z586⟩,⟨Z1899,(R Z5639 u96 96),Z1899,Z1899⟩,⟨Z2761,(R Z7183 u104 104),Z2761,Z2761⟩,Z3789⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5050 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u44 Z2151 44),Z5785,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7360 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4112 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4171 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2235,Z5813,Z2235,Z2235⟩,⟨(R u57 Z3019 57),Z7520,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4628,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5189 u20 20) u84 84),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2434,Z6888,Z2434,Z2434⟩,⟨Z3388,(R Z7788 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z436 u89 89),Z4857,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1736 u36 36),(R (R Z5511 u93 93) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2644,Z7044,Z2644,Z2644⟩,Z3641⟩,⟨⟨Z654,(R (R Z4982 u78 78) u96 96),Z654,Z654⟩,⟨Z1957,Z5729,Z1957,Z1957⟩,⟨Z2828,Z7239,Z2828,Z2828⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4232 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R (R Z5138 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u44 Z2261 44),Z5842,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3071,(R (R Z7647 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),(R Z4740 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5241 u86 86) u96 96),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u44 Z2459 44),Z6908,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3447⟩,⟨⟨Z515,Z4874,Z515,Z515⟩,⟨(R Z1787 u36 36),(R Z5562 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2664,Z7073,Z2664,Z2664⟩,Z3691⟩,⟨⟨(R u7 Z723 7),(R Z5015 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1997 7),Z5753,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2856,Z7259,Z2856,Z2856⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4456 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R (R Z5156 u20 20) u84 84),Z1129,Z1129⟩,⟨(R (R Z2345 u110 110) u125 125),Z5868,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3231,(R Z7707 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4762 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1557,(R Z5274 u86 86),Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z6940,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3505⟩,⟨⟨(R u44 Z553 44),Z4896,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5610 u96 96),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2706 100),(R Z7153 u104 104),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3753⟩,⟨⟨Z771,(R Z5034 u78 78),Z771,Z771⟩,⟨(R u121 Z2115 121),Z5773,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2876,Z7296,Z2876,Z2876⟩,Z4030⟩⟩,⟨⟨⟨Z141,Z4569,Z141,Z141⟩,⟨(R u71 Z1169 71),(R (R Z5173 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2407,Z6720,Z2407,Z2407⟩,⟨Z3351,(R (R Z7743 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z362 71),(R Z4783 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1674 1),(R Z5296 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6995 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3595⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4919 u20 20) u78 78) u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1911,Z5709,Z1911,Z1911⟩,⟨(R (R Z2769 u118 118) u125 125),Z7193,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3800⟩,⟨⟨Z811,(R (R (R Z5062 u20 20) u84 84) u86 86),Z811,Z811⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5791,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2938 57),Z7428,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4177 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R (R Z5114 u20 20) u84 84) u93 93),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z2239 u108 108),Z5819,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3030 57),(R Z7578 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z268,Z4644,Z268,Z268⟩,⟨(R u90 Z1328 90),(R (R Z5224 u86 86) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2440,Z6892,Z2440,Z2440⟩,⟨Z3415,Z7821,Z3415,Z3415⟩⟩,⟨⟨Z462,Z4862,Z462,Z462⟩,⟨(R u100 Z1741 100),(R Z5536 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2649,Z7051,Z2649,Z2649⟩,Z3647⟩,⟨⟨(R Z675 u30 30),(R Z5002 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5736,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2836,Z7246,Z2836,Z2836⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4248 u86 86),Z35,Z35⟩,⟨(R Z1072 u86 86),(R (R Z5143 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5850,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7671,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4744 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5259 u86 86),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z6920,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,Z3469⟩,⟨⟨(R u91 Z522 91),Z4881,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1791,(R Z5572 u93 93),Z1791,Z1791⟩,⟨Z2668,Z7079,Z2668,Z2668⟩,Z3708⟩,⟨⟨(R u71 Z739 71),(R Z5020 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2021 71),Z5757,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2860,Z7264,Z2860,Z2860⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4532,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R (R Z5160 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2354 62),Z6029,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3254,Z7717,Z3254,Z3254⟩⟩,⟨⟨Z334,(R (R Z4766 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1579 u27 27),(R Z5278 u86 86),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2550 121),Z6971,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3521⟩,⟨⟨(R u44 Z561 44),Z4900,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5615 u96 96),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2735,(R Z7164 u104 104),Z2735,Z2735⟩,Z3757⟩,⟨⟨Z779,(R Z5038 u78 78),Z779,Z779⟩,⟨(R u121 Z2123 121),Z5777,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2885,Z7301,Z2885,Z2885⟩,(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4584,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u71 Z1175 71),(R (R Z5177 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2420,Z6794,Z2420,Z2420⟩,⟨Z3357,(R (R Z7754 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z368 71),(R Z4824 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1694 65),(R Z5300 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7007,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3610⟩,⟨⟨Z599,(R (R Z4926 u78 78) u86 86),Z599,Z599⟩,⟨Z1922,Z5714,Z1922,Z1922⟩,⟨(R u62 Z2777 62),(R Z7197 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2189,Z5799,Z2189,Z2189⟩,⟨(R u57 Z2942 57),(R (R Z7448 u28 28) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4154 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5071 u20 20) u84 84) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2206,Z5804,Z2206,Z2206⟩,⟨(R u121 Z2956 121),Z7465,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z194,Z4608,Z194,Z194⟩,⟨(R Z1205 u20 20),(R (R Z5182 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2427,(R Z6841 u28 28),Z2427,Z2427⟩,⟨Z3376,(R Z7766 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R Z4831 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1703 65),(R Z5305 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,(R Z7030 u104 104),Z2630,Z2630⟩,Z3618⟩,⟨⟨Z625,(R (R Z4934 u78 78) u86 86),Z625,Z625⟩,⟨Z1931,Z5721,Z1931,Z1931⟩,⟨(R u62 Z2787 62),(R Z7217 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4183 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u44 Z2246 44),Z5826,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7592 u28 28) u104 104),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4680,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1375 91),(R (R Z5231 u86 86) u93 93),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2449,Z6898,Z2449,Z2449⟩,⟨Z3425,Z7832,Z3425,Z3425⟩⟩,⟨⟨(R u90 Z480 90),Z4867,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u100 Z1751 100),(R Z5546 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2657,Z7061,Z2657,Z2657⟩,Z3665⟩,⟨⟨(R u7 Z710 7),(R Z5008 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1986 7),Z5742,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2849,(R Z7251 u28 28),Z2849,Z2849⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4402 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5149 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2320,Z5858,Z2320,Z2320⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R Z5265 u86 86),Z1461,Z1461⟩,⟨Z2507,(R Z6927 u104 104),Z2507,Z2507⟩,Z3475⟩,⟨⟨(R u91 Z538 91),Z4886,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u100 Z1799 100),(R Z5583 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2693,Z7126,Z2693,Z2693⟩,Z3732⟩,⟨⟨(R u71 Z748 71),(R Z5026 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2053 u36 36),Z5764,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2866,(R Z7284 u104 104),Z2866,Z2866⟩,(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4555,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2364 62),(R Z6411 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7733 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4775 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5284 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6984,Z2581,Z2581⟩,Z3546⟩,⟨⟨Z578,(R (R (R Z4910 u20 20) u78 78) u84 84),Z578,Z578⟩,⟨Z1894,(R Z5632 u96 96),Z1894,Z1894⟩,⟨Z2744,Z7177,Z2744,Z2744⟩,Z3780⟩,⟨⟨Z802,(R Z5043 u78 78),Z802,Z802⟩,⟨Z2136,Z5782,Z2136,Z2136⟩,⟨Z2911,Z7332,Z2911,Z2911⟩,(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4166 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2232,Z5809,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7474 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4623,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5186 u20 20) u84 84),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2431,Z6885,Z2431,Z2431⟩,⟨Z3384,Z7780,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),Z4852,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1729,(R Z5309 u86 86),Z1729,Z1729⟩,⟨Z2640,Z7041,Z2640,Z2640⟩,Z3633⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4972 u78 78) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1945,Z5726,Z1945,Z1945⟩,⟨Z2825,Z7236,Z2825,Z2825⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4188 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1041,Z1041⟩,⟨(R u44 Z2254 44),Z5839,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u121 Z3058 121),(R Z7633 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4716,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1385 91),(R (R Z5237 u86 86) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2453,Z6905,Z2453,Z2453⟩,Z3441⟩,⟨⟨(R Z488 u78 78),Z4871,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1755,(R Z5556 u93 93),Z1755,Z1755⟩,⟨Z2661,Z7070,Z2661,Z2661⟩,Z3677⟩,⟨⟨(R u7 Z719 7),(R Z5012 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1993 7),Z5747,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2853,(R Z7256 u28 28),Z2853,Z2853⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4420 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),(R (R Z5153 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2339,Z5864,Z2339,Z2339⟩,⟨(R u62 Z3191 62),Z7698,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4759 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1472 u30 30),(R Z5270 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3500⟩,⟨⟨Z548,Z4891,Z548,Z548⟩,⟨(R u100 Z1854 100),(R Z5606 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2700 100),Z7143,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3739⟩,⟨⟨Z758,(R Z5030 u78 78),Z758,Z758⟩,⟨(R u57 Z2089 57),Z5770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2873,Z7291,Z2873,Z2873⟩,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4564,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5170 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3326,(R Z7740 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),(R Z4780 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1663 1),(R Z5292 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,Z6991,Z2590,Z2590⟩,Z3589⟩,⟨⟨Z589,(R (R (R Z4915 u20 20) u78 78) u84 84),Z589,Z589⟩,⟨Z1902,(R Z5640 u96 96),Z1902,Z1902⟩,⟨Z2764,Z7186,Z2764,Z2764⟩,Z3793⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5052 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2161,Z5786,Z2161,Z2161⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z7381,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4172 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R (R Z5110 u20 20) u84 84) u93 93),Z917,Z917⟩,⟨(R Z2236 u108 108),Z5814,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3020 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4632,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1253 57),(R (R Z5190 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2435,Z6889,Z2435,Z2435⟩,⟨Z3390,Z7802,Z3390,Z3390⟩⟩,⟨⟨Z440,Z4858,Z440,Z440⟩,⟨(R Z1738 u36 36),(R (R Z5512 u93 93) u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2645,Z7047,Z2645,Z2645⟩,Z3642⟩,⟨⟨Z657,(R (R Z4983 u78 78) u96 96),Z657,Z657⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5730,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z2830,Z7242,Z2830,Z2830⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4240 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5140 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5844,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7650 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4741 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5243 u86 86) u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u44 Z2461 44),(R Z6912 u104 104),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3449⟩,⟨⟨(R Z517 u27 27),Z4875,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1788 u36 36),(R Z5563 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z7075,Z2665,Z2665⟩,Z3692⟩,⟨⟨(R u7 Z725 7),(R Z5016 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2016 71),Z5754,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,(R Z7260 u104 104),Z2857,Z2857⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4516,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R (R Z5157 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5869,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3232 u64 64),Z7711,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4763 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1563,(R Z5275 u86 86),Z1563,Z1563⟩,⟨(R u121 Z2544 121),(R Z6941 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3506⟩,⟨⟨(R u44 Z555 44),Z4897,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5612 u96 96),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2709 100),Z7156,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3754⟩,⟨⟨Z772,(R Z5035 u78 78),Z772,Z772⟩,⟨(R u121 Z2117 121),Z5774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2877,(R Z7297 u28 28),Z2877,Z2877⟩,Z4032⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4573,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1171 71),(R (R Z5174 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2408,(R Z6738 u28 28),Z2408,Z2408⟩,⟨Z3352,(R (R Z7749 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z363 71),(R Z4816 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1675 1),(R Z5297 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6996 u28 28) u104 104),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3596⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4920 u20 20) u78 78) u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1919,Z5710,Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),Z7194,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3801⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5792,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z2939 57),(R Z7429 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4178 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5116 u20 20) u84 84) u96 96),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z2240 u108 108),Z5820,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3032 57),(R Z7588 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z269,Z4652,Z269,Z269⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5225 u86 86) u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2441,Z6893,Z2441,Z2441⟩,⟨Z3417,Z7822,Z3417,Z3417⟩⟩,⟨⟨(R Z464 u26 26),Z4863,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1743,(R Z5538 u93 93),Z1743,Z1743⟩,⟨Z2651,Z7052,Z2651,Z2651⟩,Z3649⟩,⟨⟨(R Z677 u30 30),(R Z5003 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5738,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z2838,Z7247,Z2838,Z2838⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4372 u93 93) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5145 u20 20) u84 84),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2295,Z5851,Z2295,Z2295⟩,⟨(R (R Z3121 u108 108) u122 122),Z7672,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4745 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5260 u86 86),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6922 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3470⟩,⟨⟨Z523,Z4882,Z523,Z523⟩,⟨(R u100 Z1793 100),(R Z5574 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2671,Z7080,Z2671,Z2671⟩,Z3713⟩,⟨⟨(R u71 Z740 71),(R Z5021 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2022 71),Z5758,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2862,(R Z7267 u104 104),Z2862,Z2862⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R Z5162 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2356 62),Z6031,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3257,Z7721,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4767 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1597 91),(R Z5279 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2551 121),(R Z6972 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3524⟩,⟨⟨(R u44 Z564 44),Z4901,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1871,(R Z5617 u96 96),Z1871,Z1871⟩,⟨Z2738,(R Z7165 u104 104),Z2738,Z2738⟩,Z3763⟩,⟨⟨Z780,(R Z5039 u78 78),Z780,Z780⟩,⟨(R u121 Z2125 121),Z5778,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2888,(R Z7302 u104 104),Z2888,Z2888⟩,(R (R Z4068 u78 78) u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4595,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1182,(R (R Z5178 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2422,Z6795,Z2422,Z2422⟩,⟨Z3359,(R Z7757 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z386 u104 104),(R Z4827 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u65 Z1695 65),(R Z5301 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z7010,Z2613,Z2613⟩,Z3611⟩,⟨⟨Z609,(R (R Z4929 u78 78) u86 86),Z609,Z609⟩,⟨Z1923,Z5715,Z1923,Z1923⟩,⟨(R u62 Z2780 62),Z7199,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3818⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z2194 44),Z5800,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z2945 57),(R Z7451 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4160 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z859 u89 89),(R (R (R Z5072 u20 20) u84 84) u86 86),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2207,Z5805,Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z7468,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4616,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z5183 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2428,(R (R Z6843 u28 28) u104 104),Z2428,Z2428⟩,⟨Z3378,(R Z7768 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R Z4832 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1704 65),(R Z5306 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z7036,Z2632,Z2632⟩,Z3619⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4935 u78 78) u86 86),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1937,Z5722,Z1937,Z1937⟩,⟨(R u62 Z2789 62),Z7227,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4184 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z2248 44),Z5834,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z3055 121),(R Z7594 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4706,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u91 Z1376 91),(R (R Z5233 u86 86) u93 93),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2450,Z6899,Z2450,Z2450⟩,⟨Z3427,(R Z7835 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z481,Z4868,Z481,Z481⟩,⟨(R u100 Z1752 100),(R Z5549 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2658,Z7062,Z2658,Z2658⟩,Z3670⟩,⟨⟨(R u7 Z713 7),(R Z5009 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1987 7),Z5744,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,(R (R Z7252 u28 28) u104 104),Z2850,Z2850⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4408 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z5150 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2332,Z5859,Z2332,Z2332⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7692 u28 28) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1469 u30 30),(R Z5266 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2509 57),Z6930,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3489⟩,⟨⟨Z541,Z4887,Z541,Z541⟩,⟨Z1817,(R Z5586 u93 93),Z1817,Z1817⟩,⟨Z2694,(R Z7128 u28 28),Z2694,Z2694⟩,Z3733⟩,⟨⟨(R u71 Z749 71),(R Z5027 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2055 u36 36),Z5766,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2868,(R Z7285 u104 104),Z2868,Z2868⟩,(R (R Z3980 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4556,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2365 62),Z6527,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3263 u125 125),(R Z7734 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4777 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5285 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z6985,Z2582,Z2582⟩,Z3547⟩,⟨⟨Z580,(R (R (R Z4911 u20 20) u78 78) u84 84),Z580,Z580⟩,⟨Z1897,(R Z5636 u96 96),Z1897,Z1897⟩,⟨Z2757,(R Z7178 u28 28),Z2757,Z2757⟩,Z3782⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5044 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u44 Z2147 44),Z5783,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z7337,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩,(R Z4100 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4168 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z899 90),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2233,Z5810,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4624,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5187 u20 20) u84 84),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2432,Z6886,Z2432,Z2432⟩,⟨Z3385,Z7781,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),Z4853,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1734 u36 36),(R Z5310 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2642,Z7042,Z2642,Z2642⟩,Z3635⟩,⟨⟨(R Z651 u93 93),(R (R Z4975 u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1949,Z5727,Z1949,Z1949⟩,⟨Z2826,Z7237,Z2826,Z2826⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4204 u86 86) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1044,Z1044⟩,⟨(R u44 Z2255 44),Z5840,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7641,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4733 u20 20) u78 78) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1386 91),(R (R Z5239 u86 86) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2454,Z6906,Z2454,Z2454⟩,Z3443⟩,⟨⟨Z493,Z4872,Z493,Z493⟩,⟨Z1763,(R Z5559 u93 93),Z1763,Z1763⟩,⟨Z2662,Z7071,Z2662,Z2662⟩,Z3689⟩,⟨⟨(R u7 Z720 7),(R Z5013 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1995 7),Z5748,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2854,Z7257,Z2854,Z2854⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4428 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R (R Z5154 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5865,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7703,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4760 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,(R Z5271 u86 86),Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z6937,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3501⟩,⟨⟨(R u44 Z550 44),Z4892,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u100 Z1860 100),(R Z5608 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2703,Z7144,Z2703,Z2703⟩,Z3741⟩,⟨⟨Z761,(R Z5032 u78 78),Z761,Z761⟩,⟨(R u57 Z2095 57),Z5771,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2874,Z7292,Z2874,Z2874⟩,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4565,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5171 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2402,Z6717,Z2402,Z2402⟩,⟨Z3328,(R Z7741 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),(R Z4781 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),(R Z5293 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,(R Z6993 u28 28),Z2596,Z2596⟩,Z3591⟩,⟨⟨Z593,(R (R (R Z4916 u20 20) u78 78) u84 84),Z593,Z593⟩,⟨Z1903,(R Z5642 u96 96),Z1903,Z1903⟩,⟨(R (R Z2766 u118 118) u125 125),Z7191,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3795⟩,⟨⟨(R Z809 u96 96),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2171,Z5789,Z2171,Z2171⟩,⟨(R u57 Z2935 57),(R Z7413 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R (R Z4122 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4174 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z5112 u20 20) u84 84) u93 93),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z2237 u108 108),Z5815,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3021 57),(R Z7529 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,Z4636,Z247,Z247⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5191 u20 20) u84 84),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2437,Z6890,Z2437,Z2437⟩,⟨Z3412,(R Z7809 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z453,Z4859,Z453,Z453⟩,⟨(R u100 Z1739 100),(R (R Z5513 u93 93) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2646,(R Z7048 u104 104),Z2646,Z2646⟩,Z3644⟩,⟨⟨Z663,(R (R Z4985 u78 78) u96 96),Z663,Z663⟩,⟨(R (R Z1973 u104 104) u118 118),Z5732,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2832,(R Z7243 u104 104),Z2832,Z2832⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4241 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1062,(R (R Z5141 u20 20) u84 84),Z1062,Z1062⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5845,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7653,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4742 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5245 u86 86) u96 96),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2463,Z6915,Z2463,Z2463⟩,Z3456⟩,⟨⟨(R Z518 u27 27),Z4876,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1789 u36 36),(R Z5564 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2666,Z7076,Z2666,Z2666⟩,Z3694⟩,⟨⟨(R u71 Z733 71),(R Z5017 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2018 71),Z5755,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,Z7262,Z2858,Z2858⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R (R Z5158 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2347 u125 125),Z5871,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R Z3233 u64 64),(R Z7713 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4764 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1574 u27 27),(R Z5276 u86 86),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),Z6957,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3517⟩,⟨⟨Z557,Z4898,Z557,Z557⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5613 u96 96),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2714 u84 84),Z7157,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3755⟩,⟨⟨Z774,(R Z5036 u78 78),Z774,Z774⟩,⟨(R u121 Z2119 121),Z5775,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z7298,Z2878,Z2878⟩,Z4036⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4575,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1172 71),(R (R Z5175 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2411,Z6753,Z2411,Z2411⟩,⟨Z3353,(R Z7752 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z365 71),(R Z4817 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1689 65),(R Z5298 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u122 122),(R Z6999 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3606⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4923 u78 78) u86 86) u93 93),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1920,Z5711,Z1920,Z1920⟩,⟨(R Z2771 u125 125),Z7195,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3803⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5064 u20 20) u84 84) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5793,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2940 57),(R Z7439 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4137 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4179 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2241,Z5821,Z2241,Z2241⟩,⟨(R u121 Z3045 121),(R Z7589 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z270,Z4660,Z270,Z270⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5226 u86 86) u93 93),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2444,Z6894,Z2444,Z2444⟩,⟨Z3420,(R Z7825 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u90 Z469 90),Z4864,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1746,(R Z5541 u93 93),Z1746,Z1746⟩,⟨Z2652,Z7056,Z2652,Z2652⟩,Z3651⟩,⟨⟨(R Z678 u30 30),(R Z5004 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1977,Z5739,Z1977,Z1977⟩,⟨Z2839,(R Z7248 u28 28),Z2839,Z2839⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4380 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5146 u20 20) u84 84),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2310,Z5855,Z2310,Z2310⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7676,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4747 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5261 u86 86),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6923,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3471⟩,⟨⟨(R u91 Z525 91),Z4883,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u100 Z1794 100),(R Z5575 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2677,(R Z7097 u28 28),Z2677,Z2677⟩,Z3725⟩,⟨⟨(R u71 Z742 71),(R Z5022 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2023 71),Z5759,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,Z7275,Z2863,Z2863⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4544,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R (R Z5163 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2358 62),Z6095,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7722,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4771 u86 86) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1598 91),(R Z5281 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2556,Z6975,Z2556,Z2556⟩,Z3528⟩,⟨⟨Z573,Z4902,Z573,Z573⟩,⟨Z1877,(R Z5621 u96 96),Z1877,Z1877⟩,⟨Z2740,(R Z7166 u104 104),Z2740,Z2740⟩,Z3775⟩,⟨⟨Z782,(R Z5040 u78 78),Z782,Z782⟩,⟨(R u121 Z2126 121),Z5779,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,Z7304,Z2897,Z2897⟩,(R (R Z4072 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4596,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1191,(R (R Z5179 u20 20) u84 84),Z1191,Z1191⟩,⟨Z2423,(R Z6808 u28 28),Z2423,Z2423⟩,⟨Z3372,(R (R Z7760 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4828 u96 96),Z387,Z387⟩,⟨(R u65 Z1698 65),(R Z5302 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z7016,Z2619,Z2619⟩,Z3613⟩,⟨⟨Z615,(R (R Z4930 u78 78) u86 86),Z615,Z615⟩,⟨Z1924,Z5716,Z1924,Z1924⟩,⟨(R u62 Z2781 62),Z7201,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3821⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z2196 44),Z5801,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z2947 57),(R Z7456 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4148 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4161 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),Z864,Z864⟩,⟨Z2226,Z5806,Z2226,Z2226⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7469 u104 104),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4620,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5184 u20 20) u84 84),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2429,(R Z6846 u28 28),Z2429,Z2429⟩,⟨Z3380,Z7775,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R Z4836 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,(R Z5307 u86 86),Z1706,Z1706⟩,⟨Z2634,Z7037,Z2634,Z2634⟩,Z3620⟩,⟨⟨(R Z647 u78 78),(R (R Z4936 u78 78) u86 86),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1939,Z5724,Z1939,Z1939⟩,⟨(R u62 Z2790 62),Z7229,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4186 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1023,Z1023⟩,⟨(R u44 Z2249 44),Z5836,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z3056 121),(R Z7595 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4708,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u91 Z1377 91),(R (R Z5234 u86 86) u93 93),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2451,Z6900,Z2451,Z2451⟩,Z3428⟩,⟨⟨(R u90 Z482 90),Z4869,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u100 Z1753 100),(R Z5550 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2659,(R Z7063 u104 104),Z2659,Z2659⟩,Z3671⟩,⟨⟨(R u7 Z714 7),(R Z5010 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,(R Z7254 u28 28),Z2851,Z2851⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4412 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R (R Z5151 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2334,Z5860,Z2334,Z2334⟩,⟨(R u62 Z3181 62),(R Z7695 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4757 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1470 u30 30),(R Z5267 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2512 57),Z6934,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3491⟩,⟨⟨Z546,Z4888,Z546,Z546⟩,⟨(R u100 Z1847 100),(R Z5599 u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2695 100),(R (R Z7132 u28 28) u104 104),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3735⟩,⟨⟨(R u71 Z751 71),(R Z5028 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2056 u36 36),Z5768,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2869,(R Z7286 u104 104),Z2869,Z2869⟩,(R Z3984 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4560,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5168 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2367 62),(R (R Z6549 u28 28) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3317,(R (R Z7736 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),(R Z4778 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5286 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2586,Z6986,Z2586,Z2586⟩,Z3550⟩,⟨⟨Z583,(R (R (R Z4913 u20 20) u78 78) u84 84),Z583,Z583⟩,⟨Z1898,(R Z5638 u96 96),Z1898,Z1898⟩,⟨Z2758,Z7179,Z2758,Z2758⟩,Z3783⟩,⟨⟨(R Z806 u78 78),(R Z5045 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u44 Z2149 44),Z5784,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z2927 u104 104) u118 118),(R (R Z7357 u28 28) u104 104),(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩,(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4170 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2234,Z5811,Z2234,Z2234⟩,⟨Z3018,Z7510,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4626,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5188 u20 20) u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2433,Z6887,Z2433,Z2433⟩,⟨Z3386,Z7785,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),Z4855,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1735 u36 36),(R Z5312 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2643,(R Z7043 u28 28),Z2643,Z2643⟩,Z3637⟩,⟨⟨Z653,(R (R Z4981 u78 78) u96 96),Z653,Z653⟩,⟨Z1950,Z5728,Z1950,Z1950⟩,⟨Z2827,(R Z7238 u28 28),Z2827,Z2827⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4224 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R (R (R Z5126 u20 20) u84 84) u96 96),Z1046,Z1046⟩,⟨(R u44 Z2258 44),Z5841,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7642,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4734 u78 78) u86 86),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1387 91),(R (R Z5240 u86 86) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2455 44),(R Z6907 u28 28),(R u44 Z2455 44),(R u44 Z2455 44)⟩,Z3446⟩,⟨⟨(R Z514 u27 27),Z4873,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1765,(R Z5560 u93 93),Z1765,Z1765⟩,⟨Z2663,(R Z7072 u28 28),Z2663,Z2663⟩,Z3690⟩,⟨⟨(R u7 Z722 7),(R Z5014 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1996 7),Z5750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,Z7258,Z2855,Z2855⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4440 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),(R (R Z5155 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5866,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3211,Z7704,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4761 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1556,(R Z5273 u86 86),Z1556,Z1556⟩,⟨(R u121 Z2541 121),Z6939,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3503⟩,⟨⟨Z551,Z4893,Z551,Z551⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5609 u96 96),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u100 Z2704 100),Z7152,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3750⟩,⟨⟨Z770,(R Z5033 u78 78),Z770,Z770⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2875,Z7295,Z2875,Z2875⟩,Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4567,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5172 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2404,Z6719,Z2404,Z2404⟩,⟨Z3335,(R Z7742 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),(R Z4782 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1672 1),(R Z5295 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R Z6994 u28 28),Z2602,Z2602⟩,Z3594⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4918 u20 20) u78 78) u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1905,(R Z5643 u96 96),Z1905,Z1905⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7192 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3799⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5790,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2936 57),(R Z7418 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4176 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2238 u108 108),Z5818,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3029 57),(R Z7568 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z267,Z4640,Z267,Z267⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5192 u20 20) u84 84),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2439,(R Z6891 u28 28),Z2439,Z2439⟩,⟨Z3413,(R Z7811 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z461 u26 26),Z4861,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u100 Z1740 100),(R Z5534 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2647,Z7050,Z2647,Z2647⟩,Z3645⟩,⟨⟨Z670,(R (R Z4989 u78 78) u96 96),Z670,Z670⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5733,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z2834,Z7245,Z2834,Z2834⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4244 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5142 u20 20) u84 84),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5846,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7666,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4743 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5258 u86 86),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u44 Z2472 44),Z6916,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3458⟩,⟨⟨(R Z519 u27 27),Z4879,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1790 u36 36),(R Z5565 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2667,(R Z7077 u104 104),Z2667,Z2667⟩,Z3696⟩,⟨⟨(R u71 Z736 71),(R Z5019 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2019 71),Z5756,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2859,Z7263,Z2859,Z2859⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R (R Z5159 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2351 62),Z5872,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3234 u64 64),Z7716,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4765 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1578 u27 27),(R Z5277 u86 86),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3519⟩,⟨⟨(R u44 Z559 44),Z4899,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5614 u96 96),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2719,(R Z7158 u104 104),Z2719,Z2719⟩,Z3756⟩,⟨⟨Z777,(R Z5037 u78 78),Z777,Z777⟩,⟨(R u121 Z2121 121),Z5776,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2884,Z7300,Z2884,Z2884⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4576,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1174 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2413,(R Z6754 u28 28),Z2413,Z2413⟩,⟨Z3355,(R Z7753 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z366 71),(R Z4820 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1692 65),(R Z5299 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7002,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3609⟩,⟨⟨(R Z598 u108 108),(R (R (R Z4924 u78 78) u86 86) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1921,Z5713,Z1921,Z1921⟩,⟨(R u62 Z2774 62),Z7196,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3805⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5798,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2941 57),Z7442,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4180 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u44 Z2243 44),Z5822,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z3046 121),(R Z7590 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z286,Z4665,Z286,Z286⟩,⟨(R u91 Z1372 91),(R (R Z5227 u86 86) u93 93),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2446,Z6895,Z2446,Z2446⟩,⟨Z3422,(R Z7826 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z470,Z4865,Z470,Z470⟩,⟨(R u100 Z1749 100),(R Z5542 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2655,(R Z7058 u28 28),Z2655,Z2655⟩,Z3661⟩,⟨⟨Z705,(R Z5005 u78 78),Z705,Z705⟩,⟨(R u7 Z1981 7),Z5740,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,(R Z7249 u28 28),Z2843,Z2843⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4392 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u93 93),(R (R Z5147 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2316,Z5856,Z2316,Z2316⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7680 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4749 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1430 91),(R Z5262 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6925,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3472⟩,⟨⟨(R u91 Z529 91),Z4884,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u100 Z1796 100),(R Z5576 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7112,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3727⟩,⟨⟨(R u71 Z745 71),(R Z5023 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2044,Z5760,Z2044,Z2044⟩,⟨Z2864,Z7276,Z2864,Z2864⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4548,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R (R Z5164 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2360 62),Z6341,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7725 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4773 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5282 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3531⟩,⟨⟨Z574,(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),Z574,Z574⟩,⟨Z1879,(R Z5623 u96 96),Z1879,Z1879⟩,⟨Z2741,Z7170,Z2741,Z2741⟩,Z3776⟩,⟨⟨Z783,(R Z5041 u78 78),Z783,Z783⟩,⟨(R u121 Z2128 121),Z5780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2899 u64 64),Z7305,(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4600,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1197,(R (R Z5180 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2425,Z6818,Z2425,Z2425⟩,⟨Z3373,(R (R Z7761 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R Z4829 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),(R Z5303 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z7020,Z2620,Z2620⟩,Z3615⟩,⟨⟨Z620,(R (R Z4931 u78 78) u86 86),Z620,Z620⟩,⟨Z1925,Z5717,Z1925,Z1925⟩,⟨(R u62 Z2783 62),Z7203,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3822⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5069 u20 20) u84 84) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z2198 44),Z5802,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z2948 57),Z7458,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31027 ok31027)
