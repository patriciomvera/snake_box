import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s18739 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12215287862) (lf 286725) (lf 286725)) (lf 7046766601) (lf 1826911) (lf 954846692946640920)) (node (node (lf 112710479093893) (lf 116561923440716) (lf 112710479093893) (lf 112710479093893)) (lf 450601) (lf 8781695141208057757862) (lf 1117021359777448042)) (node (node (lf 7822122132367603810436) (lf 9150639029324633423974) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 129207314768067) (lf 202317723664464) (lf 12483657884)) (node (node (lf 6375596055) (lf 936836693490270230) (lf 6375596055) (lf 6375596055)) (lf 14698569875) (lf 3162439) (lf 8265105207707556298792))) (node (node (node (lf 1597603) (lf 15302295652) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 193520556818512) (lf 1053934681110429736)) (node (node (lf 1695883) (lf 131955757547606) (lf 1695883) (lf 1695883)) (lf 105015844126878) (lf 136904835916005) (lf 1026915283241828376)) (node (node (lf 7895918115861830975622) (lf 6125012661583527231496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 114362968260804) (lf 16510632146) (lf 128654941323370)) (node (node (lf 123705863905425) (lf 972885282389688388) (lf 123705863905425) (lf 123705863905425)) (lf 52232641372183) (lf 3359067) (lf 100067639132214))) (node (node (node (lf 188423) (lf 1053958873117704276) (lf 188423) (lf 188423)) (lf 12819243183) (lf 15369789603) (lf 136351925231736)) (node (node (lf 10805715081) (lf 136355548954736) (lf 10805715081) (lf 10805715081)) (lf 1613893) (lf 1630363545428901930) (lf 117657945423896)) (node (node (lf 119307817394313) (lf 104465416912904) (lf 119307817394313) (lf 119307817394313)) (lf 13893198023) (lf 16712130793) (lf 1008923974744932438)) (node (node (lf 15369347235) (lf 8781695105466144456742) (lf 15369347235) (lf 15369347235)) (lf 66526963769431) (lf 3359083) (lf 125356809224292))) (node (node (node (lf 1138699) (lf 1080987067951743072) (lf 1138699) (lf 1138699)) (lf 797232803100295312) (lf 1892455) (lf 1026938372113596502)) (node (node (lf 1220629) (lf 9150566962934502342742) (lf 1220629) (lf 1220629)) (lf 12027736550504854511622) (lf 132507192090831) (lf 9150548914451132366872)) (node (node (lf 120409073868947) (lf 8781650052977196253192) (lf 120409073868947) (lf 120409073868947)) (lf 1008921229322190992) (lf 3211529) (lf 116559507521576)) (node (node (lf 1026919682631024772) (lf 1044953873557291096) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 1117012018962530456) (lf 3424633) (lf 1026937274816561236)))) (node (node (node (node (lf 1138821) (lf 1116992775226589238) (lf 1138821) (lf 1138821)) (lf 128104447402121) (lf 6376087639) (lf 12080873607)) (node (node (lf 7526974222789667537028) (lf 117661971955796) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 335897) (lf 1908841) (lf 1116978479696379928)) (node (node (lf 84022336846697872777953286) (lf 5682227753418909384712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8634058123378647646346) (lf 16175194289) (lf 126455381196902)) (node (node (lf 14966595743) (lf 972874286602321942) (lf 14966595743) (lf 14966595743)) (lf 1531272257522515988) (lf 3293511) (lf 9150548923247225389096))) (node (node (node (lf 4630618117) (lf 16644472952) (lf 4630618117) (lf 4630618117)) (lf 8633913991695816810634) (lf 123710025113761) (lf 100067638829110)) (node (node (lf 1433759) (lf 131956025983066) (lf 1433759) (lf 1433759)) (lf 4765294659) (lf 136905372803301) (lf 819754098428919832)) (node (node (lf 1677910025) (lf 8781343808202534502408) (lf 1677910025) (lf 1677910025)) (lf 114362968211596) (lf 974951) (lf 1523868)) (node (node (lf 1008894837687255184) (lf 1071965573703647302) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 135804250415303) (lf 3490139) (lf 117659825176662))) (node (node (node (lf 1237127) (lf 1008923976355545174) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 15772442819) (lf 14630838362)) (node (node (lf 14027071633) (lf 8265105231896812109908) (lf 14027071633) (lf 14027071633)) (lf 125907840311491) (lf 131407411765419) (lf 126454038577176)) (node (node (lf 972861642219094152) (lf 999895883427069960) (lf 972861642219094152) (lf 972861642219094152)) (lf 16040714439) (lf 25636552814) (lf 819754099502661672)) (node (node (lf 15369347241) (lf 972885283463430212) (lf 15369347241) (lf 15369347241)) (lf 53332287332377) (lf 3506539) (lf 136351925502072))) (node (node (node (lf 1155211) (lf 1053968768722354278) (lf 1155211) (lf 1155211)) (lf 1080961228892078224) (lf 61029808136231) (lf 1035947770391609434)) (node (node (lf 99516339626131) (lf 9150593984532266614870) (lf 99516339626131) (lf 99516339626131)) (lf 1035941177349128326) (lf 131407411994831) (lf 9150593950447406153752)) (node (node (lf 8043618172539877081226) (lf 96767761809420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1728595) (lf 3244303) (lf 125355600674856)) (node (node (lf 88859811120685952352403462) (lf 8560262135479863541828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 52232909840411) (lf 3187075) (lf 981902378054402134)))) (node (node (node (node (lf 1204359) (lf 123157786034272) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 1008928926708973774) (lf 119857237549146)) (node (node (lf 81605370723245044590002182) (lf 126458065109076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12752216234) (lf 66528037642343) (lf 8633832914803465977880)) (node (node (lf 100615582834835) (lf 5682272789415183171592) (lf 100615582834835) (lf 100615582834835)) (lf 44535388921869) (lf 16174948529) (lf 12483723420)) (node (node (lf 12819095703) (lf 972874286870757402) (lf 12819095703) (lf 12819095703)) (lf 119311307415701) (lf 3490125) (lf 8634103139577201721384))) (node (node (node (lf 13221568645) (lf 1035940076561678412) (lf 13221568645) (lf 13221568645)) (lf 11611234445) (lf 1013431976446263456) (lf 117659824906326)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 14161584323) (lf 9150666052579048063144) (lf 981883685014552600)) (node (node (lf 88520954929301) (lf 855775197792616456) (lf 88520954929301) (lf 88520954929301)) (lf 6375989323) (lf 16712130775) (lf 136351925371000)) (node (node (lf 1859747) (lf 1044953871544025176) (lf 1859747) (lf 1859747)) (lf 9076798002144061571222) (lf 3490145) (lf 131953476337776))) (node (node (node (lf 9739988966106397196292) (lf 1008926175378800730) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8781505959783715651750) (lf 1603338648727339076) (lf 15436177510)) (node (node (lf 1812127763) (lf 8412724220483030745172) (lf 1812127763) (lf 1812127763)) (lf 125907840311429) (lf 129207784521898) (lf 9150503878454858579992)) (node (node (lf 10404368998033136959498) (lf 7453376393276635529224) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 62128917192781) (lf 2040033) (lf 981883686088294440)) (node (node (lf 12148121733) (lf 972888581998313546) (lf 12148121733) (lf 12148121733)) (lf 136903762043093) (lf 3408241) (lf 14631141466))) (node (node (node (lf 1155085) (lf 1117021362528911466) (lf 1155085) (lf 1155085)) (lf 105015642742935) (lf 135805324288167) (lf 1026943869671735392)) (node (node (lf 99516339658901) (lf 8412724223781565628506) (lf 99516339658901) (lf 99516339658901)) (lf 99739700883462732043010058) (lf 8855513644349823500462) (lf 9150638986443679940632)) (node (node (lf 88521223348365) (lf 936845488912203788) (lf 88521223348365) (lf 88521223348365)) (lf 14430150867) (lf 3326231) (lf 136350717116456)) (node (node (lf 127005875298467) (lf 8191327257303536304202) (lf 127005875298467) (lf 127005875298467)) (lf 1558295504352788506) (lf 3383707) (lf 1053962171115716698)))) (node (node (node (node (lf 1335435) (lf 14228553812) (lf 1335435) (lf 1335435)) (lf 102815948431523) (lf 1004422578034032798) (lf 102265856811048)) (node (node (lf 1433745) (lf 119861129461846) (lf 1433745) (lf 1433745)) (lf 105015911309487) (lf 62129454227497) (lf 11543969816)) (node (node (lf 100615985488019) (lf 7453160220494521352200) (lf 100615985488019) (lf 100615985488019)) (lf 114912724082885) (lf 811091) (lf 117659825045590)) (node (node (lf 123705863954589) (lf 108863463620678) (lf 123705863954589) (lf 123705863954589)) (lf 118761551593620) (lf 3424597) (lf 8855473075661373751336))) (node (node (node (lf 1220741) (lf 981901279079645268) (lf 1220741) (lf 1220741)) (lf 3154468903) (lf 7181492323) (lf 12214919222)) (node (node (lf 9731940489) (lf 131956831289446) (lf 9731940489) (lf 9731940489)) (lf 15235342531) (lf 1117024664621449384) (lf 100065759117336)) (node (node (lf 119307280507017) (lf 8781397851398063046664) (lf 119307280507017) (lf 119307280507017)) (lf 14027448523) (lf 16577650871) (lf 15302099044)) (node (node (lf 11611218083) (lf 972874287676063782) (lf 11611218083) (lf 11611218083)) (lf 1777753) (lf 3424613) (lf 1026920782142144566))) (node (node (node (lf 6198790635083801870468) (lf 1080983769416859738) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390276241) (lf 15638241507) (lf 16644137080)) (node (node (lf 10403111059) (lf 9150639019429028773972) (lf 10403111059) (lf 10403111059)) (lf 1026937276495052932) (lf 7449960551) (lf 9150539907251877609496)) (node (node (lf 102814874558611) (lf 8191264170624869285896) (lf 102814874558611) (lf 102814874558611)) (lf 132506252353741) (lf 3318163) (lf 1116991674909655080)) (node (node (lf 810742502202294404) (lf 1044957171152650334) (lf 810742502202294404) (lf 810742502202294404)) (lf 136903762026649) (lf 3506545) (lf 16107536496))) (node (node (node (lf 95118293082253) (lf 131953610063926) (lf 95118293082253) (lf 95118293082253)) (lf 135252682399910) (lf 135805726941351) (lf 1053968765970890854)) (node (node (lf 117110136316053) (lf 9150639022727563657306) (lf 117110136316053) (lf 117110136316053)) (lf 120410282221763) (lf 1974385) (lf 1035920283741765672)) (node (node (lf 86321998758028) (lf 891800697082265620) (lf 86321998758028) (lf 86321998758028)) (lf 14698602707) (lf 3309863) (lf 8412670153098246389800)) (node (node (lf 8486322024707295297670) (lf 8781695128555888640080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 122060489244826) (lf 3506559) (lf 1117018063457157220))))) (node (node (node (node (node (lf 548869) (lf 954863188640956470) (lf 548869) (lf 548869)) (lf 11879653543) (lf 53332690034775) (lf 954846693215076376)) (node (node (lf 112711552835717) (lf 126457528238156) (lf 112711552835717) (lf 112711552835717)) (lf 450585) (lf 9076843046387410583718) (lf 1117024658312331376)) (node (node (lf 7822230218758660702340) (lf 9150666050922397696102) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8043708269824413548682) (lf 16175194345) (lf 1409180)) (node (node (lf 10805829787) (lf 972865490509299734) (lf 10805829787) (lf 10805829787)) (lf 8043744303020015894674) (lf 3211591) (lf 8412679160297501147176))) (node (node (node (lf 7158066364012550996100) (lf 15436513382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 129205167022243) (lf 193520556769360) (lf 1116985075893731368)) (node (node (lf 1302663) (lf 136353804124246) (lf 1302663) (lf 1302663)) (lf 105015575691422) (lf 136905372803303) (lf 1053936881006100504)) (node (node (lf 7896026205551422750854) (lf 6272586614173472079880) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 936861435992506508) (lf 991351) (lf 131953476206704)) (node (node (lf 1008894837821505688) (lf 999906880153960516) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103367511432038939215151126) (lf 3391835) (lf 12483723436))) (node (node (node (lf 319495) (lf 1080980470881976404) (lf 319495) (lf 319495)) (lf 16040468655) (lf 15772475619) (lf 13691347020)) (node (node (lf 11879456905) (lf 8043744298613848326220) (lf 11879456905) (lf 11879456905)) (lf 55531042086981) (lf 1630361895557480490) (lf 119856968712216)) (node (node (lf 720660063086346376) (lf 909823890879496200) (lf 720660063086346376) (lf 720660063086346376)) (lf 14966972619) (lf 16712016089) (lf 1008926173768187994)) (node (node (lf 15369412771) (lf 8191327239711350259754) (lf 15369412771) (lf 15369412771)) (lf 53332287348761) (lf 3391851) (lf 126456320852070))) (node (node (node (lf 106507) (lf 1117015864970772576) (lf 106507) (lf 106507)) (lf 1080961229026328744) (lf 61029942616135) (lf 1080981567642140758)) (node (node (lf 86321931657363) (lf 8412724221582542372950) (lf 86321931657363) (lf 86321931657363)) (lf 98531217821735768159698950) (lf 132507192090799) (lf 8265123213309972791320)) (node (node (lf 6862900449933387776138) (lf 8781695088973470040072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8855446076609906966672) (lf 3227913) (lf 117659019165736)) (node (node (lf 1026919682631073924) (lf 7969930296323065118788) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 1117015867454570648) (lf 3449251) (lf 1035944474071318612)))) (node (node (node (node (lf 1204357) (lf 1523892) (lf 1204357) (lf 1204357)) (lf 11879653513) (lf 123710025195735) (lf 12483526795)) (node (node (lf 7527046280383705464964) (lf 119860995244116) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 991273) (lf 62129454243941) (lf 92369177608216)) (node (node (lf 84023517546408279848181766) (lf 7453115184498247565320) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 8634058124478159274122) (lf 132507191877809) (lf 128654404452458)) (node (node (lf 10671579287) (lf 1044939577221775382) (lf 10671579287) (lf 10671579287)) (lf 1531270608053633044) (lf 3342663) (lf 8412724196293774934056))) (node (node (node (lf 9463472261) (lf 954875283268862028) (lf 9463472261) (lf 9463472261)) (lf 8633913990596238000266) (lf 15101272273) (lf 12483723403)) (node (node (lf 1695903) (lf 136354072559706) (lf 1695903) (lf 1695903)) (lf 5033746499) (lf 132506789388457) (lf 102266662223896)) (node (node (lf 5972893719) (lf 972865489569775624) (lf 5972893719) (lf 5972893719)) (lf 5436465223) (lf 974935) (lf 116560716070996)) (node (node (lf 2886000675) (lf 999913477223727184) (lf 2886000675) (lf 2886000675)) (lf 118211661586583) (lf 3318163) (lf 119858848432218))) (node (node (node (lf 1368199) (lf 1035945574119817302) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 15772442787) (lf 15033491552)) (node (node (lf 14027202705) (lf 9150548947436481200212) (lf 14027202705) (lf 14027202705)) (lf 125908377182403) (lf 130857656139978) (lf 128653061865496)) (node (node (lf 972865490711134344) (lf 1044931879700856840) (lf 972865490711134344) (lf 972865490711134344)) (lf 16040845519) (lf 25636552798) (lf 102266662354984)) (node (node (lf 12148088965) (lf 1044942877501489220) (lf 12148088965) (lf 12148088965)) (lf 66526426865689) (lf 3285391) (lf 13691617356))) (node (node (node (lf 1269899) (lf 1080990366486626406) (lf 1269899) (lf 1269899)) (lf 1482900) (lf 108203214782563847118798918) (lf 1053962168901124186)) (node (node (lf 117108525670547) (lf 8634112172065223917654) (lf 117108525670547) (lf 117108525670547)) (lf 1035945575865442438) (lf 131407411994799) (lf 9150611964845915668504)) (node (node (lf 88521223397525) (lf 891800696545394700) (lf 88521223397525) (lf 88521223397525)) (lf 5839167571) (lf 3260687) (lf 126455112319016)) (node (node (lf 100616656707747) (lf 8781650085962545086532) (lf 100616656707747) (lf 100616656707747)) (lf 1558297154224275530) (lf 3219847) (lf 1080981569856733270)))) (node (node (node (node (lf 1335431) (lf 128655344173162) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 1008928926708973726) (lf 123155772432480)) (node (node (lf 1187979) (lf 128657088397396) (lf 1187979) (lf 1187979)) (lf 12752216218) (lf 62129454243881) (lf 8855193843688383250456)) (node (node (lf 118207768879251) (lf 720658412878348296) (lf 118207768879251) (lf 118207768879251)) (lf 42336231399437) (lf 1085498367650955440) (lf 1474716)) (node (node (lf 14966579351) (lf 8191327230915257237530) (lf 14966579351) (lf 14966579351)) (lf 118761551708356) (lf 3244369) (lf 8855464068462118993960))) (node (node (node (lf 10000375941) (lf 1080976072835465292) (lf 10000375941) (lf 10000375941)) (lf 11879686285) (lf 1859683) (lf 119858848129114)) (node (node (lf 1140957193) (lf 131956697071716) (lf 1140957193) (lf 1140957193)) (lf 15235326147) (lf 1080992019110461608) (lf 1008905282778824728)) (node (node (lf 84122774184073) (lf 7305658325498614562824) (lf 84122774184073) (lf 84122774184073)) (lf 7449731147) (lf 16712130743) (lf 14228357204)) (node (node (lf 11476983971) (lf 1044957170078908510) (lf 11476983971) (lf 11476983971)) (lf 9076770979996205891734) (lf 3514795) (lf 136351522848888))) (node (node (node (lf 9740061023700435124228) (lf 1026940573888315482) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318524526761) (lf 195720049893474) (lf 15704580202)) (node (node (lf 10134659219) (lf 9150593983432754987092) (lf 10134659219) (lf 10134659219)) (lf 1026937276964839618) (lf 1957999) (lf 8412670144302153367576)) (node (node (lf 87421711769747) (lf 8191246156226359771144) (lf 87421711769747) (lf 87421711769747)) (lf 12396644407632502292496) (lf 1974497) (lf 1008905283852566568)) (node (node (lf 15369412781) (lf 972891880533196880) (lf 15369412781) (lf 15369412781)) (lf 119311441764505) (lf 3441009) (lf 15033794656))) (node (node (node (lf 1206973497100812292) (lf 1117024661063794800) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 135802505322647) (lf 128108608413863) (lf 1035951068926492768)) (node (node (lf 117108525703317) (lf 8486511200076538052698) (lf 117108525703317) (lf 117108525703317)) (lf 99740291179273090748661770) (lf 1080995317913600174) (lf 9150666008041444212760)) (node (node (lf 720662262378037388) (lf 8191327223218675843084) (lf 720662262378037388) (lf 720662262378037388)) (lf 14698586323) (lf 3195163) (lf 8633995053186144632872)) (node (node (lf 127005875364007) (lf 8781650089261079969866) (lf 127005875364007) (lf 127005875364007)) (lf 122610245001371) (lf 3408255) (lf 1080983768879988826)))) (node (node (node (node (lf 1597579) (lf 14362771542) (lf 1597579) (lf 1597579)) (lf 129204227498147) (lf 1843297) (lf 11275395112)) (node (node (lf 1695889) (lf 123159664394326) (lf 1695889) (lf 1695889)) (lf 105015911309471) (lf 66527500738601) (lf 954857689203769368)) (node (node (lf 118209782145171) (lf 7969669054559328321544) (lf 118209782145171) (lf 118209782145171)) (lf 114912724082829) (lf 2023651) (lf 119858848301146)) (node (node (lf 88521223381137) (lf 114361021759568) (lf 88521223381137) (lf 88521223381137)) (lf 1761367) (lf 3473749) (lf 9150620980841263448104))) (node (node (node (lf 13221666949) (lf 1008922876843917396) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 15504023779) (lf 1523851)) (node (node (lf 10805715085) (lf 136354877866086) (lf 10805715085) (lf 10805715085)) (lf 14161633475) (lf 61030076604459) (lf 1116994972370796568)) (node (node (lf 88520954912905) (lf 7305676339897124077576) (lf 88520954912905) (lf 88520954912905)) (lf 14027448519) (lf 1117028512710705334) (lf 16644276344)) (node (node (lf 12148088995) (lf 1044931881714122790) (lf 12148088995) (lf 12148088995)) (lf 53332287348821) (lf 3457381) (lf 1523884))) (node (node (node (lf 684626317392527492) (lf 1117012566435889242) (lf 684626317392527492) (lf 684626317392527492)) (lf 132503030833321) (lf 15369789637) (lf 1026932874555457612)) (node (node (lf 14161207443) (lf 8412697199984778100822) (lf 14161207443) (lf 14161207443)) (lf 8412670172895966150788) (lf 7449960495) (lf 8043744270026546003992)) (node (node (lf 120407060603027) (lf 8191327221019652587528) (lf 120407060603027) (lf 120407060603027)) (lf 123709085556881) (lf 3482023) (lf 100066832859176)) (node (node (lf 1026919682631073954) (lf 1071978768916922462) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1117015867454570708) (lf 3252619) (lf 16644407416))) (node (node (node (lf 112710479126669) (lf 136351656640566) (lf 112710479126669) (lf 112710479126669)) (lf 135252682399894) (lf 131407143297191) (lf 1080990363735162982)) (node (node (lf 99516339626117) (lf 9150621011627589025888) (lf 99516339626117) (lf 99516339626117)) (lf 129206375243971) (lf 1657386792662138960) (lf 1116985077034582056)) (node (node (lf 87971467526284) (lf 936836693356052500) (lf 87971467526284) (lf 87971467526284)) (lf 14430134467) (lf 3350935) (lf 8634031081983163662376)) (node (node (lf 1384489) (lf 8560289168072744091736) (lf 1384489) (lf 1384489)) (lf 122060489179290) (lf 98966248185880) (lf 1117019162968784998))))) (node (node (node (node (node (lf 548899) (lf 981884786405228598) (lf 548899) (lf 548899)) (lf 11342766217) (lf 6510338139) (lf 1008889888743620632)) (node (node (lf 112711552966797) (lf 131955086458956) (lf 112711552966797) (lf 112711552966797)) (lf 991287) (lf 9076870068535266164902) (lf 756690509506084888)) (node (node (lf 7822230220957683957892) (lf 9150666053121420951658) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8634004080183119200394) (lf 132507192074417) (lf 117659288174678)) (node (node (lf 10805829783) (lf 1044923084547358742) (lf 10805829783) (lf 10805829783)) (lf 48933972254741) (lf 3227975) (lf 8486466136592473571368))) (node (node (node (lf 872488965) (lf 15704948842) (lf 872488965) (lf 872488965)) (lf 6862972516324592599178) (lf 15101321433) (lf 12483657867)) (node (node (lf 1433735) (lf 123159932829786) (lf 1433735) (lf 1433735)) (lf 860289795624386718) (lf 132506789404841) (lf 1080958478770372632)) (node (node (lf 1253401) (lf 7305604282303086018568) (lf 1253401) (lf 1253401)) (lf 114362968260748) (lf 8121147495) (lf 136351522717816)) (node (node (lf 1008894837821505680) (lf 1071964474192019524) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 119311441748167) (lf 3440987) (lf 1474732))) (node (node (node (lf 581639) (lf 1117009267901005908) (lf 581639) (lf 581639)) (lf 11745452199) (lf 15504007363) (lf 14228185172)) (node (node (lf 14026940553) (lf 8634112166567665778764) (lf 14026940553) (lf 14026940553)) (lf 11953940561512599404548) (lf 13355938164155175485482) (lf 123155503644696)) (node (node (lf 7969714099905612644488) (lf 936845488643768328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16040714443) (lf 136905708339416) (lf 1117018062383415396)) (node (node (lf 12148121769) (lf 118760007925848) (lf 12148121769) (lf 12148121769)) (lf 66526426882073) (lf 3441003) (lf 128655344107626))) (node (node (node (lf 221195) (lf 1080989266974998628) (lf 221195) (lf 221195)) (lf 1080961229026328720) (lf 61029942616103) (lf 1008926172627337306)) (node (node (lf 99516071190675) (lf 8486511197877514797142) (lf 99516071190675) (lf 99516071190675)) (lf 127008023044291) (lf 132507192058063) (lf 9150566928849641881624)) (node (node (lf 8043492070650799079562) (lf 792716007184711692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1080987069898670224) (lf 3195149) (lf 119858042454056)) (node (node (lf 88859811084653856798556166) (lf 8560226106682844512324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1117015867454554264) (lf 3473785) (lf 1053958872580833364)))) (node (node (node (node (lf 1335429) (lf 116560716267604) (lf 1335429) (lf 1335429)) (lf 15637815465) (lf 122610245099727) (lf 1278087)) (node (node (lf 7527046286980775231620) (lf 123159530176596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 991257) (lf 66527500755045) (lf 7527028270378879615000)) (node (node (lf 84023517546408279781031942) (lf 8190984947447971807240) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1679437) (lf 16175145169) (lf 131952939335792)) (node (node (lf 12819095707) (lf 8191327228716233981974) (lf 12819095707) (lf 12819095707)) (lf 1531272257522401300) (lf 3244363) (lf 9150593959243499175976))) (node (node (node (lf 10000343173) (lf 981896881033134156) (lf 10000343173) (lf 10000343173)) (lf 8633913991695749628042) (lf 15101272225) (lf 1474695)) (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 13356277955) (lf 136904835899561) (lf 12080840728)) (node (node (lf 1677893641) (lf 1044923083607834632) (lf 1677893641) (lf 1677893641)) (lf 7449747535) (lf 974903) (lf 117660227698774)) (node (node (lf 1368227) (lf 1071971071261786192) (lf 1368227) (lf 1368227)) (lf 9076798002144061571270) (lf 3375457) (lf 123157383315552))) (node (node (node (lf 1630343) (lf 1080981570393604182) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 8634112179769926238370) (lf 15301927012)) (node (node (lf 7674638256168252833928) (lf 8265123246295321624660) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 125908377247941) (lf 130857656139946) (lf 131951596797976)) (node (node (lf 972865490711117960) (lf 1071961174046523400) (lf 972865490711117960) (lf 972865490711117960)) (lf 8781650092566125297862) (lf 25636487262) (lf 12080971816)) (node (node (lf 15369412777) (lf 936857585956028486) (lf 15369412777) (lf 15369412777)) (lf 66526963769369) (lf 3309935) (lf 14228488276))) (node (node (node (lf 1400971) (lf 1117019163505655910) (lf 1400971) (lf 1400971)) (lf 1499191) (lf 128108608643239) (lf 1080983766665396314)) (node (node (lf 117110136283283) (lf 9150621006130030886998) (lf 117110136283283) (lf 117110136283283)) (lf 1663051) (lf 1080995317913796814) (lf 8634112137980363456536)) (node (node (lf 88521223397517) (lf 999887087602483212) (lf 88521223397517) (lf 88521223397517)) (lf 6107603027) (lf 3162391) (lf 128654135607336)) (node (node (lf 100617059377319) (lf 8781695121958818873412) (lf 100617059377319) (lf 100617059377319)) (lf 1558297154224275482) (lf 3416479) (lf 1117010366875762774)))) (node (node (node (node (lf 1597575) (lf 136351925567608) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 1008928926708908190) (lf 128653330571370)) (node (node (lf 1187975) (lf 131955623329876) (lf 1187975) (lf 1187975)) (lf 104466155389082) (lf 66527500754985) (lf 9150341748868272947224)) (node (node (lf 100615985504407) (lf 6272568599774962565128) (lf 100615985504407) (lf 100615985504407)) (lf 44535388872717) (lf 974947) (lf 112162266906700)) (node (node (lf 14966841503) (lf 12752126112) (lf 14966841503) (lf 14966841503)) (lf 118761551708308) (lf 3375445) (lf 9150611973642008690728))) (node (node (node (lf 1155205) (lf 1117004869854494796) (lf 1155205) (lf 1155205)) (lf 96768634470540) (lf 6913040483) (lf 136351522545784)) (node (node (lf 5435957261) (lf 136354743648356) (lf 5435957261) (lf 5435957261)) (lf 13624729795) (lf 1117020816129425576) (lf 1053941279052611608)) (node (node (lf 119307280507029) (lf 7453232278088559411208) (lf 119307280507029) (lf 119307280507029)) (lf 6375989319) (lf 16577781975) (lf 14362574934)) (node (node (lf 15235080355) (lf 1071978767843180638) (lf 15235080355) (lf 15235080355)) (lf 9076798002144061472918) (lf 3375461) (lf 102266796605494))) (node (node (node (lf 92919001325701) (lf 1035947773143072858) (lf 92919001325701) (lf 92919001325701)) (lf 132503030849709) (lf 195719848542276) (lf 16107233392)) (node (node (lf 10403094675) (lf 8634112170965712289876) (lf 10403094675) (lf 10403094675)) (lf 954875284410613892) (lf 7584211051) (lf 8486457120597125791768)) (node (node (lf 102815008792731) (lf 8781541966586139164680) (lf 102815008792731) (lf 102815008792731)) (lf 123709085573325) (lf 16644964576) (lf 1053941280126353448)) (node (node (lf 15369347205) (lf 999917876343980120) (lf 15369347205) (lf 15369347205)) (lf 136903762043033) (lf 3457393) (lf 15302230116))) (node (node (node (lf 9887797105876965343236) (lf 112162400469046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 135801968320663) (lf 131407143526567) (lf 1080987065200279648)) (node (node (lf 99516071190661) (lf 8855446081551400173658) (lf 99516071190661) (lf 99516071190661)) (lf 120410416455883) (lf 1080995317645164718) (lf 11275567144)) (node (node (lf 87971467575444) (lf 8781623033578455236620) (lf 87971467575444) (lf 87971467575444)) (lf 14295916739) (lf 3162407) (lf 7896161319033439420456)) (node (node (lf 6715398561535624495238) (lf 8191327260602071187536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 120410684874907) (lf 3441023) (lf 1117012565899018330)))) (node (node (node (node (lf 1335443) (lf 14631207002) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 53332690018385) (lf 11275427880)) (node (node (lf 1302667) (lf 125358687682646) (lf 1302667) (lf 1302667)) (lf 105015844192430) (lf 66528037642281) (lf 963864888458526744)) (node (node (lf 118209782210711) (lf 8191029983444245594120) (lf 118209782210711) (lf 118209782210711)) (lf 112713566560397) (lf 2023635) (lf 123157383184480)) (node (node (lf 123705863938201) (lf 118759068270680) (lf 123705863938201) (lf 123705863938201)) (lf 52232775721031) (lf 3490133) (lf 9150638995239772962856))) (node (node (node (lf 1613957) (lf 1026937275353432148) (lf 1613957) (lf 1613957)) (lf 11879702699) (lf 15772459235) (lf 125356808953956)) (node (node (lf 11879456909) (lf 131957099724906) (lf 11879456909) (lf 11879456909)) (lf 15235375299) (lf 1630363545429098570) (lf 112160387203096)) (node (node (lf 119307817394325) (lf 7453250292487068925960) (lf 119307817394325) (lf 119307817394325)) (lf 14966989007) (lf 2039929) (lf 1053958871507091540)) (node (node (lf 15369314467) (lf 1044939578295517222) (lf 15369314467) (lf 15369314467)) (lf 66526426882133) (lf 3506533) (lf 112162669690956))) (node (node (node (lf 756683911430455428) (lf 1026943872423198816) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030833297) (lf 15638241477) (lf 1035940073810214988)) (node (node (lf 14161240211) (lf 8486484176279750525014) (lf 14161240211) (lf 14161240211)) (lf 1026937276964839556) (lf 110620845065368920025317422) (lf 8265105198911463276568)) (node (node (lf 120409073885339) (lf 8560262102494514708488) (lf 120409073885339) (lf 120409073885339)) (lf 132505178579089) (lf 3514795) (lf 12483625000)) (node (node (lf 1026915284316078212) (lf 1071984266475061352) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 1008925627905638552) (lf 3375481) (lf 1117004869317623884))) (node (node (node (lf 112711552868493) (lf 1035944475010842708) (lf 112711552868493) (lf 112711552868493)) (lf 135252212498582) (lf 9076870068535266394310) (lf 1117019160754192486)) (node (node (lf 117110136348821) (lf 9150639026026098540640) (lf 117110136348821) (lf 117110136348821)) (lf 129207314784459) (lf 202317723713640) (lf 12081004700)) (node (node (lf 2080595991) (lf 8781650059574266019860) (lf 2080595991) (lf 2080595991)) (lf 14430134419) (lf 3178821) (lf 9150539916047970631720)) (node (node (lf 2751782921) (lf 8781650096957661364312) (lf 2751782921) (lf 2751782921)) (lf 120410617757850) (lf 10201653272) (lf 1117021361992040554))))) (node (node (node (node (node (lf 1106053) (lf 1008906384169500726) (lf 1106053) (lf 1106053)) (lf 15637749927) (lf 6510338135) (lf 1026904287253135384)) (node (node (lf 6346382602072256233604) (lf 136353133035596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8120623129) (lf 9076870067985174806694) (lf 94568470216728)) (node (node (lf 1237015) (lf 5534653800828964536328) (lf 1237015) (lf 1237015)) (lf 8634058124478226456714) (lf 16175194321) (lf 125355869569124)) (node (node (lf 12819112095) (lf 882802294054748182) (lf 12819112095) (lf 12819112095)) (lf 1531272257522516036) (lf 3260743) (lf 8634040089182418419752))) (node (node (node (lf 4630585349) (lf 16107602032) (lf 4630585349) (lf 4630585349)) (lf 8633859947400709554314) (lf 123710025179297) (lf 1409163)) (node (node (lf 1695879) (lf 128657491050586) (lf 1695879) (lf 1695879)) (lf 1597507) (lf 136904835915945) (lf 1116987275789402136)) (node (node (lf 1677910037) (lf 7453178234893030866952) (lf 1677910037) (lf 1677910037)) (lf 112713499443340) (lf 8121147479) (lf 12215091254)) (node (node (lf 1008894837821472912) (lf 999907979665588294) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 135804653084887) (lf 3473755) (lf 116560313548884))) (node (node (node (lf 1122439) (lf 981902378591273046) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 15504007331) (lf 14362402902)) (node (node (lf 11879587985) (lf 8043744303011894837332) (lf 11879587985) (lf 11879587985)) (lf 117111747289283) (lf 131407411962027) (lf 125354526933016)) (node (node (lf 972865490711134356) (lf 972874285662797832) (lf 972865490711134356) (lf 972865490711134356)) (lf 14966972615) (lf 210014640652382) (lf 11544100904)) (node (node (lf 11611218053) (lf 122058542809182) (lf 11611218053) (lf 11611218053)) (lf 66526963769429) (lf 3457387) (lf 131953878990960))) (node (node (node (lf 614411) (lf 1117018063994028132) (lf 614411) (lf 614411)) (lf 1080961229026295952) (lf 57731273252903) (lf 1026940571136852058)) (node (node (lf 117108257235091) (lf 8855446079352376918102) (lf 117108257235091) (lf 117108257235091)) (lf 963883583311200390) (lf 132507192058031) (lf 8412724187497681911832)) (node (node (lf 8043618172539944263818) (lf 8191029985643268849676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1080987069898653840) (lf 3244301) (lf 123156577386536)) (node (node (lf 88859811120685952419553286) (lf 8191327254005001420868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1794139) (lf 3506553) (lf 1117009267364134996)))) (node (node (node (node (lf 1597573) (lf 119859251150938) (lf 1597573) (lf 1597573)) (lf 15637749897) (lf 122610245099679) (lf 1278091)) (node (node (lf 385055) (lf 125358553464916) (lf 385055) (lf 385055)) (lf 105015911211163) (lf 57731273498665) (lf 8412471985918548705304)) (node (node (lf 87421443301523) (lf 7969660047360073564168) (lf 87421443301523) (lf 87421443301523)) (lf 44535388921925) (lf 16175145137) (lf 136350985846904)) (node (node (lf 14966579355) (lf 8560262110191096102934) (lf 14966579355) (lf 14966579355)) (lf 117112149942421) (lf 3293515) (lf 8486529186987256873000))) (node (node (node (lf 1122437) (lf 1008918478797406284) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 15101206689) (lf 1474699)) (node (node (lf 7600842271574581133446) (lf 136354475212896) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 13624713411) (lf 1117024664621465828) (lf 918833290231250968)) (node (node (lf 5972893705) (lf 792724803009429512) (lf 5972893705) (lf 5972893705)) (lf 5302214727) (lf 16712130791) (lf 125356809093220)) (node (node (lf 1400995) (lf 999917875270238296) (lf 1400995) (lf 1400995)) (lf 8191327264458147414166) (lf 3408225) (lf 128654941454442))) (node (node (node (lf 79790579942186610048679940) (lf 1117010367412633686) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 1876069) (lf 15436144742)) (node (node (lf 1543675923) (lf 9150566961834990714964) (lf 1543675923) (lf 1543675923)) (lf 117111747289221) (lf 130857655943338) (lf 136349643374616)) (node (node (lf 1269787) (lf 7969876220142187741192) (lf 1269787) (lf 1269787)) (lf 1712209) (lf 2040049) (lf 954862088324022312)) (node (node (lf 15369314437) (lf 972886382975057990) (lf 15369314437) (lf 15369314437)) (lf 123709622509781) (lf 3375473) (lf 14362706006))) (node (node (node (lf 1663115) (lf 1080992565509881962) (lf 1663115) (lf 1663115)) (lf 3691307031) (lf 131407277777063) (lf 1117012563684425818)) (node (node (lf 86321931657349) (lf 9150639020528540401750) (lf 86321931657349) (lf 86321931657349)) (lf 58829979623499) (lf 1080995317913796782) (lf 9150620972045170425880)) (node (node (lf 86322065875085) (lf 8191102043237306908684) (lf 86322065875085) (lf 86322065875085)) (lf 6107619411) (lf 3277079) (lf 131952670539816)) (node (node (lf 127005875314855) (lf 8191327255104513048646) (lf 127005875314855) (lf 127005875314855)) (lf 1558297154224209946) (lf 3359103) (lf 1026940573351444570)))) (node (node (node (node (lf 1204363) (lf 13691682892) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 1008928926440472734) (lf 131951865454704)) (node (node (lf 1302673) (lf 136353669906516) (lf 1302673) (lf 1302673)) (lf 12550750362) (lf 66528037642341) (lf 102266125352984)) (node (node (lf 118209782161559) (lf 7231799291609604079624) (lf 118209782161559) (lf 118209782161559)) (lf 1495239061920104460) (lf 974931) (lf 116560313417812)) (node (node (lf 88521357631641) (lf 107763951992900) (lf 88521357631641) (lf 88521357631641)) (lf 117112082825364) (lf 3391829) (lf 8634112146776456478760))) (node (node (node (lf 13221601413) (lf 963886880570130516) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 7181475939) (lf 136351522578552)) (node (node (lf 5435957257) (lf 128658296356966) (lf 5435957257) (lf 5435957257)) (lf 14161600707) (lf 1117024664621465768) (lf 1116991673835913240)) (node (node (lf 119307817394327) (lf 8191102041038283653128) (lf 119307817394327) (lf 119307817394327)) (lf 7449731143) (lf 16577781943) (lf 15033663584)) (node (node (lf 15235113123) (lf 891809494383247398) (lf 15235113123) (lf 15235113123)) (lf 9076798001593970114710) (lf 3391845) (lf 12215222326))) (node (node (node (lf 92919001391241) (lf 1053962171652587610) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 195720049893444) (lf 16644104312)) (node (node (lf 14161191059) (lf 9150621005030519259220) (lf 14161191059) (lf 14161191059)) (lf 1026932878448541828) (lf 7584211047) (lf 8634031073187070640152)) (node (node (lf 120407194837147) (lf 7674755336560062316552) (lf 120407194837147) (lf 120407194837147)) (lf 132505178595533) (lf 3187075) (lf 1080962877890625576)) (node (node (lf 15369412741) (lf 1044953872617767000) (lf 15369412741) (lf 15369412741)) (lf 123709622493337) (lf 3482023) (lf 15704883306))) (node (node (node (lf 112709673787525) (lf 117659958689846) (lf 112709673787525) (lf 112709673787525)) (lf 104465886920854) (lf 127008828350631) (lf 1053967666459263076)) (node (node (lf 117108257235077) (lf 9150593986731289870426) (lf 117108257235077) (lf 117108257235077)) (lf 129206509478091) (lf 1076488969238724782) (lf 1026913084487008296)) (node (node (lf 87971467575436) (lf 720658413683654676) (lf 87971467575436) (lf 87971467575436)) (lf 14295916691) (lf 3227943) (lf 8265096200508301541416)) (node (node (lf 8486285992611741450374) (lf 8781650092559614853200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122060489244874) (lf 3473791) (lf 1117015864433901664)))) (node (node (node (node (lf 1597587) (lf 15033860192) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 193520556818520) (lf 963862688562855976)) (node (node (lf 1433739) (lf 128657222615126) (lf 1433739) (lf 1433739)) (lf 105015844192414) (lf 132506789404901) (lf 981879286968041496)) (node (node (lf 6715326495144419672198) (lf 8559964864919107715080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 114912724033677) (lf 1859795) (lf 126455918067814)) (node (node (lf 123705863938193) (lf 130853696176238) (lf 123705863938193) (lf 123705863938193)) (lf 48934106488855) (lf 3490135) (lf 9150666016837537234984))) (node (node (node (lf 73735) (lf 1035944474608189524) (lf 73735) (lf 73735)) (lf 11879702695) (lf 15369789635) (lf 131953878720624)) (node (node (lf 14026940557) (lf 136355146301546) (lf 14026940557) (lf 14026940557)) (lf 8338874188302428700867) (lf 1630363545429098538) (lf 116558433779736)) (node (node (lf 119307280490633) (lf 8191120055436793167880) (lf 119307280490633) (lf 119307280490633)) (lf 16040730831) (lf 1693419988264484952) (lf 1117009266290393172)) (node (node (lf 12148121763) (lf 8191327237512327004198) (lf 12148121763) (lf 12148121763)) (lf 48934106603545) (lf 3408231) (lf 116560716202068))) (node (node (node (lf 756688309476966532) (lf 1053965470187470944) (lf 756688309476966532) (lf 756688309476966532)) (lf 132503030800529) (lf 127558718603460) (lf 1080976070084001868)) (node (node (lf 945840594210685075) (lf 8855419057754612645974) (lf 945840594210685075) (lf 945840594210685075)) (lf 12027736546106338197510) (lf 132507192090855) (lf 8486466127796380549144)) (node (node (lf 120409073901723) (lf 8781623031379431981064) (lf 120409073901723) (lf 120409073901723)) (lf 1080987069898670284) (lf 3178761) (lf 112161460944936)) (node (node (lf 1026919682362589316) (lf 999917877283504216) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 9150593986187843240088) (lf 3408249) (lf 963886880033259604))) (node (node (node (lf 95118293049477) (lf 1117021362931564650) (lf 95118293049477) (lf 95118293049477)) (lf 1107989974220062870) (lf 9076870068535266394278) (lf 1080992562758418538)) (node (node (lf 117110136283269) (lf 8855473108646722584676) (lf 117110136283269) (lf 117110136283269)) (lf 129207314800843) (lf 202317723713616) (lf 100067102130230)) (node (node (lf 6375596059) (lf 96767761891350) (lf 6375596059) (lf 6375596059)) (lf 14698569923) (lf 3195205) (lf 8043744278822639026216)) (node (lf 7046766631) (lf 999919527894007962) (lf 918817896196046872) (lf 1117024660526923888))))))
set_option maxRecDepth 524288 in
private def p18739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb762d985c485a70b4c00782dc95d7156c2804ae9817e022a573c037063a2b9615782d495c70dcc1ca4ae18b2e16dc2288519070d2b7e1b9839694eb021453a4add810a05740bc4adb822e2b6629c83b695af14e413d4ad58b8e130a569c51f08be00f415882d495a30dc41ca4acf85fa0ff2566c539022e09ea565c21d052d2b2626a84c0958f10f42654ac585fa0fda561c15d07f1295652a85a49583091c1504abf888210fc0114abd878e0e1c1608a7586520d3c211425586e60fda0cfc25514e906660cf8199015d2aee10e84cc957308741484ab7835e089a18bc351062d160e21b84c287e30db41f84575801607622b2c3070aea0c2a214c0c90851157e2b28582807f0b7c2af803e821b01041d082f30b0e043255ac44309952ace0c580d902c52ac622184f2955f148451a8023087e0782205c37908160fda03ac0b500520c5403a4aad82c6059c06e83f6950b112c5424aab84820992554c2b9056e1482553ca2705a90cee19d82e8954b0dc41c94aa3830e0a82550c34905d1255e121850904c9142e2858956953f002402e4a9d887a117a53bc04914ed10a621481a4945f06545174a9b89ea13cc54cc44309a12a5e27080ae952b00bc02e4a93944e0b62548c34b150d09ce1398520945f093c5174a8f8886120a546c33d082d2a2e15682d49513008416b4a87849e13d2534c0e90376008a511c4d1087a112c0f04a1b85520b7a50cc19101a6047a2f8c24f054117ae00e826b03c1172e05c805c8adb0ab416c417d805e172a027c04f0ada05f22f1c24f0545175e06483608b9b00bc02d45b9824214e413c41e783ce024653482de8087010c048457b805a016a001c04500050cc607a8a1885e70cc450d407380c601ca0a8c0c71445014e031857a807f00fc029404f807e013a028c03f00a101d6031807480cb01940a842df808a0b7a033c06705e50b8e02282e285c3011417041e9808607a20f2c04303c9079e02181e6821b0104086410b8082042a178c06705e116ce2f185b88b6316cc2d845a98b6616a22cec5b30b3916462d985908b8f175c2e345bb8bae16ea2e0c5f10b8116ae2d585cc8aff17ac2bf417d81a201040be4a13809a284a181c06f06050236034808c811701a404541f5809607d2182c06f06090c26037830883f3012c0fc41f7809607da116c06d045908960368224844f01b4113422980da08a2507c06d141d08ae036822a85d30134174411f8092047a091c049024502260348088810f01a4043412180920482502c06b14090596035816482c701ac0b142eb809a0baa173c04d05cd28ce15a8a329403012c5004a6f830a01240988a6e950b11240114a83833a1552540c43d09a129fe20a841714fb0de41fe4a7b880e1fa253cc01f05b50176023805c943b00bc50e4a77830a02ba461c1ad03b9172e060805a8ae70e84461455f8b02157a0b4c06b0b9605a22abc5730b0502462ab8090860f01bc1834a7584ba02ba185c06f0615162e04d82668af7009403a45578aae079a2b3c57b0b1501ce01f80b300e601442b1c5630acd29ce1b7840307d9299e0258a668ab301a405e82330ab1016604b80a300b115762ae859c94cf08fc53345ed8be6168e2f685a28bc3178c2f0459f8b3e16cc2fc45978bda165a538c1ef04f117be0c8827c8bd314ac203854a8bb702ec2f445798be217bc52c4577805a017a2b1c5db0ac515d615783288acb17ac2b24569940e16d22acc035010d155e2b48576800715d42bc85570ab2157c2c4800300a516162ed858494d315e42d5858894370aac1d082e28b970074116456f805a172a2b5c02f1435016601680588213042404845698bb615a2084c56b0ade0422001c00305bd17a6034817114d105f60be810880b7011c02d45738bd615ca2c0c5e90b01059e035816694df034c08f456d8ada17a42af4a3180de28c2536c5590af129ae125827c8b8717cc0f1c5ed0b85076e0ed800d03c529a6019808694cf06b40fa405f808e017a532c04b049606b40fb45d58bee13f42adc55b0ba928262918549141214fa531c00f00420762530c03114290a7e0358168853b0a7c054829c94bf06d4290455d8aba179a52ec11704f9296e03d832894b3148c2a54a57946a008a52ac5990711294e01a81dc94a30dc41e88a4a949f14b42a54a4d81e209aa525c0fd072929261b883d3148f03cc1ca45a181f209aa2ccc5e30b3116562ca85f10b4129162d085f10bb9290e06382609483007400f844c86cf17bc2f885ce86bf0d7c04d8366947f002c00f82d4947b0a4c14b806d035e091c1134a3b80de0d0415a830a947315442a984b88b97011c060813b00b5161e2c3856f8b9615ba51bc0a1014e008a51ac1b10a4128ce026834105cd28c61a1830a945f0d2c0574a2d81ae0e0a515c51b0a3e0ec2514c52f0a89289e15882b30a4110862028420944b034c08041a9812a028c0d241a38352025c0d14a2384ce288605481a4943f14bc2904a1d808e030c105805c9437011c107805c943303940df8022876b090c27a43af876a14741d74a178676104e02682ad05d1104620980ab0821285602380c500b9284e19d82e69423075c0e18022941f06cc1124a0d8bbe16de2f685b6941714740c5818d04f528262ee8a078be217ba502c0dd02c9280e1ba8377004528060d9824503f127fe201836f07d5) (ReplayFast.packedGroup 6 0x13545914bb3878222225d8c5a915330db454c4a4586da2a641e38a4516812ebe0118bad86fa14825d5c3b7075a044c1f24ba386da2e8c1f84ba990ae217c438836d078e2a645d1c595070d2e7e2028a5891cb10244724b9981a609f23a9c7530516218a4ffca691052148c29f8a090bbe13642d1884b13fe21525cbc37d02362b6256ec50d06512b5614587528acb0d642b245a7886e2b542d3474b80de0be4389808515ba2e640ad874b00de2e7a3a5c06f05f20bd40428add1732056c3a58b96973f06bc5d18039007a2c1c217803e973305e41fc8381035e00e45d147558eaa21c25cbc1af045a2e8c04c803d06ca00fa56ec08505f201bc10a815d04322b7458f817707f2035c098851d0526061c5cf803900451d2e17a82f900de1d2c5cc808502f205dc1fc80d70aa62ea40068b9701de08b405481a68e9701bc17c82f51732056c0d78ba3038e153c3a5828b10292e66042821502ba086456e8b1f02ee0fe406b81310a3a2e641498b13030e2e7e0258b9e898b10e426c84c4975306bc5d14ba78b3a179c5a04b87970e22f25d2c2e7090d2e8e11680a500452e8626a8a08973f09f41514b9d898213544324b9b8b8e17dc2a44b99812a01f40118b9786ba00f41944b95878e22fa5c9c5df0a7d2e4601e82d887770eec40d4b8f81aa04125c6c3c70776228a5c5c3bb0d812e2613b853a8d531adc14286a896471364435484f849213ca31ac3c70776213a314c635050a18a23aac28b0ea929a61e38828941f200414288288667060c0d240678666019a2f5c1cb14d115ee06985ea88d714a4235441387a6104a086c1810219109e062857a84d31354134406582fe0192179c48d164506260c48426808b01141794073804a01ca1f9c18f07e504c60c281308b97122c5814429831210a2015c02b0b9509161228a0e800311a40004b7982ba0fea533c15d052d17660ae8b788b2316442ec491b803a002c0ef40038406299a000c001000507a61a58195082906ae0d581e8921f00e408246ab851a1aaa096c2c31639049e096891b024e243a05ec0bd046609925c3c4d709aa22da5c2c537087611f2249c493092212743b544938ee2124c45d40c38186099a5c1c297045e28f25c0c28d0d592dfe45a849d0ed12df6161875e96f7122c24b88ba964322d459088b096f30dcc1fc4af7831e2bda5bbc521144e2dd6223802296e70ab450942a5852e0a921f9c34307e610525b8c44905f6132a277c1ad03f113b627680ad09dd2dbe01b808691a70efc1e183c511a52db61b68386949f117c28f83968b5b01340258535090515fe21d845e88d7135c2354561809a012428f851b076d157626b8b24890b157429f44138a72104a240c51f0a360eca0d4c4850a361202028c5230a8d00fe0428328800b06a41dc8b6b0c72192c20f85ad140e293a000c005000200fa013c02700a20b142bf8560835306a4025804916da26344df826f16d618e2323c36b070d06a65b7804d0092011c5b6814b02920ebc32381a901e619125b7cb6f0a622dca323c64b0776191a5b7c5fd16e62dc45b74977814e028c0268049082e25dc20a4b738bfa191c1e1864a96e30134024837107652dbe32283c90c952ac62418ab109092db605380a3009a012420b84150a6225de1bc83b2922704ac489412d825a04a44bb4b05960a16b25b5c04b009214cc13e4b69809a012c0f2c43b0905000e00181e496cf28dc17445ab8136026427b458f863a1376157830280cf019c26e85ab0b1d01961f4806496cb0dec5b1c2bd0a4104c6098812083d308e40f44b6182ee05ec06a829e96bf171c2d34b5d8a4a14fa5adc37116b314e42904b5786ea0b5a5aac43708a12c4e0c38b1284d3101413485190a2e12f42e1854684d310141348a9896a70bf41934ae588be00f45724b51887a085c2664b4f8a720eb25a6c2f706492bb626a843715da12f254cc40507d529e604282348cfb002c53c45d380de01b454c45b38b66174a311c67d0926188a5a5c06f00da146c268496f80de01ac1fd46658812101c332496792ce09bc4b74b49940e15225a3c59d070d2d1616b83969687134c2a44b418a4614fa59fc3cf15a12cf6037806906b20c9259dc43708a52ce61e48b3786da0e2259ac06f00d60dcc1fe4b3386ca0c92598c40507d9158e037806b14f9014e01280510ac6014a597c06900d606740bb4b2d80d201ac0bb4a6f80d201ac3058b2d14de05da596c60b165701a40358178836709140d981f6965308fc0d6820303ed2c9e01b808a8827045c1b8839307620ecc1a38412934714840db82969343168c2d7841e884f109c20b441d934210744d14b258a5215224ddc01f161e280c080494b929607f44dd4b23892e22e2590c491091a22ca2bcc5790bb92c7e1bc8ac294970f3c1b88a4a963b10dc22a4b1b807a2a4a58ccb13015e01ac14b4b178b32171258ac03902052c4e0368247015d2c4601e8022961f1114586c5370a412c2e03e8234961302b404d81f7001a0172577c18b01b2048a1a0c34115dd09a62d485f90b4e171c26a84bd0a2a151a131c2690132098a583c08502f52c165038546960710d42294afb86d62bea580c3bb15ff101c2f48afd883e16c42fc4afb877617a41c485990be92be624d853e95ef03540b14af589aa1522579c24705452bc61b9839295df0ad41744aed88a2)) (q (ReplayFast.packedGroup 6 0x2f4a1c3c387033e0bb43d587b3101e1eb2081c083020629e21c3c19f05da0e1c2d2885b10c62a6420285a30b5e29a420f45a5833e0bb40418103010a29e412d85a70b4a2b522d3c28b0ea10e1e51d82ed060e0c240568339068a0aec4028867106a216c431836d0b4e0e1c10983b9102618d2402c81f078e214c21b880f105a0b0c40284890936144c12d875090a7214c407ca99080a16a42fc8a58870f0b0c1c3859b901e166a51ac5310a41160e1098582871b0e342de49ff83c610e20cfc19f0e26246e0ae8a3c91b714dc13e489f80f605dc5f0817890e714e408b83b090d3097c12b80ae90cb045c0f7853904f9023601a808c90bb0aec5b14851893e06a42898b85000520f6010800f10791e8614287a0887310e426c84bc907b0af4157845f0956076240ec0350111204e5a7831b10230a8c148480f858616ec58e480588a228345a0438d8b3a0e323accad9169e045c1f244a389462eda3abc3bd113d1c761618646833f067c38e87128e9f1364592471d82ba0fe414b8381057608641828553013602ac51b807f02f205dc07781a6833f040c533808382060c6c38b810301060a5a0b4c75905022022041c74f02d2154c081819f0a9e020c51d82ed029e059400f830b015a0d141518b970e421c7419482c1103a207c31a8ba28e3b154c17685590a26122424f89ff0e391d3e08182908e97059414b41698aa605a2304c29b052105a60b4810306370a440c6829682d3040c14b854f0206020c51d816902ca007c1858291015a0a8c5cb871705da007c1858357068a1c74390801d0636144c48d8489094a27fa1fac297052206340b240838aa6020a18dc25b03bd067e18d85110469020e38b806f02060be417a82970e42057c0b083f50a9e18240cf874b010608d418d8291049e144c51a871d09121c941e38b411412177426c8a070e3e17a429a87188107067c011808304691d2e0cf8b0b015d1ad615d80dd146e0c2a319c52f090d17b60378a0307260e5415780eb0045172624b88268b8f0c2c19c8328898702ac15143eb880e236a0b4c00b001e0594055830a82071d2c389808507d605a426185c7053e05e40bb8b15033a040c1768bbc8b8f007400f822d015a0c2a261c0a901562f421f8c18d0541040e10982ed0986204c4078633010a0bb42e481030b5202a405683f116c20c2c0a7819d003e2c540bc44c38986159629e855489872f5c51d821305da130c5ef85ed10de21a440844c397ae28ec10982ed104a130c2e485a90b8e2a64408416987d605a440644c585161d3a0b4c74b0e260fac042855302d2084c17684c5103a16943ab885d17aa12ac56a44c58aa605a410982ed0aca1d5c35a8bd50a9e127c43184c510d91d5e2c185c91762204235ac54f10cd15962a7885a82d30214176854f14ea21c42b286b5015a02ac0b445c5803a0a7a1f5c7130e960faa27fc01517b913061bd802287d7086410a821305da0fac56e84c1104a17143ab884309fe21123abc2ed020618ce56488268bdb21cc5e088628b8b216c42c84ff959213542918b9a89832b745e28a3b05da21bc2a88bbd0bda13fc0818b23098113fe2a88add010a0bb43198859157a2b2426a803f03c60d3c2e884fe87d7085410982ed07d620942e287570986078c08185d1107a210c422849715d9130e261843717391d5e429885b10b2125c5648aed0b82173a2e2cbc514760bb42a88bbd0b8e040c261843710ba2f0c432410386da021403782ed0b8a17242cc85a907e2053c0bc80e107160b0401f83390616005400f800f0205171e429885910a2135456485c703c617dc2e88549100a2bb4244848b093221545f2875695db135457684fb05820d3c01f45498a5a152235ac6b502ed2be64228803850a200a359c2851009040e0bc8177020603242f0c197015d0fae10a8a3b04260bb42a78ba917c60fac41e8839108a10dc26185c70bee2e7c2a9883a87d7154c2a7808505da17841b685a70b4a217421b84c30b8a17242cc85a907e20fac0a7840902f205dc149884901c2061c1c4828d05460ee45e786b28b4f219c2d388628bc3153c176885310b6214421b83c70a46130c2e285e115f22d04142875109121234402885517cb07bc0d44be3868a0c2c1578507007d2ea642b8ba910812f860cd810297bf29d443785ec95bb02142a98add05922af45eec0a706152b76042803f15ba0ce422f82bd061529d642b8a7510812af603782c905a20c2c011809b015605640bc817701c6069a2f3c5df0bce165c2d88abc97b703240bb45a586da2a642d285a30b3216bc55e4ba985da153c2a98a748d6b067414686b494eb21c442f8ba9078e2a6416085a30b5e29d25ecc59d0b792f5e1a2824917a12f560d7822d015a0c2c15e82af08bd2f4e29b827897a308b4010830a977b20e45de8840979f045c1d74bcd8a3e146c1d64bcb831603640b24bc981920d92403c285100d2f1e24b84fc978b0d142794a5595320db41e38a54978709a44294bc184d2216a2d3c5a715312c5e58b838890df128421d8bb68aff12842bf486990d209a440e486990b2131443545ed90be21bc420885710d2101454c85ed177f14a426b8546977b210c134883a898b2a645af84c49777032c1334bb9853609ea5dbc52f08f91d5e3ab82690ea12ed626a84d91171231e2028407118d2e2e1e48b8a9647) (ReplayFast.packedGroup 6 0x1fd62078af28207001407e83c902061fd227fc1bb0396008a081c91b020613fa442ca3d02d609aa3fac3c90fe72934146869a8fe30a8c127824b03510f261e480050f651fa629c8a5c879300141e488ae825b0b0c1c6812c87db2bec45143c98fd2001452686a70792246c3fa840507d91fae1bd8b0e8fd300143f347d98a7e177c2db8b3a8fab0b0c44247d39692173a002c0050fa50f461e885448fa3007456e469f840e16a61ee8544810302040bd45a386e61fda2b4cafd0a9513f62b48b3a86d30f542a24005800a1f541b4854f0fb10da63d285a91236293452887d1080a1f341b486a307920fb620f85af0b2e168c59c8b3101c2053c5a743698b52294448d8a4d0fa210143e6853109aa2f541b4885f09f90da629883b906d2053c4d083ec86d32d3c14b880f01c2084c1b48b17097d16a651e814f12361a7c52687d10b521ea23e7c5b716391a7e51e814f0a9e246c445869f0fd61fcc3528a730786268234fc69f0f9e16a653985a90bf217a234fc88b0d3e1fa43f883c30a561354582841e91bf101420388de9157135425f488b880a29ea43ac0f310ab0f641ca46db880a101c36d4811973612fe21b84be901f268c12347f782ba2b0c1fe8871176116ce2d985008f971b1c14487688d6b0b0c5b68bd908ad1ac61d883b3068e1052300c45f007a07622d6c88907861afa2ccc89b077e1b122cac09b082d001648d80048ac302ac1b04541851a1a92254c59d0a81087e1bd8520800b12a4002821f0f4a15543fb864b0ac212ac1458766895312a4002821f0f4a15545cf87e70b2a12ac14587608b2b15841468a4d0c0112a600287a5095213fa2b0ca3d02b2075c55b8aed08be0b2450844a98fb6040e202836d078e040c2cc8540893f0bb41608320843f1f4c5cf87cd09521224002821f0fe22e5424f85df168222fa10fc0050f4a13fc2548005043d127e2d18854843f1f2c202848905de087c52286b1093e22ea254cb9f0f9a00143d28a3d029e12a45ca88a706da16542a0cbe1071112a625480050f4a13fe455828d149a1b0a254cb9f000a1e9451e8159029e2adc2028b310b5217e415e8ad30952221c4418285178621d2254c40505de13fc21d84a915ca2e3420883db13e113fe40788ba895310ec29a85ad0a4209a61bd8a10843f09a440788c0800b1e9400281d7043e150413584590386117451e816f0a421ad4193421f8fa600145cf84a1043e222c2028893110223a4448421f800a12842548a3d029e1f4459885a90bf21f5c3a788830b5217e4177874f04d222e2002c005177a153c59984ff05921e9410f8291052e06340ac8810800b1f2c3e98b9f0fa200142b048119422004c5b588108ac3224c17782690a9e2252002cb9f0f4a28f43e881d702b22adc5268405000a2bb450885610fae0f745c58411080a0c341778ae513e115861bd856090232adc0118b63014a20422b0c5310ac214825f0c0e104d52f7e2038bbe97bb0d4444a44ff977a13fc576845e95e70a5c57982929083061c4204bd789ae13f211ec23d05212f562e78a070a992f4e1a1830497a30de44714abd835e2af242ac85516610fb61b683ec979f05d40bc80bb01152f16006802105a916562ca8b30978710ec5864b3186da2cc25e0c891092a1d82576c441087e2bb25dbcbb70d9d1d26142828b0e912ef6007808105a2171a5dbc3c9115d15860ac815502ba01ac220843f146e15845764a69903e29a440c4bb3970220a22bcc57916812ec61a18416966701a4037809301422cca5d4cba9171a2ecc44b48d397522e3458586d911a6232a5d4c88d175222ba5b1cb6315d92ea61de889a956f01ac00c824689ff025405384ff06ca0c8210fcab7014a087c5764b9f81fa1e925cec82910130f0440d46b78d6e0a0c4044839872620e41cb40fd81fa09aa423c407080a211a5c8c0a30ac310542b04b89971214825b1c0a5044d2d3e5648293030e05d25a3c827093a1d32577caef02852cb620284d905de27ca14ac06b00da0a52585c3cd07821b0257cc093013a069c5964aed80462b760ac824695ab1b141e2889a828b066c0bd80b902892b260ba81790176069a2e3c5c7064d2af611e8226953311042904a7585de09a24ffc4a10a8923a617786b08b23164427d48e3890611fc1a482e687e70d0c1f9841510e30654149484587b22112433c4a71451217e244854490af12b42a24855829e28f2429c54308bd2146244845e908b03cc1cc43eb880a0faa420c05d029520e607983e2905b14dc22385209027102420288e8848f0a5c1498247044d201614288008ea703cc52747518812238a2fac43b093e117a2e1c5350a4113161a28512820717d452c40838106040c420443989b210e42e18b248207153c081419f8a661482081c553010620ec0cf8839080a211417686b1107e1d443d380830206096c2624751833e020c18482bb161e2be2358c4390b860af231acb470b79151e1b588e08107153c2a9819f01060bb442b8871101e217a041c54f0aa6020a1c3c28d0d610c1e1578b908107067c1c38083147620f4185834506120d5c42882ed0f561eb454c8405101e16a443685f9057b1364294854681070e1c0cf8a3b05da020c183830906720d1415e885115ca122425588290ea60f1c5228b4110aa27fc2ef40838106067c0e08adc8b4f0b0c57045a583de))) (q (q (ReplayFast.packedGroup 6 0x22c574883c955f1ebc5e78b2b155e04440a9827d04f607b41504bbd822a0a8223cc4790a41005609f8210800f001c00a82d4976f10f45728ada951712ac21d81ef1756073c54547ed87ca0f6c3f287ed176306541504bad9546050a5d5c53709052e6e2c8817702aa02bc58ac05701992c1658a8b9a94e72cac0798af891ef280c5828022918f028c20b440f8a36103a2f0c51106490a7e0c1829e8baf17842eb8a729027204c46388f6860b0c140114b9f8046056414942bf86f60afa5cec11301bd087e29c821e8db30a2436c4b9b8fb60a341458aff149a1a2a5bbc2bd11752dd60d687e896c72b6c5b48b63035e2dd2537c5351759233e035806d052d17162e28224907b16ac28944c580de2dda185c51f0a3611043ac83b714de233a184c83d06120c2c1ab84c4972b29f454683fa972310fc164845e971b14745e846a582b61a925acc37916b1143e21e850f0a122b945634561812e15820c5c18b02412e2e0aa8172915b2f041e388ad092a1d9a1f6c8af07da225a08fc18b01b2047a5c4c18d053d15d600e857496ef0abc0114b75815a08925b4c43d099a13442708b63907a0c0a5b0c2bb06052d7e13e8279169f06440904071887a01c2134cb59123609a25a4c51f07f90db604b836c9673045c3f48ad71663092c0fb4b1f97620ff258cc24f09ed0d1e1a382e8962f0ee41d78ba8919f146c28f8bab119d2b6e21e8adb158d16e62dc8276962b074c57f497792ee008a467ca371722008a2a3c33b1542144a182c38102b60c145e983fc860b0fdc1fc830502b628da1adc35b0a8e233a585c1f704f92c1647480eb02b2037c0ba8137169d0e961d2852095ff1e9c41440678976019a4d0c3db07ca044c07189a101bd2b565858ad495fb09f406d852095e7246c0114aed8132025c1504add942203a41354adb89a206bc55bc4d109c6089253dc0e900451ebe02580a50f5d01c603884cc867b0cf41b04a7389ee144a52ec24d03ed296652c86bf079a223252cc3cb078e1b12529c41107fa055c528c41706960cf428948e182da05bc0a648c7880e238236ec8c70db929165db8896943f008c057819702a605d24d1c4111296105a4d0c16d01b2050a4a5c157032e05d2497c15301c6065c0b9491b8a722eb21ddc3bb103123a6501802301d60e52466c17b02f2065c14f4873822e21cc1d7837b05d1232607180228ffb021419247f3851a0a1435c47ed822e09da3f2c3e515b60f6a371c6e508121b8236ec8c90812233236dc6db0dc6102436e45ad971616b23efc847103d1ec60ab83fc8f53252c10081ff125d182629982788bdf035c29045e1813602ac0d34591833617822c7c179162a04f60bb813d02f1103e13c85ef05410c5e505817682d3124c3b788b9092a2302038c5e3087a1344037834500e2117c157803d0392074c0e0831709be138c0fb854f0b1e0c0c284823502d201e401180af02b60e041fc840f145e064c5c441698f5e05a22c7c50914f10c5e21e80710382072422f803d09a20abc3d483170c1215542c7843d143d163e3d4843d09a201c422f803d0392070418b8555055e18241a2806f09ea0294054802302b60fe451a8416862f0abc1a2806f0606163c53c824304ce02540638023160e03540bb40718f521174038857f0bea1552038c43d09a20d14038850309e901c63d484d309c6090c11a807114f2074c21e84d105da1224413881f102e0d442c883168f5315440e987a910511ebe02480a3054209da3d4c1c903a61e9e145874c8e930664057807916c11a961c083f88c130d14037851d0702008c0528b6909e905a63a481688bc70874533843d043a133426883450d4a0c0c15d82af08be18242f146a5887a0874268806f099a02140ea8a7905f6090c28481c90382099c04a80c7004605640bb45e3852e0a440aa85e28c13005410e8609161e0a4414c8a871632141403c82348d472b0c5bc837f06090d9e0028553173e15041b387e50d4a0f2c3518a4d0f5d1a9600285510ff90d9e2a087a90f4e0f2c35283670f611a9652686a506cf13542918bc706ce2bd23d3c7f30f4d0efe44b86cf077e228a3e6c7cd07961a6234ec89307961b2a34dc69b077a0f2c34e469b8fbe0f1434d47578eae224a353c7e70fda0efc35346a98a7a0a3435448cb82ba0ff244fc099012e0a8a25ec437097921c62e682108faf126c24b876e8a8315043e8c553000915062a087b10f5215043e887ae8a831ea43eb8a4d0a811f5e3e887d6901f0dec5b282be8feb0a3436b47d1892e2e823d5c2c3110d1ea63ed855100090db604d841886b70db41b788ca86ab0d6c1aa80ae8b3f06bc52943ef897a2d7c1f7440d8a6a14841e4c44516e9004e587882d004500160028013103d00160028013149a0a343624387858e0e5a002c013000a0e1c43143a38b3e0e8a1c3c0fd0791040e29a8b76802723a400983cd020600141c38b9d14921ab21c3c013020600145344013802623a4202808395fa2962009c8e90206020c3d4801306e214e4407815d14920e1a009c7a90106040c3d587d102ba0de458f8293048e0ff4207840d053200340098021060a227c58c47a991d2040c3d485a387822bfa041c8e902061fd447481030b46020a3fac6b302ba1fd458f408391d2040c359800502ba2bcc43883fb010615522d1c5a30d6523a600281030f65) (ReplayFast.packedGroup 6 0xec1c9442389be2ad2207c51d04f10fb610281ad04e2092c0fa4001866e00021dac4f3151e13d21d8c3b1076a0fb43c984910f1d0fb624684970f310ed624a849b093a23fa1d8c49311810e9e0c6828f15590cee4a983e912a1063e15982d68317002c0c54163831e058a0c5c01f05ad0616017845f03bd05d6564818502e9036606c818a834f03040d3431f807209aa185c2430b160ed2184c03d03c10c1601180e504d50bfe22282e509050bd61b583bd174e0e2216acb7516710a7634d86a684a3110c23f423786020fda0a2c1450ab908a621b85bb08a5088601e84c4842b03cc52489a28417088410a8004836f08a411281b70995013e264884e804b02cc012804e830710042bc415b89a628220a9c5b7160505162f981318b6e172a08cc26b03bd044e0428326821f034c0984109804226ea020c0410211040e0178a56812b00dc01d8172800f2c140e68b050392154c003408380d201bc193401582360ecc1a383b0800f2ecc0038b05095600541668752802b020c08c8b05000e073c25581bd002a117c28f843f012a043c0118a3701c701ac037809d14fe25ba04acb050956005422f843f0a3e020c0de8095000e073c2e380690046038c0a2815301be0444089841107b60a740818807108e277a0a9c0e3160a12ac22f843f0b8e073c0a980d902da056c1ed814682b710fc28d851f0bea060c190835706761054185410f81c61a940ad80df07fa044c08782f5082d005622d8014830728ec51883b6828b038c28d851f07722ea408986b102a6037a033c11104f900560038083160a12ac00a806900de0c9404e806b00de2e5403480170b1e23340bb85110ade084453480a1013a10544ea866500ce07bc439863080cf1e843204015960a001c0e781bd0592008c07182ff160a001c0e781bd0592008c071808300ce00541ed8ba9028a044416a8149040a09f20a2c411053a1e84081c81313bd005601180e30029019e5828007039e12ac0de82c90046038c041809504560c3427c80d904160f6c5d48411030605140a48147040a05b419283571426287c11b8103049e1f7c4e189ef13fa27ec4df89f108ce0aac033420b960a001c0e784ab037a0b2401180dd01b2053c041809504560c1448d80dd053a14841288535074e082c2d589570f92201c4e384050d65082e1608a6901ba0c2418f89a10416144a184c325069e1f244018807084616bc2cb8b6d0d650c1600382c905820bb451d8a31162e1d643d9880317461aca17fc38102b60ff4573817885ab147406f425181c60364081c149028e0814105816d0205060e07184ab15ce0c240bc820b01b20522081c32502f60d5c28382510b2102560038b05095610f404a82cd08bd02565828007010612ac0de843d08be0b4456d8ae706320bdc04a811900de131449780af0b22097c58a409584ae138c2894083800e2c1425581bd000a10f422f82cd05a20b24467808305fa05745bc88cb14fa14741c083db12ed020e5d98005000e2c14255843d08be233c16681bd0106011c024804b012a18a410887e912ae0f6c563814905da191432586570c92038452a408385920b445cf802301c6056414b817902ea01ec18e8b1309c22b1a00ac37d1739001e58281c90aa62c14255800702ae073c0de8015000a04640418b350609020e58284ab000e00540de81cf02ae040c21d808281d70a342fd4083800a0464539802311d203ac1dc8bcf01b2020c20783e303062bb456b40839492020c0c4c53703de238a041c7b3100e211c04141198f5e18a2081cb050956001c00a800502061ebc0de81cf02ae29cc01188e901d60ee408c8a490f661eb444587ec82af10fc165845e8233175c12f818282072c142558007081e03cc5278007160a103c524853b0c52073c0de845b178100565828007039e12ac0de843d08be0b2c00a83730206055c56d87af0bda131417f8b5907221a940ad84170232037a0abc373166a232c2ec88f716b60bfc4634103800e2c1400a8b35095610f422f82cb039e06f4314840f11d223dc01180f314922b6c352815b05fe062420b8173012e022a00ac4ab087a117c16581cf037a2d8c5b4806d11ee011c02580a7042213742848ac6800f2c142558ad3002a17d421d8a8b039e2b942a982d5055a006c0038a3f02060fb41fe83f702ae294c20b820309ca06a21f6c3ed08220f6c53489d5100a204a1f6c40f04be095c1058203011606a4272859115de03841f640158aa60052287c2ad08bd0d863ef89d4802b0054002880a802b00545ea8b05095610f45db845f15ca001c16a8ac709a2006c27084e30a1e1aa45138bb30b220d840a5827504210fb640283ec8d5328041088361081f1aa435b436180ae022c1b08b9a802b2f5458284ab15a606f41f28015000a103c574813d00d62e2c22f851b087e2c9c3d788c9155d2e2e5ea83db05aa10fc10f8b268fdb020c3d6440f802a001458284ab04ae1fb42078b268fdb2c1412b8015000a2f542558ad305aa0ab410187ed164f20143ed401587b60f945ea8b05095610f45db845f15ca001c16a8ac709a2006c27084e30a1e005410f8a00802b1644108801500ae2c9c5c580ae97ab073c58245d795d205ec2eb809903052bbe5778172881f117c101840e97a7080c13b4bd18a3609ea0c1c08b179e05ec0c181a6978329cc501852095d3)) (q (ReplayFast.packedGroup 6 0xfd20b2c0d502c9022605d80330111187e1c0837f142108ae3b5848b0ed108960108225045609245b8461d803a002c0ee405f805e017a30cc37106ea062230bc1151771138e2718a968c2b0b0c228461395ae074408d802285cb1114172847c8c2300e401781488c1f237420388f28c17237c47a45fb815207da278c04b09e115e61b885788b1b0f4c568417382b20a5c11881728b130ef438e4587832a105a2b9c21d09a115c617e84d08acf0c8419380bf817e021a2b1c51b04f10fa61f4857285e72c841798b7b1181155e27684f5068a1342285ca5f03ed13c60d683b485c7017458482e289bf0cac50d44bb8482290a23cc47508f1119e055809706c911962b8856705c1118e2c3810a882b0e8417043ff8096148451380db14060e0a1e6c20907990f9e0608a94879b11cc58482e8876b289c58843a9835a08140fb43a580f205ea1b4ca5914890d8e135833b80720402197c6af051a20d2189c3cb079a2342186c3a907490bc6178892b0252260a178c12f12250b8e00782e880a702cc02942df80760412155c8ed09361e12018c03100b90a960af829284a3137c1284295888618ca11cc41501c602ba021c2390086233c1458618847308e43138043052a126c30e81c50c5d0a56467863c84c30984078c0f116550986467860a83ff0dac1de838882ff002400c817f03bd06ae090827a82ff096c0f0404380861962071c0a101c5010e021801b002e002400c8b6702fe010c050801b091214bc173860f06d22be20bfc5510cb1010e31788cf00860714312412383de0842030c5330a89010e0308042821b027c049806900da153c032c26704690186048806b0526080430c404382460184130817f008604342a880650142027c2fd84f11666006404f81f70142024c1b181ab0cf619cc32e8351128906ae0d581ff1271098602182398392189a0d5c46508c626da0bfc043035605fa0ffc46712a906ae32c809f0126153c0e4826482ff05fc2a780430126027c13081d30c6d05fe04f809304cd0186021806109122e1409185fb0142027c279410d8c461a0a068c06900da08d2030c0d100c202d6467864080c3010c05a85fb021a01842a7817e80c3027c02185fb014213dc00c81f900c218a20bfc09f014213dc33d867909aa2532086c5fb0142027c437854f09e501862338060816b0a5403281cd0c55010e02180b50cb1034604f809d054502d62a7806f00d6043428e80b507fa034205ac10d00de147403583ff169614bc2a88b3309da02d2086c00900d6027c04e80a10aa201bc53f83fb10be2ccc0368a9b099e024c034805b027a190c30a86130c2e29d430840b5816a043432d848b0cbd0436037810d0cea19fc596866c821b122c338867714ea199a05ac67b0ce619e43348a750cb9024604f809d119e0a82032c093153d010e0218651119e18f424586590a9e18fa030c09f003207e404e806d00d60a94498404580de01b42684043813e0274036806b00ca010c29b82a4808702d40488043020e0194230833b013e0274037806d00d61224091817f00c211f428f8443076e0a9413681ef035601144ac83a10cc6187c24c8660808b01ac08684bb12c20114494410d80da01ac08689228357188433b84990cfd0186091806082ff028404f8ab08247153c32c40b580de01ac1fd80b501420274037806b14fd02d6037806b09120ff428e851f08fa154c030c0a1013e01bc0368a9a8087118419d806f00d2006c004804300c2241c48c809107ce2cd405a82d9122d02d6155832f06260b7a030c065091201842b1809181a21962030c0a1013a01bc00b806b024610641388b491755010e032806f00da01ac2448043124624f448a893f07d206aa021c06500de01a4035848905e206ac021890b12120fa448640438912019419d809d00de01ac048892712b20cd40bf87f108c2028404f806f00c21224136853704e206a41da893503fe08e402180b50a16250a048c48900ca06ac19d80a1013e027400b809105de0b8c091853704e206a45d583b50886153c34042e385c606ae04e87f10142027c037806b0a6e09c40d48bab076a147c1ff854f0cdd024619d82ab065e019423082df05560cbc230809d002e01ac24482e3024602440d542e385560cbc230809d00d60e6c171858914da1fc40d5c26d04e206ac49083e9126d0bc6230833b00de01ac488891d12320fa419a82ab061a0b7e178858d0b0a0b7a186c06f123201a4483801b00120c3418982d7122d019632c80650aad0346050809d0aa21052022c0d10089155e050809f00de01b400c84890a9e2a6c0d481f504062502032c52f013e024c034800900da0064538854f04ce08d40ee4045808a155c032410d81a2043449f433b8cb201ac492806d127601bc4a880a1013e02742a8854f153629fc1fd8955099e0cec25d866a8c532554232893282c7007c1bf83fd02c60fda181c43d003e087455d8a81052e0d140b083028bf701b40378a808baf09ac01c85d68bdb121c51984ca8b0328342e5457d8b0215f212bc25703da08421f7c2ef07dd13f627e8af48bb3110c26645d7843a088c0ee45b384f209f40c88afd16b604822d7c3fd15ee0fda2c7cae11725162e0068a888af30b341c9456f8b66115a288c2fd16f102de05b899a89930dc4255c539022e0eca1d1c52b0746152a24ecb3f079e) (q (ReplayFast.packedGroup 6 0x2024c62d0092012c32b828d0bf9012e526860c80932dac2a786390092122432a804b0baa1522025c04d0096134c26b84d50c9e0a543294049814a028c15180490c721934140862d039a186a024c0490a9e1952024c4f9014e18e4327848b0091029e05380a5009a012c2978ab08093012c024826f1379042e21a848b08a1033e1c08223052d02ce3b888bb091e22d2047c35706ba08e203ac2cd149d018e1ea853110ad017e54c8bae8023007c00885eb04d5011e3a184090e81010602087d716fe22ca020c8c116fe12643b84029808e00bc0d6820500ba07d402f80930132026c1d48029016611dc02082ad0cf60b9a020c5370126011c0c28aa90c9100a60d6802f040a07d402e8099075214dc02f80c5012e024c50e802b008e00a423a806300ea293433a867b0a422814020836d04d619bc33b813f06460fa44c44041840a01d4020805e80eb2874102802f00ba026c0148099075211d423781ad03ea14dc04b809300be00ac02381d9030a01d4047854f09e608d410e8ac104f5023e1028afe80c700bc0d6820503ea017404c83a9005211d423783e700c501d608b867507fd018e1dc8537018a024c02386750cf614845148a0317520db42184041826609aa014c1ad005e08140fa805d01320ea429b846100be049406280b10136025c0498a1d07ce00ac023855f08da046401483b9083219fc0208063011e261c03a8964811f0cac136839f066a0b842c28593011e0ee420d841712da01d420e408f86a6265c18a896880c7024c1dc867f0a6e1184092826d0136025c4c083351356105c2a8810a8083081450e83e7133100a6102805f143a00a4020813f139d0106014820500560f9c4b582c500520aa40478205005e017404c83a9008e017c04981ad03ea157c2368537024a09b405883e700c625e44d480cf065a01040c083a1134d0b160148205005e01740628a1d139900a6102802f00ba02641d4804700be024c0d681f50abe00ac50e80c50a6e11b408c802912e20814017805d01320ea4023805f012606b40fa855f07ce287405880c504da14dc236808f02320aa401482c5024a018c4bd89ad019e0cdc020818113560e8633a867b06d90b1609f89d2823306b422e861503bd00a6017820500ba02641d4805f035a118450e83e7005600a203ac07509bd00a60178029027e2672014c119089e25a401489968553081450e83e7074225fa014c31500520aa426f857d05890e86102805f143a0fb2047c205143a0f9c047899882170ee404d8097012619d4290867b0741023e1028a1d07ce267c231802f040a017404c83a900be06b40fa808f08c204941368465073e042a232c205143a0f9c4ce8205005e017404981ad008e02641d4805f03ea157c23685370a4219d4062809b005604fc08c826b08ba12841948b610996136c3aa43ed87da04e44e24463840a28741f3897f040a28741f383ed132910661dc8205005e017404c83a908da06b40fa8537018a026c04b809307ce017c0238133022e046433a852109420e8620c8a0308622ea2085c46502150cd60c083a108c60cd2340c06b141619d40b243e9939e27244ea89d113a6264418783e88cff120433d439794060e5a33dc21f15e519e629b827a8cef01bc15d86488ceb14841c0c38106fe008a0c2c02f03be10ec0c242bb85762c3a339c3bd078e1e022e7c1870349157e29b81ad170a11f40ef84450c91119619b846480b304cc069805902410f3606b890e871f0e3c51642e38ae60d1455d41a1978e18dc2e740cd80ae0684066421b8896086c2664209843a08d2059c209079a11cc01082e3013207da03ac55f00e9000605980008ce311242258414868f0d1c51541f580ba02640fa426f84de262a337c52104d6035c1da461584d614841c78a928787032c1b2439b87362b5445783c30d9d0e36161838d0c2919b656a88a28cd70c945b783208a9714a4202854a8cd30d44280458d86e216341e984c9082a0ab41c94105803e003c08246678d5620521a3c347090119960dc81c700450b7e51f82de8cc714e45358ad68b9317244144637940e2c92188c8fb057a23f2029c9f113ea25cc4ad831100a5105607380f700450cd619a841482c70be40b145358a3e18da172c53505c9167e118859e89930f4c26442ff8a6a0bfa027c345009d02260b88088893b0dc424e410980360422321c53916c9040e02381028c6f0dfc5c6457b801615ea075c0eb0c6d0efe32183be8cc3226420388a48cbf28cc5b983248cbb00e452b45c5851e025c04c8b890b8a03541d241e78476079a32dc51d04f9194621a848d077a19422c7c2c3078e163a328c6510c8d19661eb8a468ca32f6422841f983f22804148464b8c96240c26c89048c97135426b890088d314d41d941e7866e11a40f34649860a03d4135464585fa16bc1c08101007600cc5a9424989a2132c12484f489f71f4c27d46438c860f141e588888c871afc1de86c08b3316b42cc888c8c8315d4487450b82ba091a125c27b04fa092c28541f9849607e21bcc379158918fe13580f5118518f6219851516861332319ca8509a118c63ea88948c5f17542a6462b85120a0435c462995520b9a313c00d003a0402310c6210ed1189607d80e90791188e01d8a928c432df43b04037806e2a4a260c039006a05e21fac0d709810c0e10e83030bc6) (ReplayFast.packedGroup 6 0xb4416a81bd0a8e13e20cac43f068d017e0f481270a7214f40038043091206c416482d107fe06f43f4802303da2b341be85470fca06541ae834306962c6421e805e8687010c244851304be107412d83430cd5151e1a08a170a8e097c12d866a87ff049c16a41b1822e14e409381e90a7a010c244845f153a147c21f81b10fd209ec0f682030a8e1f940ca835d0a260d2c58c435d86ba0d5c05741b183d2122422f81b11672049e0f48043091214dc2fa843b007a16342ca81e90bea049c01e804309122b4c51f8012824f163429e81e90bea00f421d8537000e010c24482cd05920f6c5d488e303e200a426f841117860ffc2cf81a3024e26ba055c09b015606922cfc1e90bea00f416480430a6e122421d858d11c607c4011853d059a0f6c01485ef09be0ffc0a4458d83d217d421d8537008612242c6459582ae238c0f884748b1b2f0c48d84f10a2209f22b4ca411235101e20385688abf0e0456282fd093711e433541e9893607a42af457b800a112426d449b83d2126c27f8820891b1b9c1e386d283d307a4246857b051a1b222bdc49b03d2123441184ff838a139e526870289cb008400781dc8993036413b44c58ea223c224dc1e908ff13fc2c68768836f06dc267402d828e052c0168a1488fb0c542904479812e165223ac3151619114609b827c888f1dd41e0877680a31b740284127945a049c36d436f85320a6c0574109801e042213fc27f05360dba13fc27f01b20a4a1b7c27d06630484069826a83d317240f485a10c9107a62bd81e90a6e0cc423e84e506de161c20b819304f50dbe1b781e90af6172423e833109ce14dc27286290c92111c23c847508a20a2c3ae445183e22934092836f0a6e14f41ed849b0086185c1358451098a02bc07a84e300520dfc14982970bd609c42cf80530192052a223c04309122eac22384c888fb17243248537091211fc0f88639088a2aa423e46398086114223fc537008612240d4847f1552111c22843a381fe0e8a264c44508a10e56264839507260b1c20a44c986ea0c5420a82cf07310c86223851f088a10541ca4037864200dc192449b88f6126c44e83bd111d11ee3b183bd0ec107a60f4864d0c92132423d87e883d30dbc2bd86390c9a168c56687e903d211d45ac464986de168a31cc57b06de14f402185c90c9a18e40f8847b0eb20dec324464d89120b942e4836f008618e40f8864988a2168a31cc36f0fd2168a2e4c36f0f4d168e145828d0d1515ee2a983308a6b147c23b83b6892f0294135436f86de219424b43cf893a0f3c16b8aa48a23147c1d58baa86df0cc42a9836f092f15ec5c0436f86de206c2d1881e86df07bc29b80670086122431c43318a7a0bcc29e80410a7a0dbc198849710ca14421b7c53d05e614f40208331092e22840f785370662125c29e80430912192436685c9078a193429a836f11511926198853d03de14dc03380430912172431cc1cb0c7114d629b8106874703b4011436f8a6a2c3a198c3310e71041e204836f04fa041c1d143318c920cc429e80408663208429b8a4d00861224135801103de0cc413c827d05fe2d3a327c381002515ee0e581c50086122429b81ef04fa15ec0c283c915522eaa326c26b17320612324c53d05e518e61e48bab1552062231ac111004518ce57e8b5e86570cac135435986b20c1e3fe8307007d170e1fa85c28c5b220c16188908c4b061430fc37b07f5186e06a81008c330c5408c461585f6159a0b0c1611101184e18085728c1b0a1439380a3141d17f618084ca8bd7198420284091135164e14582850eb50e5e1cb87328147293405145918e9a163e14486ac8b1b1254458458581fe03b42bec37107f5157e14686c684b3094c12c80ae82f302645104133826605e2094c95d0252263a2a4c80105061ab20bac0d902e9145628f86188a230a3c46044ff893612343b543978e760ef439a404980920e5a27cc0490cfd023e024808e89c7012434044df809219d21c0c0490701136e024867a898b012433b44c1809219c202fc04900bd1196024858c88c7012432e44618092199220ac049082911460248648883b0124434441b809218ca20cc0490c3d1036024861287eb01241fa43c980920f221fdc04908190fb602486248027012400943e98092138a1dac0490769088602482208753012455f43a780922eba182c04906090e860248b9e873f01242c8439b809223da1b6c04909890d560248adc84d301241344353809223a219bc04906a90cd6024874882130124084419980920662198c0490bd50cb60248a2e86570124198432380922842057c049015d008e0248022862b012450142e785861af2170c1f515750abe4608887052a0abc45742c58586163c28a85170c6a1142157c35113c50aa62d38b92851f0a34366416197ba223203bc049159e058456282fd051e18cc2678a2f06ba01dc192429f853e0a3c567429f85fa15c42678443152109be56285110a3e0a7a067c04902ba09bc56180fb019d0a7e17e8571074e0fea14ac8970f5622d211bc049070208dc011426f82ba14442608acb179d08ee15782d6847314840fac049150907660728185809213fa0c0c39b0cd9059e0248a67158608641c04133853e05ea08cc2c70725029e1478166814b012407d8a7a81471fcc367828310f501360698120809704a449640018476))))) (q (q (q (ReplayFast.packedGroup 6 0x2ed45c34407882227ea029c5eb00a50ffe2ab84cc87cf1334267806f03e900ee01d82d887af1b1c35f86bd0d6a1b0a1e9c9b903fa251a025c04b1309007e3ab88be801f007c007810082b7056c24343cd845e2af21e3caa9146e18a21e2c1fd13810f0626a84fa8757237c47384090c150e96135803914490e5e23b827c84571264115438d891610d41c6438f8b6e078c5aa849f097901fe079807e80cb01a4049809f00c90dae1b585e6870f066c1d2417f80da01a40bf82348707001c2aa437d8e2e0aa438a436190360ef440c43578a7a0e5a156c2ad106e0f0441d434781e6233c20a834584320d0e14b831b02c90c8e5c8832280ff06740bd807f160e19641eb8b5707310cee01f836d0ff90b1628d853482cf25bc0b340cf92de033a0c6c3c7058902ce23f80b2814f063405342b185620e3a13fc375070d075e27f81c503ae0ccc00287ba83af071413f81d70676292c3e6433b83ae071413f8701119e0c643e641d7838a09fc0eb833b0e021f1452587bf039a1f0459d87d90b7a145c254433b838a09fc4678333039628f40ac862486670714381427f838a09fc38083330a6e07bc135827904fa03a45a74333850a1ed2143c0fd0d0e0f14382427f84fe07140e6828706ce0cca143c1c504fe1a1c14386fe86671a8414387b884ff14dc0f7827e86330dc459f849d01da0fea189c53703de09e413e81910632233c18943198a6e07bc13c827d03220a8404f831386620c1629b81ef04fa046c3f5818485df0dd41d142df869e1ff2166c305003a06120ecc1d904d50ab61e383bd10910556149829102aa082c057415f82be0ff2139c4ef04210176307840511c900d601a805c84bf0c4c246425d8376125a001c513000606a2121c26b0c3a0cea102c3a304d507a629e860c83af08140f481d6840b00bc14287b683d300bc0e2859283cb0f242e141d7805e20120d6c1ad03ed073e04d82648363090c10841898bde04020c3c39f02f5040e21d81e5055a238a021c659107100be0f48103008600bc24881b0805f07a401781870205010e08181e9091214dc0f781e50876010c2878188837b0e041fb41b1839a208a0c3c1cd104d04ee419882505de2162021c10303d207340178043104e12444114043891210ec0f782ff1236010c0de81cf0045040e01781030a7a124c3b784951171049e3398446820707a4081802f03a62d1a081c13b024e07a421d85370086070c0eb84df1786040c513838f04d504ee09381e9087614dc2448a630276238a093c1e9024e10ec0218268824f07a421d85370912049c0f2813b83e21802093c57503d210ec29b804302062c3427883ab0cb5040e0f4843b10a100be2a9802e81bf0fa4289402585e21b6c4b9895b131a00944c940c78236092a05cc1f714ba2d4203ac115053609da02fc28b0d09017604385591079005629c8014805f07a4017853d000e07a40e68712805f049c02f802f0b421e9a02bc81d046900be093805f005e07a4093853d000e010c03a80570222045405c851b087e11041d481d709122b4c02184630206017205cc1e90a7a001c093802f00ea015c05c81d30a7a001c38140b983d2122422f8bc5022a22b456982df00ba2874139405d829a05e40d281f7018e06c202bc53d03d2049c017848900ea22b400385230086015c22f8bc5147e00f40ca890f05aa074c05c827701be01741f38a1d14c211e428985ab046e097a06fc14b09761ea43b184070ecd02e60fb802902f2052a03ac2d507b500be0f48075005e07345c04075805e049c02fc28d0d16125436440578a36055a017c53d03d2001c021805f00ea0f6c01782c905a202e40de8023022204ec0a4814700ae0814199865b01bd04ee29e81e900be01d405c802f05a20b240218489037a008c08881cd000e0f345c7818700ae04ec50e820504ee0974289832d07f2097a12ec1e9005e0b441648043017206f40118111030e081413b8a1d0a7a001c03a81cd171e0f3402f83db17520c641ab83fd0b0e0d820c3c53d03d2001c01782d100ea122402182c90172017c1ed81c9037a008c08881271752095c0a585db030e09742898325068a13dc2af84110599097612e8bd2830f02e40f4853d00be01d41ed802f05a20b240218489037a008c088814b04ae001c0e68b8f079a10a41ae818717a60c641fe853d17520f6c166c5eb13a9097e29e8ba907b617ac4d7425d84be173a05cc04303d200bc16482d1024e017c29e807517520f6c003848908b602e408883230046243c0d781c1035a0974530805d143a144c2d58571070609ce13989c484bb14f41ed8489029a05e452181b18f521d3205cc043032a02e407283228173065403a84890c822e3c0e081b1029600b402e80b9143a00a42898099012e09dc11a85ab043a0a820d8c043091205e40fb8277030e2a8c0d2835d1596097441e419582920f9c0a3415784fa299413d402f8a7a017c0f4807507b6010c244845f0a3600bc0e481cf0752019c08881ed0052052c13d81490bb6061c1ae8328805f049c0f4848908be146c28f8043005e0ea4088824a805f049c02f81e909122a7429e807507b6001c0ea802f0072010c2448611029a04540bc81a514860d7441e4075808612240ab82cd00ea117c220841480bf07a402f83d30af1017e0f48127022e14f400380430912017c0ca845f0592) (ReplayFast.packedGroup 6 0x2bb404340038006111a046c4e7039606ec02e8001005e09b429e81fb039e093409480fd09de02340b588cf04d60e8c2a980ed0346057c56a83e302fa0a6c0b2820f136105f6264829282cb01340b2802482d707e4094c001039e0934273802f0a7a0efc1f0816b074a082c094817d136104a616989e90252047a105c16b0002073c12684e700ba083c143416b8a7a00040e7824d09ce0efc3dd826b01c2148c02e802f0aa6079c29f85df0b6e165c105816a850f14f41f083a50aa609d60d184ce849b072c0dd8539097609f413c8449023609320e7c4e7039606ec02e8001005e081c01481cf01fa13bc14388cf04d6154c10280ed034611245ad852104ea012c0af84110db626ca0afc131046e0c040af84e1082d0a1e0fc81cf8052081c00084e7039606ec02e802f0a7a073c467826b050e12ec2a982cc850f0b4c14341cf839600040dd81cf0976139c02e853d02560a8c1b181f50aa62be2151c26b0976112400b8015172e109416641cf80ba06ec0e581cf0052081c2738001005e14f41358287877e0f844f4810f023d09961f484cc84bf0dbc149423d85360a920e7c67d05b608840e7402588220092112c01b05b2020a106c1f5044a008a098c3e700da07d42fe802280bb000411e820d000208f412f8131037601741328273803611345ad426584d606ec0768539076a0dc4132405d800208f412f826b01da03fc02e425f8262097c143823c808b0274048804502422f42132c3b90725097e2d0823c849b02440c2423d8262139c3e6416382c611345ac4227912a0ef445041e7919e079c12e401581ae00520adca4d0e0104c6000815b0262083629b81ef03ae110c2d085b28263056c00080fd0261017602e8b5a83f303f438041d988a616ec2f281f90a7d056e000815b149a0c4c000815b037609ac07081d9119e125c017820d0a82142c5a085df0b2e09ca106c02f03ce148c29f85df0b2e09cc2db820b88a62c0c28c859707121f8a0ecc001005e0762101c5230a7e177c2db828d07d507660ec85250f85076629f85df0b6e07620fcc5250a4e0a3436f41d98f8e1f042e587c282b700040ad81f903de0e9446d415b800200bc0e58701119e09ac0ec80e503f214dc0f783c91552056a0fcc001026300bc29181310a7d07a61a7838e836f03c426341b1919e03fc26283a282a70af40a985f28353091c0b281818152089c18d416b84be09ca098c5df0e1a1c1c09887088197032c555823d04c9055637884d50de504ae1a081b70042073a08fc6bf05ce1b1a01dc00f0075033e1dc8aa503010176225805c81472174011408b951a126a02ec1f5049a01b41f3404f92de0e041fc4003936204ac4c24001866600042a880a280030ccc25e88cf01fa09ac12e81c5149a072c07480050892013c5b8800107ce132c105885d000601742a7853a80bb12f419980fd119e0974526826b023e07140028449009e000426581e707e60ad417483ae80070ad425282e50946000c0d483df11a6158410182a31389000619984bd119e09740e28005039a06ec526826b01fa00040458155036207e406781e708220a4c0b5859900b9079e0ae837f06020ff20d8c15510ce15520aac08b0666293407e83dc819f227c5558870811712f419988cf04ba07140028449055e0734027800105ca07a2000c4bd0666071400288cf04ba013c5b8844904d6293408f82a7039606ec07e81fb041a083c10381b102aa0abc1ee8599138a227c04581e705d6161c067800083cf02b426140018822079c2f5896713de26fc4fe800112b50abe1bd8a34836312f419981c5000a233c12e804f16e2073452680fd036109ce3f08b370fdd06c61f28369055d013e19984bd119e09740e280050892072c0dd8a4d01fa101c2a7804f02aa12a42e681b082ab219c23f83dc809f0ccc25e84070a9e0714002826b119e129c254827305260554027816f067e2d32139ca87049e130a027c333097a03f4203854f039a0b4c25384a9041a233c12e81c5000a1124526829102aa013c1a48273057e1372078c0f115f113d62f589c6898f09742248225844a127a25ec1c50f7512a604c809b09e909ce27680fd07ba09ac0dd81cb01d2093402284fb04b9093627681f5098e027c25441cf889212f20d8c1cf049a06c20e7c4f5039e09ca27fc7bf0f8a04b43de4407838a101a27dc531101d0abe16982ae89f312bc179864b09da27b227bc6f30dde0514375405d936201744d744f18e1a051438444ef8a3e011418a44dd8b322712267c2f10d0d0ba62a783e4836f0ba45508341015a06da157c60d055d13161638614897b2adc265411f823e286414943ab82c6038c011405d80ba0eaa25dc04509b512a622483e7146e13d224fc2fb09a1127618a8188892b2c7c1fc42c5858a11fa1f5c7d916061bb202ec49500ba122c1f5449580ba122c26241e983d2230445d814511690ece55483b2892706fc24b44918ba61232166c4490a3e0b340fa83e500290e5e0c483a5072d0eb61db813507591236221847f94de187c011447789ba0922171c2e3150d107620e8694888f1b6c4fd410f8252043c4d842af86be0aba220c8c1110e0d44457443d8f8a1f6439744298d9a1af41a886c4883b1a445d08692880f07a43ed412f825204bc095891e83fb1b6c20341e7882217ac4f7895b13fa26fc0fe81e68813)) (q (ReplayFast.packedGroup 6 0xbc0608163014314fc2ef85b701410716430884d06d6210a0c2c5bf0be606120d0c4d7034106be581883e82e3058c01782ad0a7e17942ad85df0b2e16dc0e2817105522c0c41840a196061c7a04ac1450e3d020e0b182ad06f901ae035801b013e028404a8082828307840d78a22812b025416c413f827e050458340ef89aa2bd41e081e90be502060778080837706ec1d0417182e219a441541c5909220ec2c4882e837b16045ae41bb84460a42071c2ed0b0501de07182fd0ae62ae428f8076836f0fa409841b5843a18f20d8c26b008a0d0a0d4cb030c6e16d20c9c58b06110636146828b0d19017e146805e830f0b0c1c54185977e0e7423540439492010a0c1c19106610436000810c8303112424f411986ea04620becb2b030d010e43a804282ef25bc11b407780ee0a7c13740a78b8a029a0b8c83310c20634421416b86da06f204ac009073e02520b2c53f0bba281c390874f0e3d058e29385251095057e29e8a6880c3146c13c814702220182093c28b024d051e28f824a8257086423a412989a6014208ec843106e2f7c41d40c19012207a018c0310182051a087ca8302f5040607481bf014a0ed415d811281e3181430185ff031a181a049c28b0d1d023e03c8bda810f000416a4061836a0ea404f81f680bb110c2f640458002175a01ac0e501ea008a00ac28110f500163bd87910ee61e5c3c382c30ca1000e0df82048003000c00284bd119e00040e2853703de236c13580d3060a2d7c526813510ce1c3a008c0ff0af9001600280110aa20114078825d097a0abc0e2805c80230014008800101fa14cc526826b01d2023a008c005039a005400081c50a6609ac03080110396039431181bb01250046000826b00c2004401a800480c3001429981c5002a03b407f80f916be07ac10385450722024a01ac53307ba00d401dc20700c100462a880058006021c4678001038a07340dd81cb000a136c01d801103ea043a03dc33706490016043800104d6071446780150202154c01d825d000a2dc417d84e10a0e0c940b7807b04bd040604381cb04d607340e288cf002a000c01d8a4d01fa004412e8101021f0d9c3fc410183ea2dc417d855504920d2c19f83e1169a05c421840cf843a0d0a05fc38105f20ff41fb87b102de2a3419240a385ba22aa049c5670106028a00ac045097a233c13580fd04ba071452681bb039603a400a8001012615442bd405d8892001200ac045097a072c0e681bb038a233c12e80fd0006000400a84db08921f4402e4015800612f40e281cd008a09ac0708a4d01fa02fc0028553002902fe02284bd01fa073400181c504d6038452681e7002a154c1ef88d30822204c14a82d313cd005614e80150ffd024e299808f8aa21a7c5af408b87e22a8c0bb4087838a000c3e4405d85a60a5427c4045838a073401d854f09e21c1a01dc003038a1c3a01bc3f90326125201ac001074a09f2019c51f08922d12012c455163a10d448040158fba1fec3f3838d0ff1000e0e281cd00ba000c25281d7000214dc0f78250800700940008539002a09ac0018a3d01aa233c0e581bb00462d9402e87d10352102c1da802f0a7a00cc2d08255019e060a019c00300020054012853904d628f406a88cf039606ec0118aa907ea00bc30d84ab075a0ee40c14025800600540dd818104d628f406a88cf0396008c02e80250aa61f440d482f90702022c1fb402580ba154c0008003002a233c0e581bb004a03f42d083150a4600bc29e812907c614fc1c985df05821c1c3e7870a804b000c00a805d0fa2000402e8003005e154c291853d1752023438340158006000402e810f004a0054019801904e500ce07e853904d603fc0768033017e06141638b65064d00ce13580ed01fe03f429c8185058e0ca40438035040e2bb413c401580ba154c00080250a7201740878015149a09ac07480fb15f206140dd83f505d2136c55483b3006e14345e6811d084e095c0474015804a0174087800300020114174826b001e189c01d8163002a171c0198100806f2d9401b405b80120892022c02500060114000402580ba04ac01285530251009602e8553021e000409580fd04da14f40fd815f03460f8c0b2806b0012005c0348093013a2cd402d81210049059613581bb01fe18641d1415f8b4204ae02e853d0256154c5d4412b8256000c000802f04061f02095c001149a000c01785230879043e0fc810e8253168456a410f80061c04526826b01c2043c3df83cb0d2d043e27f87c0808b06ec56687e9022e07b40148aa3028615a4022408d8a7e177c2cb85b70fb22c0c47588c50e3a2352022c53903962b3408b80911762136c1fa802305720eda001c1bb011a000c135804501fa06c2022c05d0006154c46781cb0376000429e8045059a12ea022c53d00ba0234001855304d6139c000802f07be234c0228129021e00a40be829b034e26c2094c68703ce07f2022c55304d6233c103820f02fa0a6c026827504ba140c5b84003811a139c0e581bb00ba000429e8003097609342248245008a09ac07683a307ce01a40378507064901162a981b7039606ec135810102560a8a001c08d09ce072c0dd800100060114076826a808b01141064003811a139c0e5805d000200bc29e83bf07c2154c13581b70346191430d83a50822000c0d1826d03f6081c1078277004a) (ReplayFast.packedGroup 6 0x154c017803304d606fc06280e5149a004401c80e1089e014432781b1023d0146000844f0a46014429f85df0b6e115c145862080a30004113828b03421be2008c0330b4203f4008400580660004028806d00d201bc06880650bc201440198005005e113c02e828d01e1017646780fd0e51014601980050a4606fc1358039000200bc02f805101fa03a424b808d00ba14e432183b50225017629e80e111a602fc02e408d806600142918001005e063452c820480bf00cc0df826b007214f402880fd01d2125c02f85550676141c5b8405f80660014017853d04d600e40fa821f11a62d042ee8a070a4606fc000818d011a0aa4103864f0251014600280330023000402f4005806609ac07c8a4d01c200bc00288cf01222b3408f400580660044119826b01f229340df80e10a7a0004017832b018a001402882f90bc21552002c033002208bc13580e5007214f400283e70a121552002c033000209ac07c802f037e03140938004802300cc13580e501f229340df803901c214f40008011005e034419580c5015e01441c083ab05f2155411e8a5107ed03061a58512815f00cc000826b01f200bc0df80d1018a049c060800581ca00e407080050c9e02ba062c0e5007207940434005805e00cc000826b01f2148c2278087024e1f6400240c180660344195826b01ca03e452681bf007203840008011005e07d410f81270a4614fc2ef85970182104409381b513b103061c08177060204c423c832d157216ba050c53704f209ec0f88634810300ac54a80c5065101d60f782ff00ea1182019c033170100c6018814880671e9c01981ef0fd2004401981ef010214dc128802f0aa603045a085df0b6e0832040c03303de1fa4019853703de019c008844f0aca073c0ce8b2f00fe028404083c9175628cc2b68112814315940e7844f00fe0d840178202808714dc0f780670a2a29cc021858b076900ce0198553104e0684411408b83da094c1084083828a208a019c03301062924017852302be14fc2ef85b71606208a041c033082600bc0af8523014100ce017844f02c600cc00c8009002e01a40e58a7302fe0ab40b8853f067617940e2834f15d500ce01987a680ef019c011403382c600440178033055a01dc04180df019a096c53c8085055a14f4104821701160f6c4f040df80660ab40178b4103fa177a041c07700660ab40b1802f0a7e177c2f2855b02e202140e2808315c20b0401f834f0a01020e2ef85b7035d01de01982ad02c600bc0b28033005e14f404183db01be01dc38840df805e0ab400884110fbe27ea019c1e90396159412d81f901e600440198b0714f2065c10b835d01bd00ce0e58565038e07e4079844f00662b7c4a5858b031606da019c1c7089e00cc0dc813300922b2c2b98159044104ce0e381b90092062c11081330462106a0d5c017013a02440d5420785762ad20ffc357015f148c02ec7d9090a07fa02dc2bb0845014e145877a80230174008844f0aa614f425c4011815e14e4029820f037e09ac01c853d00ba00bc22785230022082c2488369040a035c0c6805b020108163ec82a90fe903b629c81bf04d6003c1d2840d14ca09f2008c53d089e03b425a801116b602442368562815f14f4029805d041e081405788d3037e09ac01c80e1005e148c5a087d90bbe165c105853701ae03a424b83ed16be137c15d846f099607fe0ff889283b303a419d41b583fe1b72046c53d11a62d042ee8a070bbe16dc291818d055202340ec8b03036a21f2102c1bf04d6027404f88cf009a0a8413b827b08e207da057c20f04d606fc10280fd00a604241054053841e06fc135803900a6021c566809106560fd45874053841e09ac07c8a4d01c200bc02988cf023d014e107820700ba014c10540518a460142029ca4d04d603e40df8537007203941e484df0a7a0f6c5d480530cf22f2c149872880a7143413580e500720f2428181bf0a6e137c1958097082214dc09282bb15520d3424381f3005209c4057814b0176014a04bc097022a2102028c1270a7e1f642ef85dd0b2e281c0ff805109a62dc439e41ff966e07fc145877e800b0a2c002420f80ba1e9a105c44f0a7a017425a420780ba14f422784b881af14dc1d2836311b6035c236852083bf006400481de83d7176426884e916c1047e39582f50e5901d608d88da80bb017400082070fd22e0202ec0010a7a01745d9406b86be113c169811f0852278a02ec1eb039e14f4227810f04160d64227853d03d6073c087806b00020d841058085005e12bc29b81ef168201d42ef805d0b6e0004106cb3b1049082e08785550a1a0c1a03ac0a900ea04540458276821f021403f80f314e62c1c13f8197021e096c0e38a790372081c230839b02222b0413b41eb839e0004017844f03d601fc1b082039682177c017800103fb0d8440b85a7103107ae29e81eb03f712942aa41f981e60e1a0f5c53d089e12bc2a9800103d600bc0fc836102c602320fcc53d03d60f6c0f5844f0a7a12bc12d800102c6073c017820f03f208244708aca83f30d8440b82a9101907ae0e7844f0a7a12bc0e3800102fe154c079807d03d300040608163005e03363ec882480fb00cc281821b099608ec024405d80ba13ac2748337015e096403e80cc83cf000438841e1815a093c5d241d783de236a0e7c0010e25073611883268397))) (q (q (ReplayFast.packedGroup 6 0x136c3f5801308660fb4206811b01aa0e5c56c866317620a5c10980750932114c05182890d9500762278011006e09ac0df81d107ea14cc07684b3092603a411c84ed0c4621740898409003a01d614486cc803b051400e862d13d901ae008803704d606fc29983dd0b5a005c2a2854f01ae0404144806a80df00443b3801100de153c3b7406f802200dc036802504d606fc03781d109b605143b583ed0de901be13580e10ec22bec3b1406d8a9e009407e8037000609ac0108011089e042429984b307a2005a01bc03709ce01b2029c053160501b6227801103b501961b8882d08c9017e1ec832106e6067a028c61d009b2d7c53281ad04f602a4090404984d603ec07488c316bd00de01b82890d3100de008874680670a2436240258b1e00443a6401d889e08aa00bc01716622e645af401784f609e42fd804c80170074005891b08ea0f72008c0010022005c0758551002e0004467801115f21c4200bc0170aa600140008011002e153c39287b30cce0094412825b038e218c019886d006e0122019c0010a9e199c3d9825b0e4a14dc0f788db0b4a129401980750322069c026817316bd012621b84d9057a17cc0f184bf04260a5c53c814f02ba0cbc1f7885a806f1004202816710b5009612d820915722b2c10e8079053601941324017802200045d98551004a012402f801100020144430801703de129c46d85a5032200da00bc8250e4621ac00b8529164a10e440885f905da084c2d8829702ba216409d82df084101a626c81a880a3009402480690b4a07bc46d8191094e004401bc07510ce0ee40f78533000200dc0288719020e1c6a034c001002e208c24585d516490146026817480930094008800100be2ae4565821d053201241ff806500d21c8a024c1ef10ce129c028804880d3087400083ff012a0196224815908c1017e000880a80bb104440989fa806f07bc0eb80d9006e14cc28f863280a3110c1868baa809314cc0f784430c6500ee2cd81868023000400888cf1015004600280010076004201fc52b01dd00ee2a888288023001400080110a9e20a2019c4a5024500460028011000200ec414401180220b0401980010f4a202c3898113007e0ce4233836507862f2420b808f14f2057405384f4808717a447640118aaa00ec00885550066000422780490086014402e84350916042c2de85b70b3a017c42481850c8d017e08585bd0b3a00041dd8647103501760008822808714cc0f784a700ce010c0e384610792120c15b819e8087000402187a280ab28cc32f832680a716d4503855c8087129c43381ef0a66169446d82990272048c05e80cb16360ca2019c025002200cc02986310086051431640538066009400080430092208c245810b0b6e17445eb4051907e042c2da8a0702390126000882680770f5401d87e8808714cc00081ef10ce129c38988db08a204d409c817b0466048a019c44f0022001414a82d306be110401984af05e62792019c005089e00440f780330fd20f6a019c35f05a621944338295175211044f1402580021e92008c005002200942a88001089e01fc3924025800a00442a880328023014402180490022039c2aa83d902321182008c01100a6001400880430092017402f80f7089e019402a83d90a6600941a28347062a289c1c9405589da0152032c01103cd017e07380f70982079c55c82e305c10176021804901ee039c1e48537037211f2029c001000a153c3924049809201462a7801100020014392404980860144024855480a3010c008800500a2014c02e885506ee0dd4230405d89da113c02ac35f05e612bc325844113f1014e227855507b22b8c42a851f06ea0e6423b82d7015601540a640518aaa0f6443340438022000437e402586e62bc40c7819e802300442278025008601261ec81b90729010e0798b07032e021413f810f0aaa096c0e38a7903720e6c1a9813f011605f4116835d1699009600881b9038e0c5452383b901e6012422782d70566062c1108875058207e452480050086155412d805100ba0954409805f0ae600942da85bd140e16c4029405f9026113c0dc81c700920b0409980250b6a281c5bb887e80bb0cf4060821480a301241608315000a113c244807d004a16d42de8a070b6201444098053883e0c42028c44f031605ac3fb84011176054c43f4043838e06e418a887503f6010a019c0010f6500460088001000a113c0288367006621143d9405180021e8a019c0f304fe0b3c0dd814105320bdc18e817c803f07845de4011800a000422787b30002064c4224005800a007c008402f91b6034c5af402d800218fa00dc28b08f5001600284e70021005e591882480231e94002c01100da0014019800100a200cc008802d013e000404e8017012216e40d685d3005e148c002818d003608142a9828f09fa1a7200dc02d006600040028011013e027400b80910b7206b429b81ab0036113c1e74051967a0192016c03304c200460088033003f00042d14011800a154c019802f04d606fc062852300720014072832b00a20004016801101c20174327801f090a1f640298b37114d0176291801f0fb222dc0de88bc803f14f4291822701de007a016c18105f608c410b832500f610ac217811500590146017803304d606fc06280e5149a0044002803901c2000402e81ff0aa6193c028405d800a) (ReplayFast.packedGroup 6 0x14c033890f022a2acc023856b143a11e4576840f092a01044e34047829a054440f86f507760f4a01dc533002200ec025804704f9012e0d98b31052100ee00880330a66012c02287a50012005c023814708be07540108105028600ec2b54053836607dc04c823f00ad011e0198111008a1e9400481d50752214a020c041008d012e0bc8137161501163d280090066005c01b8a3f0a660ed201bc7a50022002401980370a8600fa020c71908061c6a01fc5331722075401040378a6600dc00b81d5004204140ca8081022a05340d280c901760ca201bc2c905a2008200bc017006e155201dc02915da09da01bc3d910aa0e4c1658414806700442c8401d8a3e10fc00e403188be146c0ea8076804707040ea80228043008c0888067166209ea00ec539018e008a00bc1d5062900463d281c90011003e2a88afe801b0554317400980062082002c4090bd6276a001c005001202d40068553002200240188003002e003c526800504d603e407280f5065600843278537003a00cc0228343144e0f3422784b900820a544e54033949a1cc200eca4d04d6039407a832b0042193c29b87310686289c15d81cc802f00342a980168033016413b40178012001401880110006003c00b844f09620ec43b88019165200ca00cc4ed0c960f144b18a1d0065005e135832b149a0114398400f8062000c526806c800700340188011089e003c001801700321fac249401984d603ec07484e51186236c29b84631472144200bc003001e003401880170632074413581bf07ea0e9446d8537072e0b142128468802f000c007800d0062004422783190485000e0078537006200240088005089e006400180fd04d603a407d8049037e0384327835b0ee201e408080370db1000e00c800f001a00240088005003a000c37d8079000a002436c80310a6e0e9413581d1005e00a40708011031211b400b807d077e04b200bc55300d6126400b803f0dc1000e018801d001e09ac0848002803b00c4008844f003a090a01bc03b00f9007600780310022113c135802f01fe230a00cc00f0a6e00340188011089e110c319852103e607c400c826b01d203ec02480a50202193c15d820703d615cc274823103320c5c19a40198062003c29b84430c6607c4290831f093a09aa007c009002201ec006855300220024002844f00d6003c14484f6802f04bc216804a801f014c3cd400d806200dc13581d1037e00341fa800f06562c3c043400f8062003401b81d1037e005c13583f5001e03a41fd400f803200c4006803703a206fc00b826b0a7200241d2800f074e0e5c1f28480803300c400680170b0a09aa00bc031006e06fc0e8826b001a0fd429c800900220014227807f01da03a411c80b3002e01e459d85b5140e1704047801905121ba4377854b0dc9005e3cd80690f3900360188037037e074413580e1001a00240088005002e14dc02e8a4d0656039407c805b088a193c037801d0822204c02f848904021cc41a18aa9079a2eac014894880bf0d6c0708b3b0e7e16f42ce8ba90711017600b8537006200dc0df826b01c200240088005089e00bc014804307be234c037805d0402017c0748101076a0a544a7405f834624aa02ec009000a00c401b826b037e005c02183df11a60044070806f03a2003402e80a5011a016c03e801d025a225a02ec1a301ae26c2021c0fd00c9005e018826b01c200240088005002e010c07c806f091e0aac47d8afb11ad010e018826b01c20024008800500ea010c07e806e808701d437d4017806200dc13580e10012001400b8a4d065603e43988045003a2cec2da8a0700d2010c47d40458892017a00ec8d911de2bec47e4017806200dc0df81d104d6038400680090022001422780170a3a146c03f83df11a601bc045808d00fa023c3fb805d008a007435a812d11f1011655d8acb008a14140b78234811f0a2435d408d814a076405f850d00b9022e0088009006209ac46983df03a2113c30d808b15962e0c25a89d681170014004873080ff00440188009000a03f437d82890d1101f614486d080eb123c03a407b889e02ca03cc2890de101d614486ee80df1e343be8afb0f1101b600280090e1d01ae3cf82890de5019608483a280bf184c067403389da00ca028c1f304e22eb2017c537005d00ce32589dc8063002400288288033057414b80e314f900362aa8009801a002400c8011089e00c408681dc8063113c00881df001b1544006401380a209ac0df8016801b004c006854f0062293439b4031802600342d08533006600dc1958545089e004425987eb04d62934070803080670034009826b01c20f542d08a4d00631ccc57d8734804b055c09a84b30a8900362a78827006e004c00683d50a66151422780110966122408b880b0fd200942398825075e08a426a84010bee1532012c4430fd211bc55d400d801a207c00fc8191602206a006c0130a66004422783d90a8a153c25980650a6600dc00983d9089e0044006854f0a8a12cc02f832101e6007c07b8474803f14cc01081f1105a0d1432d801f04f100361ec854f0a661514259832100be21541cc837706ea00c408a8025001a07c42c5827903c20a84095874b03f2099c53c402586ee0ed2009c06f0066153c009401d85121b5403486d6802700dc012826b03a206fc036806f00d60fd4299801d091a)) (q (ReplayFast.packedGroup 5 0xa241eb400980060014000800f000e14dc00980090aa2035c2d44009800e001401781f100c9001e00280010022293413580e9009a14cc0048007000a00040088a4d04d603a4026853301fa0efc00280010022293413580e9009a14cc00481d301fa098c1f084b702d2275a008c0050022074c38140178f061e2c57d8778802709ac0024011800a004400080030dee0a2c00187448023153c00280090a660004012826a801300040018009001f003c3ca82890dd5003e1468092801300042998012800b00440078009002e0e0c0028539002200642a283d50b21006600280090f4a0044250803303822ce2002c01115fe0024002853700661e9400b857f094227fc0ea83d9154e10ec0428b91027a008c06e8b0c800b00cc3d28009002e0044002802100320e0a010c1c10062117c59881d500c100663d28011001200140e08033007e14cc2a283d915a6116c0cf40058012005c0088027003200cc3d28009002e00442a7845d000a090418582671776026c0cd8a5b15da11e42f186a3081217ac4da4005803200242a18459002214cc01987a50012070400b81d50042025c2a784df10ba00142f185f1158d001620884ed00090066004801700220064013c007096d006601981250f4a002400b80110a9e00dc42284590076150c00c8027061608bc1198071008100660158029003205ea013c0090f4a075430480090a9e1e9400b853303820044019802102960454022835f054e049400180b903ee297405684df10ba105c20485eb134a25844f989f7061e02dc013404590ba044a01dc1d5108a153c29981970a8600ec13c4041903e10241dd895f00e625d201dc1c1017206cc0fb8a5d165202b453c82351792105c0b68089009e17ac20489f712fa27ac4fe838502c100de22e8008802f004400b854f15fd005e3d280090382002401b8537002200ec008801700660f5457f40178022002401b8537002e00ee4ff8afe802f005c00480370a6e00cc3d283db0afe075455383db0a6e15fc2508103005207cc0ea843b05922c3401180a109be28b406e80db00a22b2c14b8143046202ac02a84f310dd005e3d28009002e00ca018c45f087e00c201bc03300222ce42aa80370a661e94008800900761514029804104f20a64022802b018608240ea84590ad613b426f8479000901163d28011001200dc022853300761514029804104fa09e414c803300ce0d7c00b81250006075422c890f0042137c0a682a710ba104418185eb015629dc276840912c227ac4f989f701620c3c0134041806614cc3d28011001200dc01d805300ce005c48781950f4a00240088033002e00dc299803b0a8a) (q (ReplayFast.packedGroup 4 0x2aec3ae4011880210141bc8764801f00041ec83d50ec22c04004400d8a5e27fa005c82700021dbc001828110f1002640d800300021d8c1408876800f0f6443a851d0a8900163b4876f028a1daa001c003119e18ea001c009000e0014001843b04d1000e003800500121fac00187e9065600b2004c0050012001c000831f038600741344009800e00140438003800a000400187ca800f001c29b80090876001400585f5007a070c26f8bc3056209aa005c007000a002c00980091786070c01a80f9001a2e44569400d8912001400385370012004c00580e501f22f0c00680f5149a00040e9843b006a138c1e382bb001e121c269870f00362822007c1d308de2b1c51e815a801b12841918ad28017001c29b80090876004c01781f1001600e426f8bc30562117a005c005000e004c017846f0912003c00481f1001600042bb81f303a62f0c17783bf01ae0d5420c82bb156a0044123888501b20032008c3bf000215dc008818315460036178841d051601ac371800c80230efc00081d304c62712007c005000e0024009802f03e2002c02183e0801710ec29b89ff0aa2002c1da857e801300140048a4d00061ce2004c0050002000c0078551000a0024003826b01d214dc0008049037e00e432780e101fa000c0078017020216641ee85450912) (ReplayFast.packedGroup 3 0x14001860d1052000400340058a9e0012003c77100060052002c00b000a000c4008281050a1d3441480071042002425380828013000c4008285105215242a8881f00120f641ea801e801328a40414007800620041428829000e154440f400780062004142882905021d342a48063001212b43898b01000e2062002c003000a00043ad862b149a1c9a002c0030002164c1408771000a15443b340058502001400081d30e8d00161408001000a0004001859305021dc4141868b001e003451484890b420a04296876116020024005876900221d7c31083510add00463a380ef0eda110c008862f09a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18739 : (runProg 6 (evenMask 217) (s18739,get4 s18739 0) p18739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h63 h64 h82 h89 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s18739 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5315 u26 26) u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u28 Z990 28),Z2401,Z4010⟩,⟨⟨Z291,(R (R Z5653 u36 36) u100 100),Z291,Z291⟩,(R u32 (R u28 Z1399 28) 32),Z2662,Z4716⟩,⟨⟨Z488,Z5864,Z488,Z488⟩,Z1914,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨⟨(R u7 Z723 7),(R Z7197 u16 16),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2128 121),Z3642,Z5158⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5357 u26 26) u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1064,(R (R (R Z2478 u16 16) u46 46) u64 64),Z4176⟩,⟨⟨(R u71 Z326 71),(R (R Z5677 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1603 u96 96) u127 127),Z2694,(R Z4778 u22 22)⟩,⟨⟨Z541,Z6766,Z541,Z541⟩,(R (R Z1971 u110 110) u118 118),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4948 u14 14) u26 26)⟩,⟨⟨Z802,(R Z7464 u16 16),Z802,Z802⟩,Z2207,Z3733,(R (R Z5193 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5378 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1163 71),(R u121 Z2542 121),(R Z4416 u29 29)⟩,⟨⟨(R u71 Z365 71),(R (R Z5705 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1712,(R (R Z2743 u54 54) u61 61),(R (R Z4840 u36 36) u100 100)⟩,⟨⟨Z590,(R (R Z6830 u24 24) u31 31),Z590,Z590⟩,(R u71 Z2016 71),(R u128 Z3102 128),(R Z5022 u14 14)⟩,⟨⟨(R u82 Z897 82),Z7632,(R u82 Z897 82),(R u82 Z897 82)⟩,Z2248,Z3801,(R (R Z5229 u22 22) u29 29)⟩⟩,⟨⟨⟨Z194,(R Z5400 u26 26),Z194,Z194⟩,(R Z1229 u96 96),Z2613,Z4600⟩,⟨⟨Z440,Z5794,Z440,Z440⟩,(R Z1790 u36 36),Z2854,Z4874⟩,⟨⟨Z644,Z6882,Z644,Z644⟩,(R Z2078 u100 100),Z3352,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u82 Z915 82),(R Z7792 u31 31),(R u82 Z915 82),(R u82 Z915 82)⟩,(R Z2292 u100 100),Z3860,(R Z5271 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5325 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1006,(R u63 Z2413 63),(R (R Z4058 u14 14) u26 26)⟩,⟨⟨Z295,(R (R Z5663 u36 36) u100 100),Z295,Z295⟩,(R u32 (R u28 Z1411 28) 32),Z2666,(R Z4749 u14 14)⟩,⟨⟨Z514,Z6715,Z514,Z514⟩,Z1922,(R u128 Z2913 128),(R (R Z4932 u14 14) u22 22)⟩,⟨⟨(R u71 Z740 71),(R Z7244 u24 24),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z2159 u46 46) u58 58),Z3649,Z5163⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5361 u26 26) u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1073,Z2489,(R Z4254 u26 26)⟩,⟨⟨(R u71 Z330 71),(R (R Z5684 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u1 Z1663 1),Z2703,(R Z4784 u26 26)⟩,⟨⟨(R u28 Z554 28),Z6778,(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1976 u110 110) u118 118),(R u63 (R u57 Z3029 57) 63),(R (R (R (R Z4967 u14 14) u29 29) u36 36) u100 100)⟩,⟨⟨(R Z810 u96 96),(R Z7473 u16 16),(R Z810 u96 96),(R Z810 u96 96)⟩,Z2223,Z3739,(R (R Z5199 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5383 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1171 71),(R u121 Z2550 121),(R (R Z4482 u36 36) u100 100)⟩,⟨⟨(R u71 Z369 71),Z5754,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1744,Z2761,(R (R Z4844 u36 36) u100 100)⟩,⟨⟨(R Z596 u92 92),(R Z6836 u24 24),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u71 Z2022 71),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z5073 u26 26)⟩,⟨⟨(R u82 Z903 82),(R Z7708 u24 24),(R u82 Z903 82),(R u82 Z903 82)⟩,Z2255,Z3808,(R (R Z5233 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5408 u26 26),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1234 u96 96),Z2632,Z4632⟩,⟨⟨Z472,Z5800,Z472,Z472⟩,(R Z1814 u100 100),Z2863,Z4887⟩,⟨⟨Z651,(R (R Z6935 u16 16) u24 24),Z651,Z651⟩,Z2083,Z3385,(R (R Z5132 u36 36) u100 100)⟩,⟨⟨Z943,Z7813,Z943,Z943⟩,Z2310,Z3866,(R Z5277 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5333 u26 26) u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1021 u92 92),(R Z2448 u127 127),(R Z4092 u14 14)⟩,⟨⟨(R u7 Z317 7),(R (R Z5667 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2671,Z4764⟩,⟨⟨Z522,Z6748,Z522,Z522⟩,Z1928,(R u128 Z2924 128),(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨⟨(R u71 Z748 71),(R Z7349 u24 24),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2177,Z3677,Z5179⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5368 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u82 Z1108 82),(R Z2502 u110 110),(R Z4280 u26 26)⟩,⟨⟨Z334,(R (R Z5693 u36 36) u100 100),Z334,Z334⟩,(R u65 Z1694 65),Z2714,(R Z4791 u26 26)⟩,⟨⟨Z573,(R Z6809 u31 31),Z573,Z573⟩,(R u7 Z1992 7),(R u121 Z3047 121),(R (R Z4977 u14 14) u29 29)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z7484 u16 16),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2238,Z3762,(R (R Z5205 u22 22) u26 26)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5390 u26 26),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1177,(R (R Z2581 u54 54) u58 58),(R (R Z4496 u36 36) u100 100)⟩,⟨⟨(R u1 Z398 1),Z5768,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1757,(R (R Z2770 u118 118) u125 125),Z4857⟩,⟨⟨(R Z625 u29 29),Z6863,(R Z625 u29 29),(R Z625 u29 29)⟩,Z2044,(R u128 (R u126 Z3302 126) 128),(R Z5080 u26 26)⟩,⟨⟨(R u82 Z907 82),(R Z7719 u24 24),(R u82 Z907 82),(R u82 Z907 82)⟩,Z2271,Z3827,(R (R (R Z5250 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5413 u26 26),Z247,Z247⟩,Z1384,Z2648,Z4652⟩,⟨⟨Z478,Z5817,Z478,Z478⟩,Z1893,Z2874,Z4899⟩,⟨⟨Z689,(R Z6987 u24 24),Z689,Z689⟩,(R u121 Z2112 121),Z3430,(R (R Z5136 u36 36) u100 100)⟩,⟨⟨Z958,Z7837,Z958,Z958⟩,(R (R Z2320 u46 46) u61 61),Z3881,(R Z5288 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5353 u26 26) u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1054,(R Z2453 u127 127),(R Z4136 u29 29)⟩,⟨⟨(R u71 Z321 71),(R (R Z5672 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1590,Z2679,(R (R (R Z4772 u22 22) u36 36) u100 100)⟩,⟨⟨Z531,Z6758,Z531,Z531⟩,Z1951,(R u57 Z2945 57),(R (R Z4943 u14 14) u26 26)⟩,⟨⟨Z788,(R (R Z7437 u16 16) u24 24),Z788,Z788⟩,(R (R Z2188 u110 110) u122 122),Z3710,Z5184⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5374 u26 26),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u7 Z1141 7),(R u57 Z2518 57),(R (R Z4322 u36 36) u100 100)⟩,⟨⟨(R u71 Z361 71),(R (R Z5699 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1701 65),(R Z2718 u100 100),(R (R Z4801 u36 36) u100 100)⟩,⟨⟨Z581,Z6817,Z581,Z581⟩,(R u71 Z2007 71),(R u121 Z3060 121),(R (R (R Z4996 u14 14) u36 36) u100 100)⟩,⟨⟨(R u82 Z891 82),(R Z7584 u24 24),(R u82 Z891 82),(R u82 Z891 82)⟩,Z2242,Z3778,(R Z5216 u22 22)⟩⟩,⟨⟨⟨Z188,(R Z5394 u26 26),Z188,Z188⟩,Z1220,(R u82 Z2590 82),(R (R Z4508 u36 36) u100 100)⟩,⟨⟨(R u65 Z424 65),Z5784,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1762 u100 100),(R u63 Z2836 63),Z4866⟩,⟨⟨Z631,Z6871,Z631,Z631⟩,Z2070,Z3326,(R Z5086 u26 26)⟩,⟨⟨(R u82 Z911 82),(R Z7730 u24 24),(R u82 Z911 82),(R u82 Z911 82)⟩,Z2284,Z3831,(R (R (R Z5255 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨Z287,(R (R Z5451 u36 36) u100 100),Z287,Z287⟩,(R (R Z1389 u89 89) u92 92),Z2657,Z4696⟩,⟨⟨Z482,Z5833,Z482,Z482⟩,Z1902,Z2878,(R Z4916 u14 14)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z7075 u16 16),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u121 Z2121 121),Z3505,Z5151⟩,⟨⟨Z969,Z7848,Z969,Z969⟩,(R (R Z2344 u110 110) u125 125),Z3885,(R Z5301 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5317 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u82 Z997 82),Z2402,Z4012⟩,⟨⟨Z292,(R (R Z5658 u36 36) u100 100),Z292,Z292⟩,(R u32 (R u28 Z1400 28) 32),Z2663,Z4724⟩,⟨⟨Z490,Z5866,Z490,Z490⟩,Z1919,(R u128 Z2909 128),(R (R (R (R Z4925 u14 14) u22 22) u36 36) u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z7198 u16 16),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2131,Z3644,Z5159⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5358 u26 26) u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1067,(R (R (R Z2480 u16 16) u46 46) u64 64),Z4184⟩,⟨⟨(R u71 Z327 71),(R (R Z5678 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1604 u96 96) u127 127),Z2697,(R Z4780 u22 22)⟩,⟨⟨Z545,Z6767,Z545,Z545⟩,(R Z1973 u118 118),(R u63 (R u57 Z3019 57) 63),(R (R Z4949 u14 14) u26 26)⟩,⟨⟨(R Z807 u96 96),(R Z7465 u16 16),(R Z807 u96 96),(R Z807 u96 96)⟩,Z2212,Z3735,(R (R (R Z5194 u22 22) u26 26) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5379 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1165 71),(R u121 Z2544 121),(R (R Z4472 u36 36) u100 100)⟩,⟨⟨(R u71 Z366 71),Z5717,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1729,(R (R Z2744 u54 54) u61 61),(R (R Z4841 u36 36) u100 100)⟩,⟨⟨(R Z593 u92 92),(R Z6833 u24 24),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u71 Z2018 71),(R u128 Z3114 128),(R Z5029 u14 14)⟩,⟨⟨(R u82 Z899 82),Z7682,(R u82 Z899 82),(R u82 Z899 82)⟩,Z2249,Z3803,(R (R Z5230 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5401 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1230 u96 96),Z2619,Z4612⟩,⟨⟨Z467,Z5796,Z467,Z467⟩,Z1791,Z2855,Z4876⟩,⟨⟨Z646,Z6883,Z646,Z646⟩,Z2080,Z3353,(R (R Z5129 u36 36) u100 100)⟩,⟨⟨(R u82 Z916 82),Z7808,(R u82 Z916 82),(R u82 Z916 82)⟩,(R Z2293 u100 100),Z3861,(R Z5272 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5328 u26 26) u29 29) u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u82 Z1008 82),Z2428,(R (R Z4068 u14 14) u29 29)⟩,⟨⟨Z296,(R (R Z5664 u36 36) u100 100),Z296,Z296⟩,(R u32 (R u28 Z1412 28) 32),Z2667,(R (R Z4756 u36 36) u100 100)⟩,⟨⟨Z518,Z6725,Z518,Z518⟩,Z1923,Z2914,(R (R Z4933 u14 14) u22 22)⟩,⟨⟨(R u71 Z742 71),(R Z7263 u31 31),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z2161 u46 46) u58 58),Z3651,Z5172⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5363 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1074,(R u128 Z2497 128),(R (R Z4260 u26 26) u29 29)⟩,⟨⟨(R u71 Z331 71),(R (R Z5685 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u1 Z1672 1),Z2705,(R (R Z4785 u26 26) u29 29)⟩,⟨⟨(R u28 Z556 28),(R Z6789 u16 16),(R u28 Z556 28),(R u28 Z556 28)⟩,(R u7 Z1984 7),(R u63 (R u57 Z3030 57) 63),(R (R Z4969 u14 14) u29 29)⟩,⟨⟨(R u1 Z823 1),(R Z7480 u16 16),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2230,Z3756,(R (R Z5200 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5385 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1172 71),(R u121 Z2551 121),(R (R Z4486 u36 36) u100 100)⟩,⟨⟨(R u71 Z370 71),Z5759,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1746,(R (R Z2766 u118 118) u125 125),(R (R Z4845 u36 36) u100 100)⟩,⟨⟨(R Z597 u92 92),(R Z6837 u24 24),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u71 Z2023 71),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z5074 u26 26) u29 29)⟩,⟨⟨(R u82 Z904 82),(R Z7710 u24 24),(R u82 Z904 82),(R u82 Z904 82)⟩,Z2258,Z3823,(R (R (R Z5247 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5409 u26 26),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2634,Z4636⟩,⟨⟨Z473,Z5807,Z473,Z473⟩,(R Z1816 u100 100),Z2864,Z4892⟩,⟨⟨Z679,(R Z6939 u16 16),Z679,Z679⟩,(R u57 Z2086 57),Z3386,(R (R Z5133 u36 36) u100 100)⟩,⟨⟨Z945,Z7816,Z945,Z945⟩,(R (R Z2316 u46 46) u61 61),Z3868,(R Z5282 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5336 u26 26) u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R Z2450 u127 127),(R Z4096 u14 14)⟩,⟨⟨(R u71 Z318 71),(R (R Z5668 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2673,Z4765⟩,⟨⟨Z523,(R Z6749 u16 16),Z523,Z523⟩,Z1931,(R Z2927 u118 118),(R (R (R (R Z4940 u14 14) u26 26) u36 36) u100 100)⟩,⟨⟨(R u71 Z749 71),Z7392,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2183 u110 110) u122 122),Z3691,Z5180⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5370 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u82 Z1114 82),Z2507,(R Z4282 u26 26)⟩,⟨⟨(R u7 Z335 7),(R (R Z5695 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1695 65),(R Z2715 u100 100),(R Z4792 u26 26)⟩,⟨⟨Z574,Z6811,Z574,Z574⟩,(R u7 Z1993 7),(R u121 Z3048 121),(R (R (R Z4992 u14 14) u36 36) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z7486 u16 16),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2239,Z3763,(R (R Z5206 u22 22) u26 26)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5391 u26 26),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1209,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R Z4498 u36 36) u100 100)⟩,⟨⟨(R u65 Z415 65),Z5772,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1759 u100 100),Z2825,Z4862⟩,⟨⟨Z626,Z6866,Z626,Z626⟩,(R Z2052 u36 36),(R u128 (R u126 Z3304 126) 128),(R Z5081 u26 26)⟩,⟨⟨(R u82 Z908 82),(R Z7723 u24 24),(R u82 Z908 82),(R u82 Z908 82)⟩,Z2272,Z3828,(R (R (R Z5251 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z5415 u26 26),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,Z1386,Z2649,Z4656⟩,⟨⟨Z479,Z5818,Z479,Z479⟩,Z1894,(R Z2875 u127 127),Z4901⟩,⟨⟨(R Z699 u94 94),Z7031,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u121 Z2115 121),Z3443,Z5144⟩,⟨⟨Z961,Z7841,Z961,Z961⟩,Z2336,Z3882,(R Z5289 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5354 u26 26) u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1056,Z2454,(R (R Z4142 u36 36) u100 100)⟩,⟨⟨(R u71 Z322 71),(R (R Z5673 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1591,Z2681,(R Z4774 u22 22)⟩,⟨⟨Z535,Z6760,Z535,Z535⟩,Z1954,(R u121 Z2955 121),(R (R Z4944 u14 14) u26 26)⟩,⟨⟨Z795,(R (R Z7439 u16 16) u24 24),Z795,Z795⟩,Z2189,Z3712,Z5185⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5375 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1148 7),(R u121 Z2535 121),(R (R (R Z4376 u29 29) u36 36) u100 100)⟩,⟨⟨(R u71 Z362 71),(R (R Z5700 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1703 65),Z2735,(R Z4824 u29 29)⟩,⟨⟨Z583,Z6822,Z583,Z583⟩,(R u71 Z2010 71),(R Z3069 u127 127),(R (R (R Z5000 u14 14) u36 36) u100 100)⟩,⟨⟨(R u82 Z892 82),(R Z7586 u24 24),(R u82 Z892 82),(R u82 Z892 82)⟩,Z2243,Z3780,(R (R (R (R Z5223 u22 22) u29 29) u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5395 u26 26),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1221,(R u82 Z2596 82),Z4532⟩,⟨⟨(R u65 Z428 65),Z5790,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1763,(R u63 Z2840 63),Z4868⟩,⟨⟨Z632,Z6878,Z632,Z632⟩,Z2071,Z3335,(R (R Z5090 u36 36) u100 100)⟩,⟨⟨(R u82 Z912 82),(R Z7731 u24 24),(R u82 Z912 82),(R u82 Z912 82)⟩,(R Z2289 u100 100),Z3854,(R (R (R Z5256 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨Z288,(R (R Z5452 u36 36) u100 100),Z288,Z288⟩,(R (R Z1390 u89 89) u92 92),Z2658,Z4700⟩,⟨⟨Z483,Z5845,Z483,Z483⟩,Z1903,(R (R Z2899 u54 54) u64 64),(R Z4919 u14 14)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z7077 u16 16),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u121 Z2123 121),Z3613,Z5153⟩,⟨⟨Z970,Z7849,Z970,Z970⟩,(R (R Z2345 u110 110) u125 125),(R Z3988 u26 26),(R Z5305 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5319 u26 26),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u82 Z999 82),(R u63 Z2404 63),Z4024⟩,⟨⟨Z293,(R (R Z5660 u36 36) u100 100),Z293,Z293⟩,(R u32 (R u28 Z1401 28) 32),Z2664,(R Z4733 u14 14)⟩,⟨⟨Z491,Z5869,Z491,Z491⟩,Z1920,Z2911,(R (R Z4928 u14 14) u22 22)⟩,⟨⟨(R u71 Z736 71),(R Z7200 u16 16),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2151,Z3645,Z5160⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5359 u26 26) u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1070,(R u128 Z2486 128),(R (R Z4200 u22 22) u29 29)⟩,⟨⟨(R u71 Z328 71),(R (R Z5680 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1605 u127 127),Z2699,(R Z4781 u22 22)⟩,⟨⟨Z546,Z6772,Z546,Z546⟩,(R (R Z1974 u110 110) u118 118),(R u57 Z3020 57),(R (R Z4950 u14 14) u26 26)⟩,⟨⟨(R Z808 u96 96),(R Z7467 u16 16),(R Z808 u96 96),(R Z808 u96 96)⟩,Z2217,Z3737,(R (R (R (R Z5196 u22 22) u26 26) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5380 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1167 71),(R u121 Z2547 121),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u71 Z367 71),Z5743,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1735 u36 36),(R Z2745 u61 61),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨Z594,(R Z6834 u24 24),Z594,Z594⟩,(R u71 Z2019 71),(R (R Z3121 u92 92) u122 122),(R Z5045 u14 14)⟩,⟨⟨(R u82 Z901 82),(R (R Z7701 u24 24) u31 31),(R u82 Z901 82),(R u82 Z901 82)⟩,Z2252,Z3805,(R (R Z5231 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5405 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1232 u96 96),Z2620,Z4624⟩,⟨⟨Z469,Z5797,Z469,Z469⟩,Z1805,Z2857,Z4881⟩,⟨⟨Z647,(R Z6906 u24 24),Z647,Z647⟩,(R Z2081 u100 100),Z3373,(R (R Z5130 u36 36) u100 100)⟩,⟨⟨Z940,Z7810,Z940,Z940⟩,(R Z2294 u100 100),Z3862,(R Z5273 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5330 u26 26) u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u82 Z1009 82),Z2438,(R (R (R Z4074 u14 14) u36 36) u100 100)⟩,⟨⟨Z298,(R (R Z5665 u36 36) u100 100),Z298,Z298⟩,(R u32 (R u28 Z1413 28) 32),Z2668,Z4757⟩,⟨⟨Z519,Z6728,Z519,Z519⟩,Z1924,(R u128 Z2921 128),(R (R Z4934 u14 14) u22 22)⟩,⟨⟨(R u71 Z745 71),Z7287,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2162 u46 46) u58 58),Z3665,Z5176⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5365 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1075,(R u128 Z2499 128),(R (R (R Z4266 u26 26) u36 36) u100 100)⟩,⟨⟨(R u71 Z332 71),(R (R Z5688 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1689 65),Z2707,(R (R (R Z4787 u26 26) u36 36) u100 100)⟩,⟨⟨(R u28 Z560 28),(R Z6791 u16 16),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u7 Z1987 7),(R u63 (R u57 Z3031 57) 63),(R (R Z4970 u14 14) u29 29)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z7482 u16 16),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2236,Z3758,(R (R Z5201 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5387 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),Z2556,(R (R Z4490 u36 36) u100 100)⟩,⟨⟨Z386,Z5761,Z386,Z386⟩,Z1755,(R (R Z2767 u118 118) u125 125),(R (R Z4846 u36 36) u100 100)⟩,⟨⟨(R Z598 u92 92),(R Z6855 u31 31),(R Z598 u92 92),(R Z598 u92 92)⟩,Z2024,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z5076 u26 26) u36 36) u100 100)⟩,⟨⟨(R u82 Z905 82),(R Z7713 u24 24),(R u82 Z905 82),(R u82 Z905 82)⟩,Z2261,Z3824,(R (R (R Z5248 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5410 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1341,Z2643,Z4640⟩,⟨⟨Z476,Z5809,Z476,Z476⟩,Z1871,(R Z2872 u127 127),Z4894⟩,⟨⟨Z680,(R Z6943 u16 16),Z680,Z680⟩,(R u57 Z2089 57),Z3422,(R (R Z5134 u36 36) u100 100)⟩,⟨⟨Z948,Z7817,Z948,Z948⟩,(R (R Z2318 u46 46) u61 61),Z3875,(R Z5283 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5338 u26 26) u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1051,(R Z2451 u127 127),(R Z4108 u14 14)⟩,⟨⟨(R u71 Z319 71),(R (R Z5669 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1497 u94 94) u125 125),Z2675,Z4766⟩,⟨⟨Z525,Z6752,Z525,Z525⟩,Z1937,(R u57 Z2939 57),(R (R Z4941 u14 14) u26 26)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z7435 u16 16) u24 24) u31 31),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2185 u110 110) u122 122),Z3707,Z5181⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5371 u26 26),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R (R Z1126 u94 94) u118 118),(R u57 Z2509 57),(R Z4306 u26 26)⟩,⟨⟨(R u7 Z338 7),(R (R Z5696 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1698 65),(R Z2716 u100 100),(R Z4795 u26 26)⟩,⟨⟨Z576,Z6812,Z576,Z576⟩,(R u7 Z1995 7),(R u121 Z3058 121),(R (R (R Z4993 u14 14) u36 36) u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z7487 u16 16),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2240,Z3775,(R (R Z5208 u22 22) u29 29)⟩⟩,⟨⟨⟨Z181,(R Z5392 u26 26),Z181,Z181⟩,Z1212,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R Z4502 u36 36) u100 100)⟩,⟨⟨(R u65 Z418 65),Z5779,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1760 u100 100),(R u63 Z2827 63),Z4863⟩,⟨⟨Z628,Z6868,Z628,Z628⟩,Z2058,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R Z5084 u26 26)⟩,⟨⟨(R u82 Z909 82),(R Z7727 u24 24),(R u82 Z909 82),(R u82 Z909 82)⟩,Z2278,Z3829,(R (R (R Z5252 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5443 u36 36) u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,Z1387,Z2652,Z4664⟩,⟨⟨Z480,Z5820,Z480,Z480⟩,Z1899,(R Z2876 u127 127),(R (R (R Z4909 u14 14) u36 36) u100 100)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7033,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u121 Z2117 121),Z3498,Z5148⟩,⟨⟨Z964,Z7843,Z964,Z964⟩,Z2339,Z3883,(R Z5290 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5355 u26 26) u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,Z2459,(R (R Z4144 u36 36) u100 100)⟩,⟨⟨(R u71 Z324 71),(R (R Z5674 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R Z1601 u96 96) u127 127),Z2684,(R Z4775 u22 22)⟩,⟨⟨Z538,Z6761,Z538,Z538⟩,Z1957,(R u121 Z2956 121),(R (R Z4945 u14 14) u26 26)⟩,⟨⟨Z797,(R (R Z7440 u16 16) u24 24),Z797,Z797⟩,Z2194,Z3713,Z5188⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5376 u26 26),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u71 Z1158 71),(R u121 Z2538 121),(R Z4400 u29 29)⟩,⟨⟨(R u71 Z363 71),(R (R Z5702 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1704 65),(R (R Z2740 u54 54) u61 61),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z585,Z6823,Z585,Z585⟩,(R u71 Z2012 71),Z3071,(R Z5017 u14 14)⟩,⟨⟨(R u82 Z894 82),(R Z7603 u31 31),(R u82 Z894 82),(R u82 Z894 82)⟩,Z2245,Z3782,(R (R Z5224 u22 22) u29 29)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5397 u26 26),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1224,(R u82 Z2602 82),Z4536⟩,⟨⟨(R u65 Z431 65),Z5791,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1764 u100 100),Z2848,Z4869⟩,⟨⟨Z635,Z6879,Z635,Z635⟩,Z2072,Z3337,(R (R (R Z5103 u29 29) u36 36) u100 100)⟩,⟨⟨(R u82 Z913 82),(R Z7732 u24 24),(R u82 Z913 82),(R u82 Z913 82)⟩,(R Z2290 u100 100),Z3858,(R Z5266 u22 22)⟩⟩,⟨⟨⟨Z289,(R Z5546 u29 29),Z289,Z289⟩,(R (R Z1391 u89 89) u92 92),Z2660,Z4704⟩,⟨⟨Z485,Z5848,Z485,Z485⟩,Z1905,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z4921 u14 14) u22 22) u26 26)⟩,⟨⟨(R u7 Z716 7),Z7171,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2125 121),Z3632,Z5155⟩,⟨⟨(R u28 Z978 28),Z7850,(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4002 u36 36) u100 100),(R Z5308 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5320 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u82 Z1000 82),(R u63 Z2407 63),Z4028⟩,⟨⟨Z294,(R (R Z5661 u36 36) u100 100),Z294,Z294⟩,(R u28 Z1404 28),Z2665,(R (R Z4734 u14 14) u22 22)⟩,⟨⟨Z493,Z6714,Z493,Z493⟩,Z1921,(R u128 Z2912 128),(R (R Z4931 u14 14) u22 22)⟩,⟨⟨(R u71 Z739 71),(R Z7240 u24 24),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z2157 u46 46) u58 58),Z3647,Z5161⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5360 u26 26) u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1072,Z2487,(R (R (R Z4208 u22 22) u36 36) u100 100)⟩,⟨⟨(R u71 Z329 71),(R (R Z5683 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1659,Z2701,(R Z4782 u22 22)⟩,⟨⟨(R u28 Z549 28),Z6773,(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1975 u110 110) u118 118),(R u57 Z3021 57),(R (R (R Z4954 u14 14) u36 36) u100 100)⟩,⟨⟨(R Z809 u96 96),(R Z7471 u16 16),(R Z809 u96 96),(R Z809 u96 96)⟩,Z2221,Z3738,(R (R Z5198 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5382 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1169 71),(R u121 Z2548 121),(R (R Z4478 u36 36) u100 100)⟩,⟨⟨(R u71 Z368 71),Z5753,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1743,Z2758,(R (R Z4843 u36 36) u100 100)⟩,⟨⟨(R Z595 u92 92),(R Z6835 u24 24),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u71 Z2021 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5061 u22 22) u36 36) u100 100)⟩,⟨⟨(R u82 Z902 82),(R (R Z7702 u24 24) u31 31),(R u82 Z902 82),(R u82 Z902 82)⟩,Z2254,Z3806,(R (R Z5232 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5406 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1233 u96 96),Z2623,Z4628⟩,⟨⟨Z470,Z5799,Z470,Z470⟩,(R Z1813 u100 100),Z2858,Z4883⟩,⟨⟨Z649,Z6914,Z649,Z649⟩,(R Z2082 u100 100),Z3375,(R (R Z5131 u36 36) u100 100)⟩,⟨⟨Z942,Z7812,Z942,Z942⟩,Z2295,Z3863,(R Z5275 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5332 u26 26) u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u82 Z1012 82),Z2440,(R (R (R Z4076 u14 14) u36 36) u100 100)⟩,⟨⟨(R u7 Z314 7),(R (R Z5666 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1487,Z2670,Z4762⟩,⟨⟨Z520,Z6744,Z520,Z520⟩,Z1925,(R u128 Z2922 128),(R (R Z4935 u14 14) u22 22)⟩,⟨⟨(R u71 Z746 71),Z7288,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2171,Z3668,Z5178⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5366 u26 26),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u82 Z1103 82),(R u128 Z2500 128),(R (R (R Z4268 u26 26) u36 36) u100 100)⟩,⟨⟨(R u71 Z333 71),(R (R Z5691 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1692 65),(R Z2713 u100 100),(R Z4788 u26 26)⟩,⟨⟨(R u28 Z566 28),(R Z6807 u24 24),(R u28 Z566 28),(R u28 Z566 28)⟩,(R u7 Z1990 7),(R u121 Z3046 121),(R (R Z4973 u14 14) u29 29)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z7483 u16 16),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z2237,Z3759,(R (R Z5204 u22 22) u26 26)⟩⟩,⟨⟨⟨Z162,(R Z5388 u26 26),Z162,Z162⟩,(R u71 Z1175 71),Z2560,(R (R Z4494 u36 36) u100 100)⟩,⟨⟨(R u1 Z389 1),Z5766,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1756,(R (R Z2769 u118 118) u125 125),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨Z599,Z6859,Z599,Z599⟩,Z2030,(R u128 (R u126 Z3301 126) 128),(R Z5078 u26 26)⟩,⟨⟨(R u82 Z906 82),(R Z7714 u24 24),(R u82 Z906 82),(R u82 Z906 82)⟩,Z2269,Z3826,(R (R (R Z5249 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5412 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u28 Z1349 28),Z2646,Z4644⟩,⟨⟨Z477,Z5812,Z477,Z477⟩,Z1879,(R Z2873 u127 127),Z4896⟩,⟨⟨Z683,Z6968,Z683,Z683⟩,(R u57 Z2095 57),Z3427,(R (R Z5135 u36 36) u100 100)⟩,⟨⟨Z952,Z7827,Z952,Z952⟩,(R (R Z2319 u46 46) u61 61),Z3880,(R Z5286 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5352 u26 26) u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,(R Z2452 u127 127),(R Z4112 u14 14)⟩,⟨⟨(R u71 Z320 71),(R (R Z5670 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2677,(R (R Z4770 u22 22) u29 29)⟩,⟨⟨Z529,Z6756,Z529,Z529⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z2940 57),(R (R Z4942 u14 14) u26 26)⟩,⟨⟨Z785,(R (R Z7436 u16 16) u24 24),Z785,Z785⟩,(R (R Z2187 u110 110) u122 122),Z3708,Z5183⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5373 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u57 Z2512 57),(R Z4308 u26 26)⟩,⟨⟨(R u7 Z341 7),(R (R Z5698 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1700 65),(R Z2717 u100 100),(R Z4797 u26 26)⟩,⟨⟨Z579,Z6815,Z579,Z579⟩,(R u7 Z1996 7),(R u121 Z3059 121),(R (R (R Z4995 u14 14) u36 36) u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z7581 u24 24),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2241,Z3776,(R (R (R Z5210 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨Z184,(R Z5393 u26 26),Z184,Z184⟩,Z1215,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R Z4506 u36 36) u100 100)⟩,⟨⟨(R u65 Z422 65),Z5781,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1761 u100 100),(R u63 Z2830 63),Z4864⟩,⟨⟨Z629,Z6869,Z629,Z629⟩,Z2059,Z3318,(R Z5085 u26 26)⟩,⟨⟨(R u82 Z910 82),(R Z7728 u24 24),(R u82 Z910 82),(R u82 Z910 82)⟩,Z2281,Z3830,(R (R (R Z5254 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨Z286,(R (R Z5445 u36 36) u100 100),Z286,Z286⟩,(R (R Z1388 u89 89) u92 92),Z2655,Z4680⟩,⟨⟨Z481,Z5821,Z481,Z481⟩,Z1900,(R Z2877 u127 127),(R Z4915 u14 14)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z7038 u16 16),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u121 Z2119 121),Z3501,Z5150⟩,⟨⟨Z966,Z7847,Z966,Z966⟩,(R (R Z2342 u110 110) u125 125),Z3884,(R Z5296 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5356 u26 26) u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1060,(R (R (R Z2477 u16 16) u46 46) u64 64),Z4156⟩,⟨⟨(R u71 Z325 71),(R (R Z5676 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1602 u96 96) u127 127),Z2693,(R Z4776 u22 22)⟩,⟨⟨Z540,Z6762,Z540,Z540⟩,Z1963,(R u121 Z2961 121),(R (R Z4947 u14 14) u26 26)⟩,⟨⟨Z799,(R (R Z7443 u16 16) u24 24),Z799,Z799⟩,Z2198,Z3722,Z5190⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5377 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1161 71),(R u121 Z2541 121),(R Z4412 u29 29)⟩,⟨⟨(R u71 Z364 71),(R (R Z5703 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1706,(R (R Z2741 u54 54) u61 61),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨Z587,Z6826,Z587,Z587⟩,(R u71 Z2013 71),(R (R Z3092 u58 58) u64 64),(R Z5019 u14 14)⟩,⟨⟨(R u82 Z895 82),Z7627,(R u82 Z895 82),(R u82 Z895 82)⟩,Z2246,Z3786,(R (R Z5225 u22 22) u29 29)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5399 u26 26),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1227,(R (R Z2607 u118 118) u122 122),Z4544⟩,⟨⟨(R Z436 u89 89),Z5793,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1788 u36 36),Z2852,Z4871⟩,⟨⟨Z641,Z6880,Z641,Z641⟩,(R Z2077 u100 100),Z3351,(R (R Z5127 u36 36) u100 100)⟩,⟨⟨(R u82 Z914 82),(R Z7791 u31 31),(R u82 Z914 82),(R u82 Z914 82)⟩,Z2291,Z3859,(R Z5268 u22 22)⟩⟩,⟨⟨⟨Z290,(R Z5582 u29 29),Z290,Z290⟩,(R Z1393 u89 89),Z2661,Z4712⟩,⟨⟨Z486,Z5854,Z486,Z486⟩,Z1911,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R Z4922 u14 14) u22 22)⟩,⟨⟨(R u7 Z720 7),(R (R Z7191 u16 16) u24 24),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2126 121),Z3633,Z5157⟩,⟨(R u28 Z979 28),(R Z2347 u125 125),Z4008,(R Z5310 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18739 ok18739)
