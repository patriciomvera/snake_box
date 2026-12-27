import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 7231799291609604079624) (lf 57349)) (node (lf 1008894837821505680) (lf 119856096477274) (lf 7969876236634862157862) (lf 1008894837821505680)) (node (lf 125907571876035) (lf 1053958868151468072) (lf 125907571876035) (lf 125907571876035)) (node (lf 23891583044) (lf 9371981937213971415130) (lf 23891583044) (lf 23891583044))) (node (node (lf 900799099506311300) (lf 3539301) (lf 666609716973174796) (lf 900799099506311300)) (node (lf 102816082649251) (lf 15704342568) (lf 107758448410692) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 7527109351664846848054) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574767) (lf 1130488178260787212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731940489) (lf 14362402902) (lf 7969714097152671875092) (lf 9731940489)) (node (lf 3691421747) (lf 117661166649416) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 963872582355566650) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 1130511268944838682) (lf 16712130743) (lf 16712130743))) (node (node (lf 87421711769747) (lf 100064887177270) (lf 6789122479731647971354) (lf 87421711769747)) (node (lf 105565532897460) (lf 810733702350274588) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558295504352788506) (lf 1008916275210747976) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 1103489673193881656) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204357) (lf 3260743) (lf 747672310303211528) (lf 1204357)) (node (lf 12148121763) (lf 1053967664244621323) (lf 882798990822244394) (lf 12148121763)) (node (lf 56630151028807) (lf 6863008545114027376684) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847527) (lf 1117015860944175200) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 3342703) (lf 7969687071156861091852) (lf 42334217805837)) (node (lf 15906218155) (lf 116560312827956) (lf 15906218155) (lf 15906218155)) (node (lf 1695823) (lf 864791191529979958) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 137998105296908) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 1106032) (lf 7969876226739257507860) (lf 10403111059)) (node (lf 1387139475112869908) (lf 136353133035596) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775721031) (lf 1116994970223247418) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056411) (lf 134700912394272) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 105560632983563) (lf 828747000140202010) (lf 18143888187405)) (node (lf 1126002723126591642) (lf 8265096193911231774748) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 1035940071998275660) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 16845094974) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 882780298319216648) (lf 1409359877)) (node (lf 56628540153895) (lf 136347495825419) (lf 972874282844225584) (lf 56628540153895)) (node (lf 44535120437257) (lf 1116987273641852972) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1103463281693196296) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 3219847) (lf 765688907835981836) (lf 385041)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 981884781841825846) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056437) (lf 137998641905684) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670533) (lf 1116978477548142603) (lf 7969714098252183502870) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 14362214486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 9371900858127027437632) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114808558) (lf 1130511269750145062) (lf 17114808558) (lf 17114808558))) (node (node (lf 990879889489035404) (lf 1053952273296474184) (lf 972865486348337184) (lf 990879889489035404)) (node (lf 35738356162593) (lf 94565516541992) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 1053958868554301524) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 138002265931850) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3440987) (lf 74773099577352) (lf 73735)) (node (lf 1333096278779019272) (lf 128653330300956) (lf 101161378644024) (lf 1333096278779019272)) (node (lf 99740291179273090748661770) (lf 8043744285419708792884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444022773874507946) (lf 1103489669972656136) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1695879) (lf 12080734260) (lf 8781623033578455236620) (lf 1695879)) (node (lf 62125695672361) (lf 136351925076026) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 7379562422871689527354) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 1130504671606538262) (lf 2007269) (lf 2007269))) (node (node (lf 118209782145171) (lf 1026915279751708683) (lf 972859988790198294) (lf 118209782145171)) (node (lf 31339772813353) (lf 15301738596) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043081) (lf 1035933474928508992) (lf 136903762043081) (lf 136903762043081)) (node (lf 3318163) (lf 138000118448170) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1008922871206674443) (lf 7969786164642314584102) (lf 1318945)) (node (lf 6644359235) (lf 1144016568389681192) (lf 6644359235) (lf 6644359235)) (node (lf 6913024067) (lf 1035945569556414550) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 630578719991365640) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3244351) (lf 675614717204676616) (lf 548869)) (node (lf 1008911880453062800) (lf 1144034161180262490) (lf 1071947978161831974) (lf 1008911880453062800)) (node (lf 125907840344261) (lf 1144031961552699432) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941733) (lf 1117012562409291866) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 3457383) (lf 675616914617319436) (lf 1138699)) (node (lf 8633913991695816810634) (lf 100067101294636) (lf 1071967769371164742) (lf 8633913991695816810634)) (node (lf 130305886871749) (lf 8412553067204515938358) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 1103475376589717516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456905) (lf 14630871130) (lf 747678907372978196) (lf 11879456905)) (node (lf 12282405043) (lf 126457259802696) (lf 12282405043) (lf 12282405043)) (node (lf 121510330785989) (lf 8634058113476532584506) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 137999044706330) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407060603027) (lf 900822189384204346) (lf 720660608143589402) (lf 120407060603027)) (node (lf 136352328261812) (lf 7896026204447548293148) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126020867820175514) (lf 1035937872975020104) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326223) (lf 138001057972280) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3162443) (lf 765686708812726280) (lf 1204359)) (node (lf 15369412781) (lf 1117018059967332363) (lf 828759093828583472) (lf 15369412781)) (node (lf 98531217785703672605851654) (lf 7084387488397454164012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 1144039658134306916) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017453136398098442) (lf 3424627) (lf 7231844329804901122060) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 125356405981236) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 918834387058524214) (lf 7449747535) (lf 7449747535)) (node (lf 7584211025) (lf 1130488178797658132) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161240211) (lf 16644104312) (lf 909808493958610964) (lf 14161240211)) (node (lf 12416622771) (lf 123159530176596) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215151174) (lf 8043681241621995257920) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 137999447359520) (lf 2007277) (lf 2007277))) (node (node (lf 1279039888305586188) (lf 1144019866924613643) (lf 84667764621338) (lf 1279039888305586188)) (node (lf 34638576148527) (lf 1008892085954936860) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701911) (lf 1144026463994773580) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 134703328395332) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 882780298453483528) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 139647305891952) (lf 101161378496568) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 7379562419573154644020) (lf 14564270277) (lf 14564270277)) (node (lf 1630363545428901930) (lf 1103469878763061256) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 9060024331) (lf 792710506539778060) (lf 647199)) (node (lf 16040468655) (lf 12214730806) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 9150593966940080570422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 1130514567077117972) (lf 2056439) (lf 2056439))) (node (node (lf 954848892909928580) (lf 112159514787880) (lf 747680006213517334) (lf 954848892909928580)) (node (lf 101717107859607) (lf 128657491050586) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 8634058116775067467840) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040449) (lf 1130514568285077542) (lf 1040449) (lf 1040449))) (node (node (lf 4228128799) (lf 981896874993221643) (lf 87966299504672) (lf 4228128799)) (node (lf 4362477601) (lf 837769590141796392) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 1144030862041284692) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457321) (lf 134706147213392) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122439) (lf 3162463) (lf 5682263784414951669772) (lf 1122439)) (node (lf 58827831877675) (lf 11543085096) (lf 1071957873766678584) (lf 58827831877675)) (node (lf 129207314784459) (lf 9371927873127721943092) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 1103492968507588616) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581133446) (lf 12482723851) (lf 6789095454835348815892) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 116561118134336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134419) (lf 8412580091001303466042) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 134700241305622) (lf 8523817079) (lf 8523817079))) (node (node (lf 963870385950048390) (lf 1116987273641295883) (lf 882787995705966614) (lf 963870385950048390)) (node (lf 66524279136297) (lf 15435956326) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930377) (lf 9371999937318829768768) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 138000520953904) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 7453313359374526644262) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 105560632983592) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 9150639020528540401750) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 5903624711100845686792) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 6789122469836043321352) (lf 286731)) (node (lf 1400995) (lf 1053965465221333003) (lf 1071947978161913894) (lf 1400995)) (node (lf 125908377247941) (lf 125351842578472) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365639) (lf 9150612004428334268512) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 614411) (lf 3441003) (lf 675616916227932172) (lf 614411)) (node (lf 26941055131661) (lf 126455380754476) (lf 118753564753990) (lf 26941055131661)) (node (lf 121509793800333) (lf 9150422830154240180278) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485287) (lf 1103483073171226636) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812111379) (lf 15301927012) (lf 7231952420594004721684) (lf 1812111379)) (node (lf 12550856883) (lf 139651399532616) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 9150593969139103825978) (lf 119311307415701) (lf 119311307415701)) (node (lf 8120901689) (lf 1103473178908606496) (lf 8120901689) (lf 8120901689))) (node (node (lf 8043492070650799079562) (lf 1053944576715079738) (lf 747682205907861530) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 819740901605031964) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 1117002666804641864) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 1130534360702631992) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3342667) (lf 7969786148149640167432) (lf 1335435)) (node (lf 125356406571170) (lf 1117019159478976523) (lf 7969876242132420296752) (lf 125356406571170)) (node (lf 1646665) (lf 8486367059599694495788) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 1117019159479058534) (lf 16711999689) (lf 16711999689))) (node (node (lf 112710479093893) (lf 3252619) (lf 6272640659568023879692) (lf 112710479093893)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 9150539923744552026166) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 1130494775867523092) (lf 974947) (lf 974947))) (node (node (lf 10182836931262867980292) (lf 17046683659) (lf 8781623037976501747732) (lf 10182836931262867980292)) (node (lf 1098979476296319124) (lf 14227996756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118761685926038) (lf 8265060184905422045248) (lf 118761685926038) (lf 118761685926038)) (node (lf 2089087) (lf 1103475378334548006) (lf 2089087) (lf 2089087))) (node (node (lf 86322065875085) (lf 954873081494143048) (lf 747685503771656224) (lf 86322065875085)) (node (lf 69823216672815) (lf 8634112140179386712092) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 981901274516242516) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 1103512763743715396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 882780300064096264) (lf 13221568645)) (node (lf 1035927981061849222) (lf 100066027552796) (lf 882806688343162936) (lf 1035927981061849222)) (node (lf 118760746287240) (lf 864790092018352180) (lf 118760746287240) (lf 118760746287240)) (node (lf 130307900137643) (lf 1103475376321282056) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302673) (lf 10469212171) (lf 76970512072716) (lf 1302673)) (node (lf 1450033) (lf 112162668904506) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1035927977370370102) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 137998642167828) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519248516) (lf 9060614184) (lf 7453250300183650320406) (lf 954862087519248516)) (node (lf 828762948696850582) (lf 125359358771296) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691792317210438565960) (lf 8412724209487914467392) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 925793) (lf 1130534359494672422) (lf 925793) (lf 925793))) (node (node (lf 6375596059) (lf 1053954470104891403) (lf 1071944679627030560) (lf 6375596059)) (node (lf 12953452704) (lf 981884780365135912) (lf 12953452704) (lf 12953452704)) (node (lf 123709823844512) (lf 981902374027870294) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244331) (lf 138004682096734) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 6493920523659648335884) (lf 40134925950981)) (node (lf 90068884478223274941366282) (lf 12885426216) (lf 118753161953342) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 9371972909123995729972) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 1130522262853320712) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 12886040640) (lf 693635711844433940) (lf 3288473613)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 9371810782835944980538) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 137998776385558) (lf 8523800679) (lf 8523800679))) (node (node (lf 50029725442067) (lf 98963563118603) (lf 972859988790263830) (lf 50029725442067)) (node (lf 66524816023593) (lf 136355146301546) (lf 66524816023593) (lf 66524816023593)) (node (lf 1117015867454570696) (lf 9150503904843137646664) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326217) (lf 1103492971191943216) (lf 3326217) (lf 3326217))) (node (node (lf 106113677910173) (lf 1035945568885194763) (lf 8781478932684030279718) (lf 106113677910173)) (node (lf 42336097181763) (lf 954873077803057192) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 9372062999808240975958) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 666607516339306504) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 7969714090555602108424) (lf 548899)) (node (lf 12013854883) (lf 123154631360608) (lf 828755795293700138) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 128650377510952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219110) (lf 9371981940512506298464) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1663115) (lf 3162479) (lf 693631312589963276) (lf 1663115)) (node (lf 164929965760524) (lf 100067638165556) (lf 118753564754000) (lf 164929965760524)) (node (lf 1062962225558880396) (lf 7822284278442500816950) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773452495) (lf 137998105100300) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 15436177510) (lf 828743701605318676) (lf 10134659219)) (node (lf 12550824083) (lf 125358016593996) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 1035930176393625658) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16711884985) (lf 1103483074513403936) (lf 16711884985) (lf 16711884985))) (node (node (lf 1286173) (lf 1144016569262653498) (lf 765696603209416730) (lf 1286173)) (node (lf 102816351084699) (lf 8043645193033766928412) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 9150548943038434689100) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 16844898366) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3539277) (lf 828737103596027912) (lf 1597603)) (node (lf 125356406571140) (lf 128652189499498) (lf 909823888060923952) (lf 125356406571140)) (node (lf 48933703852103) (lf 9371909854331165917228) (lf 48933703852103) (lf 48933703852103)) (node (lf 15436906696) (lf 1144042956669190250) (lf 15436906696) (lf 15436906696))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 747674510265991180) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 15973605578) (lf 963870383332311094) (lf 15973605578) (lf 15973605578)) (node (lf 811059) (lf 1130500273425743892) (lf 811059) (lf 811059))) (node (node (lf 99516339626131) (lf 954848888546885643) (lf 6493947550754970746902) (lf 99516339626131)) (node (lf 31339772698647) (lf 123159664394326) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254360342678) (lf 8043735284817523802176) (lf 135254360342678) (lf 135254360342678)) (node (lf 69826438225983) (lf 1103483074916057126) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 720662262378037388) (lf 1008916274136809483) (lf 828750297064472608) (lf 720662262378037388)) (node (lf 96114251522628260181950494) (lf 9371999917527620468764) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424664121374) (lf 9371954912317672259668) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 16844980294) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3227993) (lf 74773099495432) (lf 1220741)) (node (lf 26940786663433) (lf 119857237147676) (lf 1071957873766481976) (lf 26940786663433)) (node (lf 58829979623499) (lf 900818889037381684) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498250) (lf 1103483072902791176) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1433739) (lf 1138728) (lf 972854491232124940) (lf 1433739)) (node (lf 62125695688745) (lf 123157785346106) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107586627) (lf 9150639002936354357302) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 1130494776001740822) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 900814488306286603) (lf 828744800177422358) (lf 10256777031044682629126)) (node (lf 1107986675685179542) (lf 136354475212896) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441764553) (lf 1026926275673751616) (lf 119311441764553) (lf 119311441764553)) (node (lf 3187075) (lf 138000118300714) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 1117004867103031372) (lf 7453250308979743342630) (lf 10805829787)) (node (lf 4765294659) (lf 1116992771199516712) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8634085150467459645526) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 6789032397843495747592) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 666609715362562060) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 14362001448) (lf 107757508804676) (lf 129204361732267)) (node (lf 44535388921925) (lf 1144013269855240244) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 1130534357481406472) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957257) (lf 13691347020) (lf 720657308400746516) (lf 5435957257)) (node (lf 97318457409680) (lf 136352327729216) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531272257522516036) (lf 918836586081779770) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 1130496975293464602) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 864791188308672523) (lf 82469680971798) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 139654620758136) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 9150548940839411433544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 138000521216048) (lf 3260685) (lf 3260685))) (node (node (lf 123705863938193) (lf 1144031962425442390) (lf 91265773846566) (lf 123705863938193)) (node (lf 55531042086981) (lf 112157702848552) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 9371954915616207143002) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277113) (lf 6124994647185017716744) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 675614715594063880) (lf 90117)) (node (lf 1008911880453079196) (lf 1117012562409111563) (lf 882796792738512934) (lf 1008911880453079196)) (node (lf 117111747289283) (lf 116555749425192) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789637) (lf 1053962167089184858) (lf 15369789637) (lf 15369789637))) (node (node (lf 109960357789828) (lf 3359079) (lf 8781316788803793485836) (lf 109960357789828)) (node (lf 129205167022243) (lf 917544) (lf 972885277960503364) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 7896044233139708969014) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324327) (lf 1130491476795719692) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805715085) (lf 14362001419) (lf 6789149498030877360148) (lf 10805715085)) (node (lf 3959857203) (lf 119860189937736) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237843) (lf 9371909862027747311674) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114783975) (lf 134700509741082) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008792731) (lf 1116992771199516683) (lf 720660606935629850) (lf 102815008792731)) (node (lf 1116998273120780468) (lf 9371756723147742019612) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 120410684874907) (lf 9150593976835685220424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 134702523007032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335429) (lf 3293511) (lf 7969741112153366380552) (lf 1335429)) (node (lf 15369347235) (lf 1053967666459263076) (lf 93463857643562) (lf 15369347235)) (node (lf 56630687899719) (lf 7084369473998944649260) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 1144037459111051360) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 6125039685380314759180) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 117659824472116) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 9150449851752004452406) (lf 5436465227) (lf 5436465227)) (node (lf 1144045712696787118) (lf 1103512759985618956) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12013723795) (lf 917515) (lf 81369229738004) (lf 12013723795)) (node (lf 1387139475112869908) (lf 139651667968076) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 1144016568390123578) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 137999447277600) (lf 2056379) (lf 2056379))) (node (node (lf 1279039888305635348) (lf 1116998269764829248) (lf 84668704079898) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 8486457122796149047324) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 1053954470507790412) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244315) (lf 138004682096702) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 74771488817160) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 136348770959472) (lf 101159767883832) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 8043600170231632674868) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 1130484879457419272) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 3416479) (lf 792710504929165324) (lf 647185)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 9150566945342316298294) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 1103489670777962516) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 1116978478823964700) (lf 6494001593950499291158) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 136353804124246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 8043744292016778559552) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040505) (lf 134701315047462) (lf 1040505) (lf 1040505))) (node (node (lf 1302559) (lf 1117002666804314123) (lf 87967238963232) (lf 1302559)) (node (lf 4362592305) (lf 1116987273641295912) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018337) (lf 9150639019429028773972) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 138002266046538) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3473755) (lf 1071931485487497224) (lf 188423)) (node (lf 1333096279248805896) (lf 10469900316) (lf 1071957873766563896) (lf 1333096279248805896)) (node (lf 99740291233317385788735498) (lf 8265105214304626065460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 1130511267736879112) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 12214919222) (lf 5682272796012252938260) (lf 1433759)) (node (lf 62126769446957) (lf 139650460008506) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 7896071256936496496698) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 137998776123414) (lf 2007253) (lf 2007253))) (node (node (lf 118209782210711) (lf 1053936877918584843) (lf 82469680824342) (lf 118209782210711)) (node (lf 66524279136309) (lf 136354743648356) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622493385) (lf 9150620994035402981440) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 138000118562858) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749213) (lf 1053958868151468043) (lf 828753595062485030) (lf 35736342749213)) (node (lf 13624713411) (lf 900825483422728232) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 9150621006130030886998) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 7969624018563054534664) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155655) (lf 3277119) (lf 5903651732698609958920) (lf 155655)) (node (lf 1335331) (lf 1144034161448697946) (lf 909818390502785062) (lf 1335331)) (node (lf 125908377215173) (lf 119854284357672) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876165) (lf 1144034160576168026) (lf 1876165) (lf 1876165))) (node (node (lf 106507) (lf 3539303) (lf 7453160222693544607756) (lf 106507)) (node (lf 8633913990596238000266) (lf 109962706092076) (lf 118753162035270) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 8486340043499488362550) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567638062) (lf 1130496974353940492) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879587985) (lf 15033491552) (lf 7969741118750436147220) (lf 11879587985)) (node (lf 12550840499) (lf 128656283091016) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 981886980865081402) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 1130522264061280282) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073885339) (lf 981886982408585274) (lf 7969714100451206758426) (lf 120409073885339)) (node (lf 1531963) (lf 8264961085922410414108) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 9371981927318366765128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 1103500668310323256) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3195211) (lf 7969759126551875895304) (lf 1335431)) (node (lf 15369347205) (lf 1144039658134208523) (lf 7969822198936891752496) (lf 15369347205)) (node (lf 98531217821732469624815622) (lf 7527109346167288709164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846502) (lf 9372063007504822370404) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017453136196747268) (lf 3473779) (lf 720652910891106316) (lf 81000834017453136196747268)) (node (lf 15906218125) (lf 126455917625396) (lf 15906218125) (lf 15906218125)) (node (lf 5302214727) (lf 9150503894947532996662) (lf 5302214727) (lf 5302214727)) (node (lf 7584210993) (lf 1103469879568367636) (lf 7584210993) (lf 7584210993))) (node (node (lf 7748434236364146507923) (lf 16643981323) (lf 972858889278717972) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 125358553464916) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 8633977051981774651456) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007261) (lf 134700912590880) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397525) (lf 918844280247222283) (lf 1071941381092147226) (lf 88521223397525)) (node (lf 69823216705591) (lf 9150593952646429409308) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001951) (lf 963886876006727764) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 138001863278660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 7453367386077380771848) (lf 9463472261)) (node (lf 127005875298467) (lf 1144050653250650123) (lf 882806686732550200) (lf 127005875298467)) (node (lf 119310502109321) (lf 7822284277342989189172) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630361895557480490) (lf 1130491476527284232) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81605370723245044590002182) (lf 100064618266635) (lf 828739301948194828) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 9371954895824997842998) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 134700107169812) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248530) (lf 117656804573224) (lf 747680006884605974) (lf 954862087519248530)) (node (lf 135802102669479) (lf 14630649946) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 981890279399964736) (lf 66526963769429) (lf 66526963769429)) (node (lf 991345) (lf 134701315129382) (lf 991345) (lf 991345))) (node (node (lf 6375612447) (lf 981896878281670732) (lf 7969903254934091546656) (lf 6375612447)) (node (lf 106115288670369) (lf 864791188308672552) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510223393) (lf 9372062998708729348180) (lf 6510223393) (lf 6510223393)) (node (lf 3522857) (lf 138004682096720) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1237127) (lf 3211615) (lf 5903624713299868942348) (lf 1237127)) (node (lf 58827831894059) (lf 12080021544) (lf 107756837699646) (lf 58827831894059)) (node (lf 129207314768067) (lf 1008905280094470196) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 1130514566271811592) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 12483387450) (lf 693635710636474388) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 117660629778496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 8486367067296275890234) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 137998776188950) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870386419851398) (lf 1116987274916986924) (lf 7969876227838769135638) (lf 963870386419851398)) (node (lf 35737953542185) (lf 136354877866086) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008925627905638600) (lf 1116998268758130752) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227913) (lf 1103489672657010736) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972919820304) (lf 981902375571374166) (lf 828753596270444582) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 1116998268757737512) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 9371999949413457674326) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 6124985639985762959368) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 7231844327605877866504) (lf 548875)) (node (lf 1466531) (lf 123152819290119) (lf 972868785286086694) (lf 1466531)) (node (lf 117111747289221) (lf 1144039658134208552) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780423) (lf 9371972933313251541088) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155211) (lf 3457387) (lf 6125012663782550487052) (lf 1155211)) (node (lf 164929965760554) (lf 11543642156) (lf 130849266450502) (lf 164929965760554)) (node (lf 130305886822541) (lf 9371783759039157452854) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411994831) (lf 134699570151436) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 15301640203) (lf 828743699994705940) (lf 1812127763)) (node (lf 12282388643) (lf 116561923440716) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 9371954898024021098554) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264353848) (lf 1130494776672829472) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 8043618172539944263818) (lf 102262098051083) (lf 7969741122048971030554) (lf 8043618172539944263818)) (node (lf 1414164371814629418) (lf 9371765730346996776988) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 1144024264971518024) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 134703328297022) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3440973) (lf 828737102388068360) (lf 1597579)) (node (lf 125355869618308) (lf 1117019160754192486) (lf 882802290296651824) (lf 125355869618308)) (node (lf 44535120453701) (lf 9150449846254446313516) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983305) (lf 1144040757645934694) (lf 16711983305) (lf 16711983305))) (node (node (lf 112711552966797) (lf 3375481) (lf 6789149493632830849036) (lf 112711552966797)) (node (lf 3288719399) (lf 139650057355316) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8043744286519220420662) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1103475377126588436) (lf 974931) (lf 974931))) (node (node (lf 10182981046450943836164) (lf 85771235426332) (lf 5903651740395191353366) (lf 10182981046450943836164)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 918839884616663104) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523735135) (lf 1130496976098770982) (lf 8523735135) (lf 8523735135))) (node (node (lf 121506572230805) (lf 963880280480464968) (lf 765699902281170976) (lf 121506572230805)) (node (lf 96111964126363120197550110) (lf 1035913683719208988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451407) (lf 9150566961834990714964) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 1130534361507938372) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 8781532959386884407304) (lf 10000375941)) (node (lf 1035927981531652230) (lf 109961632350236) (lf 101160439038008) (lf 1035927981531652230)) (node (lf 1663051) (lf 9150449850652492824628) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 1130496974085505032) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 10470121500) (lf 882782497476739084) (lf 1433745)) (node (lf 26941189365801) (lf 116560715481146) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 9150620988537844842550) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 9329049640) (lf 792716002487304214) (lf 1237015)) (node (lf 1107986675685277862) (lf 126458870415456) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691900407449987498056) (lf 1008911877164236864) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 925761) (lf 1103478677137915946) (lf 925761) (lf 925761))) (node (node (lf 4228112407) (lf 112157702848523) (lf 972865486751203360) (lf 4228112407)) (node (lf 106115221553312) (lf 1008906378532012072) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101296800) (lf 9150566962934502342742) (lf 15101296800) (lf 15101296800)) (node (lf 3309867) (lf 5460866824533992112136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3342687) (lf 6789068428839538032652) (lf 40134926016521)) (node (lf 90068884532267570048622602) (lf 13422362664) (lf 118753162035262) (lf 90068884532267570048622602)) (node (lf 8634058123378647646346) (lf 1053941276368257076) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 134699301978120) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 13422878792) (lf 7969687075554907602964) (lf 5435957261)) (node (lf 106114751766673) (lf 126456722931776) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369477) (lf 8043681238323460374586) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 1130534358420930582) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 98965375549492) (lf 909809593470238742) (lf 50031738724379)) (node (lf 11511056563710617616424) (lf 139653681234026) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1117015867454554312) (lf 8043744296414825070664) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 1130514568956166192) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954589) (lf 1053959969877868630) (lf 91264163233830) (lf 123705863954589)) (node (lf 46734412161093) (lf 1026930672914726952) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 8634085152666482901082) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 666607517010395144) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 6789149491433807593480) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1117015861950873696) (lf 828755796233224234) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 1144042956669141032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400238163494748198) (lf 1053965465624068192) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155085) (lf 3244399) (lf 7231817308207136849932) (lf 1155085)) (node (lf 11879686315) (lf 105565196386356) (lf 11879686315) (lf 11879686315)) (node (lf 1062970472097464460) (lf 8043645207327418089526) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452463) (lf 1130514566540247052) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 15704580202) (lf 972858889278570516) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 126457528238156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 9371981919621785370682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 134700912328736) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888236565) (lf 900825483422728203) (lf 792718201510559770) (lf 18143888236565)) (node (lf 137451504287914) (lf 9371810766343270563868) (lf 137451504287914) (lf 137451504287914)) (node (lf 15101304989) (lf 9150566957436944203852) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 138002265882686) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7969822176946659196936) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1117021358502264843) (lf 972874282441506864) (lf 1368103)) (node (lf 44535120453641) (lf 1008900882047959084) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878750920) (lf 1144050653250650224) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 7527046286980976582794) (lf 3473785) (lf 6789167508031340363788) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 9150548930943806783542) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 1103483073708097556) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 981870490002604060) (lf 693636810148102166) (lf 117108525670547)) (node (lf 34638307680295) (lf 125358687682646) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 8634031095177303195712) (lf 1777753) (lf 1777753)) (node (lf 140204511772910) (lf 1130504672680280102) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 990879889489084564) (lf 1026930672914726923) (lf 828750297735561248) (lf 990879889489084564)) (node (lf 1581121) (lf 1116978477548830748) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 1026937270790029396) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326241) (lf 16845094982) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 1071931485487415304) (lf 13221666949)) (node (lf 31338833174537) (lf 123155772080156) (lf 909828285167910968) (lf 31338833174537)) (node (lf 58829979639883) (lf 918833287546896436) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498218) (lf 1130504670667014152) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695883) (lf 11543863340) (lf 972854491232206860) (lf 1695883)) (node (lf 62126769446959) (lf 126456320278586) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 1116992771199991862) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 1130496975025029142) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044239291965446) (lf 900814492802809900) (lf 7969822184643240591382) (lf 10256777044239291965446)) (node (lf 1107986125593821334) (lf 139653010145376) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043093) (lf 9150611986836148224064) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195139) (lf 1130511270018580522) (lf 3195139) (lf 3195139))) (node (node (lf 10805829783) (lf 1144026463994478603) (lf 765703201487142950) (lf 10805829783)) (node (lf 5033730115) (lf 864793387331960872) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1008923971792142422) (lf 6913040483) (lf 6913040483)) (node (lf 3506477) (lf 7231754255613330292744) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152083120300038) (lf 3424613) (lf 7453151215494289850380) (lf 9740205152083120300038)) (node (lf 102815948431523) (lf 15033172008) (lf 972885277557702724) (lf 102815948431523)) (node (lf 44535388921869) (lf 9372062981116543303732) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897103) (lf 1103463281961631756) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288604689) (lf 14228185172) (lf 7231844334202947633172) (lf 3288604689)) (node (lf 105564995960976) (lf 139650862661696) (lf 105564995960976) (lf 105564995960976)) (node (lf 1531272257522515988) (lf 9371864826031473524794) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114800375) (lf 1130500273828397082) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590831888008332066826) (lf 918834388870463542) (lf 972859989193064470) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 1008892084880736284) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275530) (lf 9371909869724328706120) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 1130534360165761072) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454621) (lf 1035947767908483083) (lf 1071947978161766438) (lf 123708011454621)) (node (lf 97926090784102505085681668) (lf 963886874261880872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 23891583074) (lf 1026940569324912730) (lf 23891583074) (lf 23891583074)) (node (lf 3359035) (lf 6493929528659879837704) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 675614716265152520) (lf 155653)) (node (lf 8265006124671624773776) (lf 1117012563684425818) (lf 91264834388006) (lf 8265006124671624773776)) (node (lf 125908377182403) (lf 1117009263874179112) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 9150639022727563657306) (lf 1876195) (lf 1876195))) (node (node (lf 109960827576454) (lf 3408231) (lf 5682272791614206427148) (lf 109960827576454)) (node (lf 6862972516324592599178) (lf 16643981352) (lf 111056043720774) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 8043618185729653817398) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833871) (lf 1103473177566429196) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456909) (lf 14362435670) (lf 7231871355800711905300) (lf 11879456909)) (node (lf 3557187619) (lf 123158724870216) (lf 3557187619) (lf 3557187619)) (node (lf 119311307530437) (lf 8265123232001670463546) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 137999044624410) (lf 17114783959) (lf 17114783959))) (node (node (lf 120407194837147) (lf 1116992772475125814) (lf 7231844337501482516506) (lf 120407194837147)) (node (lf 136351858475188) (lf 7084369465202851627036) (lf 136351858475188) (lf 136351858475188)) (node (lf 1126020867820241098) (lf 9371954905720602493000) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260687) (lf 1130514569493037112) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597573) (lf 3342663) (lf 747672311242735624) (lf 1597573)) (node (lf 15369412771) (lf 125351842578443) (lf 1071950177185169450) (lf 15369412771)) (node (lf 56630687883331) (lf 819749697698054188) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781927) (lf 9372063005305799114848) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 6789122472035066576908) (lf 81000833945388945089052676)) (node (lf 11879686285) (lf 119858847760436) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 9371810780636921724982) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 1130534357749841932) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161207443) (lf 1138800) (lf 972858889278636052) (lf 14161207443)) (node (lf 169328347856916) (lf 117661971955796) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106488855) (lf 9372062984415078187066) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 1130514567882424352) (lf 2056429) (lf 2056429))) (node (node (lf 1279039888305635340) (lf 1116998268757737483) (lf 882790194058133530) (lf 1279039888305635340)) (node (lf 69823350956091) (lf 954848890426392604) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 9150639015030982262860) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 134703328313412) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 74772159905800) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 139647037456496) (lf 101160438972472) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 819754095744565300) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098570) (lf 1130485978969063432) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385035) (lf 3383707) (lf 792710505600253964) (lf 385035)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 9371927874227233570870) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 134700107087892) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283269) (lf 109960491499560) (lf 6789149499130388987926) (lf 117110136283269)) (node (lf 101717107957927) (lf 139652339056726) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 9150548936441364922432) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040497) (lf 137999849930790) (lf 1040497) (lf 1040497))) (node (node (lf 2214846491) (lf 1117002668079775816) (lf 882793492593016864) (lf 2214846491)) (node (lf 4362592289) (lf 1144008871808172072) (lf 4362592289) (lf 4362592289)) (node (lf 6510338129) (lf 9371999948313946046548) (lf 6510338129) (lf 6510338129)) (node (lf 3326247) (lf 1130534361910591562) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3490139) (lf 972852292611670024) (lf 319495)) (node (lf 1400875) (lf 136349911810076) (lf 972878680890736696) (lf 1400875)) (node (lf 120410282221763) (lf 963869283820683316) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 134699301781512) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695903) (lf 12214255627) (lf 675621314274443284) (lf 1695903)) (node (lf 62126769446953) (lf 109964048269376) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 8043645209526441345082) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 1103489670912180246) (lf 2007221) (lf 2007221))) (node (node (lf 819742003734659206) (lf 94565516541963) (lf 882787995034877974) (lf 819742003734659206)) (node (lf 35737953558569) (lf 139653278580836) (lf 35737953558569) (lf 35737953558569)) (node (lf 136904298930389) (lf 1053947873438023744) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 1130534359763107882) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 116555749425163) (lf 7231952430489609371686) (lf 53330676293661)) (node (lf 14161584323) (lf 1026926274868150312) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 9371981935014948159574) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 630578720930889736) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3309887) (lf 693629114103578632) (lf 548871)) (node (lf 2886000675) (lf 1026943867054456843) (lf 972868784883367974) (lf 2886000675)) (node (lf 117111478853765) (lf 1117015860944044072) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 9372063002007264231514) (lf 15906676933) (lf 15906676933))) (node (node (lf 221195) (lf 3359083) (lf 675616915288408076) (lf 221195)) (node (lf 8633913991695749628042) (lf 117659287601196) (lf 6308888646) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 8633913996089433210934) (lf 121509793849485) (lf 121509793849485)) (node (lf 110621361578709332299202606) (lf 1103478675124649996) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 15033171979) (lf 6789194534027151147028) (lf 1204243)) (node (lf 12148170915) (lf 13422690376) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 9371927876426256826426) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 137999044821018) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073868947) (lf 981886982677020730) (lf 6272640667264605274138) (lf 120409073868947)) (node (lf 34638576115739) (lf 8412535038512355262492) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020317460381850) (lf 1053952271484534856) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195157) (lf 1130522266074546232) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3244363) (lf 6789194527430081380360) (lf 1597575)) (node (lf 15369412741) (lf 126451354222603) (lf 96761721372720) (lf 15369412741)) (node (lf 98531217821735768226848774) (lf 8043618180232095678508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16711999717) (lf 1053968764158951526) (lf 16711999717) (lf 16711999717))) (node (node (lf 112710479126669) (lf 3506547) (lf 720652911562194956) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 128654940913716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 9371864823832450269238) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 1130491477332590612) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 16644137080) (lf 81370169344020) (lf 1220629)) (node (lf 12148170901) (lf 126458065109076) (lf 12148170901) (lf 12148170901)) (node (lf 135804250415255) (lf 900825486107148352) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 137999447474208) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397517) (lf 918844284475113544) (lf 972862188216320026) (lf 88521223397517)) (node (lf 69823216705583) (lf 8486529180390187106332) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 9150548947436481200212) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440925) (lf 134703328510020) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 882780299124572168) (lf 10000343173)) (node (lf 819750800901554310) (lf 1144050654123114616) (lf 882806687403638840) (lf 819750800901554310)) (node (lf 13490495625) (lf 8043645206227906461748) (lf 13490495625) (lf 13490495625)) (node (lf 131407546245323) (lf 1103473177297993736) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187979) (lf 117656804573195) (lf 828739302619283468) (lf 1187979)) (node (lf 16040452267) (lf 139650191573046) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 9371972910223507357750) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 137998642053140) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 119856096297000) (lf 7969741119849947774998) (lf 954862087049461892)) (node (lf 100617327796375) (lf 136354072559706) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 9150566950839874437184) (lf 66526426865737) (lf 66526426865737)) (node (lf 991329) (lf 137999850012710) (lf 991329) (lf 991329))) (node (node (lf 2080595991) (lf 1008918473160097803) (lf 909815091967901728) (lf 2080595991)) (node (lf 12953518256) (lf 918834384642424872) (lf 12953518256) (lf 12953518256)) (node (lf 123709890961569) (lf 8265123247394833252438) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162411) (lf 138003205570648) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3244383) (lf 6124985642184786214924) (lf 1368199)) (node (lf 58827831861283) (lf 12214255656) (lf 107757508788286) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 9150593965840568942644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 134699301863432) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 12886007872) (lf 7231817312605183361044) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 119859653066816) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 864793390553235514) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 1130514567211335702) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026205551422750854) (lf 1144008871808172043) (lf 909809593067552790) (lf 7896026205551422750854)) (node (lf 66524816023605) (lf 139653412798566) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117015867454570708) (lf 1144019866925006912) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260681) (lf 134701986136112) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516225552) (lf 1008923973335646294) (lf 7969822193439333613606) (lf 10625756967207516225552)) (node (lf 1017928978064244931) (lf 1144019866924613672) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15772475619) (lf 1117010363386036310) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 6789068426640514777096) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 720650711867850760) (lf 286739)) (node (lf 1859747) (lf 123154362925152) (lf 6789194546121779052586) (lf 1859747)) (node (lf 8412670172896167502018) (lf 126451354222632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 1035951067114553440) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3506539) (lf 6272586616372495335436) (lf 1269899)) (node (lf 1351106279510458380) (lf 136350985551916) (lf 111056983294026) (lf 1351106279510458380)) (node (lf 1062970472097464516) (lf 7379562420672666271798) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485263) (lf 137998105034764) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422773267) (lf 15301959780) (lf 828743700665794580) (lf 3422773267)) (node (lf 12282388627) (lf 117661435084876) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 9371972912422530613306) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130777) (lf 1130496975696117792) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618171440365453450) (lf 1116994970222805003) (lf 747682206847385626) (lf 8043618171440365453450)) (node (lf 1414164371814629402) (lf 7527109337371195686940) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 9372062992111659581512) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 138001863180350) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3457357) (lf 7231952413996934955016) (lf 1335443)) (node (lf 125356406489220) (lf 1144040757645852683) (lf 96762392526896) (lf 125356406489220)) (node (lf 48933166964805) (lf 9371810775139363586092) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354878750920) (lf 9372063008604333998182) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 7231871351402665394188) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8265105215404137693238) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1130496974890811412) (lf 974899) (lf 974899))) (node (node (lf 10182981059645083369476) (lf 900805696709787676) (lf 6125012669280108625942) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 139652204838996) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270019068054) (lf 9150503900445091135552) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523735103) (lf 1103478676869480486) (lf 8523735103) (lf 8523735103))) (node (node (lf 88521223348365) (lf 981894679258415176) (lf 792721500045443104) (lf 88521223348365)) (node (lf 96114251527134608856825886) (lf 9371981903129110954012) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424664186958) (lf 1008922872280514644) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3211553) (lf 138002265882694) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3490135) (lf 74772159971336) (lf 1155205)) (node (lf 8486322024707295297670) (lf 116558702215196) (lf 972878680487936056) (lf 8486322024707295297670)) (node (lf 50032947060803) (lf 9371810779537410097204) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962027) (lf 1103478674856214536) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695889) (lf 1105960) (lf 882782498147827724) (lf 1695889)) (node (lf 35737416622125) (lf 117660227125306) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 9371981917422762115126) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 1130488178931875862) (lf 2056371) (lf 2056371))) (node (node (lf 47832447049751) (lf 136348770959400) (lf 7231952421693516349462) (lf 47832447049751)) (node (lf 1107986675685277846) (lf 128657893703776) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12691900407449987481672) (lf 9150593972437638709312) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 794689) (lf 1130500274902138922) (lf 794689) (lf 794689))) (node (node (lf 6375596055) (lf 112159515082828) (lf 8781623044573571514400) (lf 6375596055)) (node (lf 106115221553312) (lf 1026920777309929512) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101264032) (lf 9371927891819419615318) (lf 15101264032) (lf 15101264032)) (node (lf 3375405) (lf 5682227753418909384712) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 666609714825691148) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 13690830888) (lf 6308888638) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 9150639001836842729524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574827) (lf 137997836861448) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731785) (lf 13422911560) (lf 6125039689778361270292) (lf 2214731785)) (node (lf 864788446912544912) (lf 128655746220096) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 46734814781461) (lf 9371846811632964010042) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 1130491477735243802) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 1116991671687872523) (lf 7969903249436533407766) (lf 50031738740763)) (node (lf 11511308769138242404392) (lf 16643981424) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1794139) (lf 8265105225299742343240) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 134701986218032) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454623) (lf 117657073221718) (lf 91264834322470) (lf 123708011454623)) (node (lf 55530505183301) (lf 954875276826345512) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 1008926170815397978) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 7969660047360073564168) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 7231871349203642138632) (lf 1106053)) (node (lf 12013887651) (lf 1117015860944044043) (lf 909820588183765034) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 136347495825448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 9150639026026098540640) (lf 16040911075) (lf 16040911075))) (node (node (lf 42333143965709) (lf 3285391) (lf 693631313126834188) (lf 42333143965709)) (node (lf 97318390292621) (lf 109963242962996) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 8265006136212335362102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983758) (lf 134699570298892) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013707411) (lf 15704342539) (lf 882786895523250196) (lf 12013707411)) (node (lf 1482805) (lf 128656551526476) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1053944574903140410) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 137999447212064) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236557) (lf 954868679756480523) (lf 792718203121172506) (lf 18143888236557)) (node (lf 137451504287898) (lf 9371846795140289593372) (lf 137451504287898) (lf 137451504287898)) (node (lf 14832804045) (lf 1008918474234003532) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 16442327102) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3211601) (lf 828737104535552008) (lf 1089541)) (node (lf 30239321546787) (lf 1117021359777448042) (lf 96763332132912) (lf 30239321546787)) (node (lf 48933166964745) (lf 9150593961442522431532) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644882632) (lf 1103458883646619656) (lf 16644882632) (lf 16644882632))) (node (node (lf 7527046286980775231620) (lf 3506553) (lf 7231889365801174908940) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434569) (lf 9371909859828724056118) (lf 62127843434569) (lf 62127843434569)) (node (lf 1666396739890462770) (lf 1130504671472320532) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283283) (lf 85769423388683) (lf 693636812295585814) (lf 117110136283283)) (node (lf 34638307581975) (lf 126458199326806) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 954868681635692608) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204511772910) (lf 137999849865254) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 990879889489084556) (lf 1026930675532202056) (lf 87965628350496) (lf 990879889489084556)) (node (lf 35738356228145) (lf 1144000075715706908) (lf 35738356228145) (lf 35738356228145)) (node (lf 105785658223678075989245982) (lf 9371972926716181774420) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162407) (lf 134706147213382) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3359067) (lf 909801896888844296) (lf 1613957)) (node (lf 31339370061833) (lf 125354795368476) (lf 909828286107435064) (lf 31339370061833)) (node (lf 58829979607107) (lf 9150503893848021368884) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234301610) (lf 134699301715976) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1302663) (lf 12080701492) (lf 1071933684510752780) (lf 1302663)) (node (lf 35737416605737) (lf 128655343566906) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 1144014369366868022) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1130500273559961622) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546408279781031942) (lf 918828887084204043) (lf 8781478923887937257494) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 9371972915721065496640) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 138000118366250) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 1144026464867303500) (lf 8781415882289246978086) (lf 10671579287)) (node (lf 5033746499) (lf 981886979388424232) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 9150593984532266614870) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 630578719320277000) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79174032212100) (lf 3457381) (lf 666609716033650700) (lf 79174032212100)) (node (lf 129204227498147) (lf 15301640232) (lf 107758448328772) (lf 129204227498147)) (node (lf 42336231399437) (lf 7084387493895012302902) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 1130484879725854732) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 14227767307) (lf 720657308937617428) (lf 5436088337)) (node (lf 105564995944592) (lf 112163608428616) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544182333624451366932) (lf 954865383100809274) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130791) (lf 1130504671874973722) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897477251082) (lf 1053942377691824182) (lf 8781623039076013375510) (lf 85232590957989897477251082)) (node (lf 136902151184567) (lf 6715425576528734748700) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275482) (lf 8265123239698251857992) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 134702522941496) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454609) (lf 1053962166686400523) (lf 882796791127900198) (lf 123708011454609)) (node (lf 97926681079912863791333380) (lf 981901273039798312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542276) (lf 8634112174264247173210) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391803) (lf 6789077433839769534472) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 7969669054559328321544) (lf 286725)) (node (lf 1008911880453079184) (lf 1144034160575987719) (lf 972868784883286054) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 981902372551442472) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 9371999951612480929882) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960827576452) (lf 3424615) (lf 7231799293808627335180) (lf 109960827576452)) (node (lf 8633859947400709554314) (lf 17046683688) (lf 111056983244870) (lf 8633859947400709554314)) (node (lf 1495239061920055308) (lf 8264979114614571089974) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324303) (lf 1130494775330652172) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715081) (lf 14630469643) (lf 747678906701889556) (lf 10805715081)) (node (lf 3959873587) (lf 125357748158536) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 8486484160886587736122) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783927) (lf 1130514567479771162) (lf 17114783927) (lf 17114783927))) (node (node (lf 102814874558611) (lf 864793387331960843) (lf 720660607472500762) (lf 102814874558611)) (node (lf 136352328261814) (lf 7822239228152575868956) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126020867820241050) (lf 8634112164368642523208) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293455) (lf 134702523088952) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3408201) (lf 765686708141637640) (lf 1138823)) (node (lf 12148121733) (lf 125353654616164) (lf 972870984309342250) (lf 12148121733)) (node (lf 98530627489893313900199942) (lf 9371765739143089799212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 1117018059967430756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 720652910354235404) (lf 81000834017446539126980612)) (node (lf 15906250925) (lf 123157382692916) (lf 15906250925) (lf 15906250925)) (node (lf 6376005711) (lf 9371846809433940754486) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 1130485979774369812) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013756563) (lf 16643981319) (lf 81370169262100) (lf 12013756563)) (node (lf 169328549208084) (lf 119860995244116) (lf 169328549208084) (lf 169328549208084)) (node (lf 52232641372183) (lf 7896107289032050409536) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056413) (lf 134700912476192) (lf 2056413) (lf 2056413))) (node (node (lf 1279038238836817932) (lf 1116998270033264704) (lf 882790194729222170) (lf 1279038238836817932)) (node (lf 69823350956087) (lf 9371927859933582409756) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 1117004865827897420) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 138001863196740) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 972852292208803848) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 139646433361931) (lf 972878680487870520) (lf 88859811120685952419553286)) (node (lf 12101460473106039095364) (lf 9371783757939645825076) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630363545429098538) (lf 1130488177992351752) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 1105931) (lf 7969786150348663422988) (lf 385055)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (node (lf 53331750363153) (lf 1008906379606097974) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 137998641971220) (lf 2007219) (lf 2007219))) (node (node (lf 810733704834072708) (lf 112155286634507) (lf 747680005676646422) (lf 810733704834072708)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 8265123235300205346880) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040481) (lf 1103492970520854566) (lf 1040481) (lf 1040481))) (node (node (lf 2214846487) (lf 954875276826345483) (lf 882793493264105504) (lf 2214846487)) (node (lf 35737953509409) (lf 1116991671687872552) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332689952801) (lf 1117009263874408532) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 16845094992) (lf 3408169) (lf 3408169)))) (node (node (node (lf 581639) (lf 3539291) (lf 5534689831825006821388) (lf 581639)) (node (lf 58826892337187) (lf 139648446742556) (lf 8781623057767711047736) (lf 58826892337187)) (node (lf 129206375243971) (lf 981883682330198068) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 137997836664840) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 12214951990) (lf 6125012668180596998164) (lf 1695919)) (node (lf 62125695639569) (lf 112163071557696) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134467) (lf 8265006138411358617658) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 1130511268676403222) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 94567329038380) (lf 7453367393773962166294) (lf 963857191810515078)) (node (lf 66524816023607) (lf 128658296356966) (lf 66524816023607) (lf 66524816023607)) (node (lf 136903762026697) (lf 9150639008433912496192) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178761) (lf 1103483075587145776) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976808796176) (lf 116557561593940) (lf 828753595599355942) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 1053947873035026472) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 1053959968065929302) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 5682263782215928414216) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 693629114774667272) (lf 155659)) (node (lf 1368227) (lf 1035951068658057312) (lf 91265773994022) (lf 1368227)) (node (lf 125907571875973) (lf 1144037459110920232) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1026943867859796064) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3391851) (lf 7969669056758351577100) (lf 352267)) (node (lf 1417261) (lf 123156845821996) (lf 130849266335814) (lf 1417261)) (node (lf 130305886871693) (lf 837769593765707830) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361574202983892762670) (lf 1130500272888872972) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1543675923) (lf 15033524320) (lf 7969786154746709934100) (lf 1543675923)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1008908578629353530) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 1130534358689366042) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 1035930177937129530) (lf 6789149501329412243482) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 8486322014807327686684) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 9371999941716876279880) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 138001058086968) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3260747) (lf 792708305905909768) (lf 1204363)) (node (lf 98967590551684) (lf 126453166243942) (lf 882802288686039088) (lf 98967590551684)) (node (lf 98531217821735768159698950) (lf 9371783753541599313964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023753) (lf 9371999958209550696550) (lf 15504023753) (lf 15504023753))) (node (node (lf 112711552868493) (lf 3539315) (lf 7969714092754625363980) (lf 112711552868493)) (node (lf 1433647) (lf 12080513076) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 954863184077553718) (lf 7449731147) (lf 7449731147)) (node (lf 7583965233) (lf 1103473178103300116) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801187861) (lf 17046757502) (lf 972858889681436692) (lf 46732801187861)) (node (lf 12416622741) (lf 128657088397396) (lf 12416622741) (lf 12416622741)) (node (lf 135254427492562) (lf 9371846814931498893376) (lf 135254427492562) (lf 135254427492562)) (node (lf 137455329968348) (lf 1130534359092019232) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 121506840682651) (lf 954873077803057163) (lf 6789149504627947126816) (lf 121506840682651)) (node (lf 69823216705567) (lf 9371972895929856196636) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 9371909876321398472788) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 138001863393348) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122437) (lf 3490133) (lf 7969876220142187741192) (lf 1122437)) (node (lf 1035923583015338118) (lf 10469310492) (lf 7969876246530466807864) (lf 1035923583015338118)) (node (lf 14564270217) (lf 8633941016587685855284) (lf 14564270217) (lf 14564270217)) (node (lf 131407546245291) (lf 1130494775062216712) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187975) (lf 10470088732) (lf 828739303558807564) (lf 1187975)) (node (lf 16040452263) (lf 109963645616186) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 8634112154473037873206) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 1103500665894404116) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 125351036780555) (lf 747680007824130070) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 139652607492186) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 9371927879724791709760) (lf 66526963769417) (lf 66526963769417)) (node (lf 991297) (lf 137999850127398) (lf 991297) (lf 991297))) (node (node (lf 4228112411) (lf 1026932871938015243) (lf 972865486348484640) (lf 4228112411)) (node (lf 12953518240) (lf 954863182198259752) (lf 12953518240) (lf 12953518240)) (node (lf 15101296856) (lf 8486484176279750525014) (lf 15101296856) (lf 15101296856)) (node (lf 3195179) (lf 1130534362850115672) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3277151) (lf 6272559594774731063308) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 12482723880) (lf 5369282622) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 9371954894725486215220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 137997836746760) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2214731789) (lf 12885426187) (lf 693635711173345300) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 123158187999296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8043744303020015894674) (lf 9150449853951027707962) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 137998776270870) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1053941278180196404) (lf 82468741365782) (lf 1269787)) (node (lf 66524279119913) (lf 15704391786) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117012018962530504) (lf 9372062987713613070400) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293449) (lf 138000521019440) (lf 3293449) (lf 3293449))) (node (node (lf 10625756967207516209168) (lf 1008923970718318603) (lf 828753597209968678) (lf 10625756967207516209168)) (node (lf 1613893) (lf 918844280247222312) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1144031961552912470) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7231790284410349322248) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 720650712538939400) (lf 548883)) (node (lf 11476983971) (lf 123152819290123) (lf 7453313361573549899818) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 1144040757645852712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219142) (lf 9150621011627589025888) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1400971) (lf 3539307) (lf 6789095450437302304780) (lf 1400971)) (node (lf 164929764409356) (lf 139649520484396) (lf 972888576495386698) (lf 164929764409356)) (node (lf 990904631520952460) (lf 7527136373262611120182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773485231) (lf 134699570216972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570256915) (lf 15436144742) (lf 7969822183543728963604) (lf 5570256915)) (node (lf 12550824099) (lf 123158993305676) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 8634112156672061128762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130745) (lf 1130500274231050272) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618172539877081226) (lf 1144016568994218042) (lf 6789167515727921758234) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 8043618171436002656284) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 954875278705459276) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 16442245182) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3490125) (lf 828737102924939272) (lf 1597587)) (node (lf 1026919682631024772) (lf 128650377510923) (lf 972874282441424944) (lf 1026919682631024772)) (node (lf 40136939708425) (lf 954857686519414828) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644882660) (lf 1117021358502314090) (lf 16644882660) (lf 16644882660))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 747674508655378444) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 8486466144289054965814) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 1103478675661520916) (lf 811091) (lf 811091))) (node (node (lf 10182981059645553156100) (lf 918820095219302428) (lf 6272586621870053474326) (lf 10182981059645553156100)) (node (lf 34638441930775) (lf 119861129461846) (lf 34638441930775) (lf 34638441930775)) (node (lf 135254427492502) (lf 7896161332227578953792) (lf 135254427492502) (lf 135254427492502)) (node (lf 8523604031) (lf 1130500274633703462) (lf 8523604031) (lf 8523604031))) (node (node (lf 121506840682645) (lf 1008916276754251848) (lf 7969786161343779700768) (lf 121506840682645)) (node (lf 96114251527134608588390430) (lf 1053928082228723740) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105784551419033653416149022) (lf 9150593983432754987092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 16442327110) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 972852292208869384) (lf 13221601413)) (node (lf 31339370061863) (lf 117658213859356) (lf 101161378562104) (lf 31339370061863)) (node (lf 58829040083011) (lf 8043681235024925491252) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411765419) (lf 1130500272620437512) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 327691) (lf 76971183226892) (lf 1302667)) (node (lf 35737416622121) (lf 119859250413626) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 1053942375879884854) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1130491477466808342) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 864785690750451723) (lf 828744799506333718) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 15033303136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 9371954901322555981888) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162371) (lf 1130504672948715562) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 1117004865827602443) (lf 6789167522324991524902) (lf 6375858207)) (node (lf 1597507) (lf 100063074762792) (lf 1597507) (lf 1597507)) (node (lf 123709823844512) (lf 8412724221582542372950) (lf 123709823844512) (lf 123709823844512)) (node (lf 3440941) (lf 5903588682303826657288) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 7231790286609372577804) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 14227767336) (lf 118753564753982) (lf 102816082665643)) (node (lf 1679437) (lf 1116991671688364084) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 1103512759717183496) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473609) (lf 13690830859) (lf 6789122476433113088020) (lf 3288473609)) (node (lf 105564995961004) (lf 12885819456) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972254741) (lf 8043699252721969889338) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 1130494776270176282) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707987) (lf 1116991672963498036) (lf 972859988790345750) (lf 50031738707987)) (node (lf 11511308769138242388008) (lf 17046683760) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 52232909905947) (lf 963880278936961096) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 138000521101360) (lf 3244301) (lf 3244301))) (node (node (lf 106113677893777) (lf 1117010363385823243) (lf 972868784883220518) (lf 106113677893777)) (node (lf 55531042054213) (lf 1026932871938015272) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 666607517949919240) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 747672309632122888) (lf 1138821)) (node (lf 15235113123) (lf 1117015862219309152) (lf 882798990151155754) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 139646433361960) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007335) (lf 9371999954911015813216) (lf 15504007335) (lf 15504007335))) (node (node (lf 42333143932933) (lf 3309935) (lf 693631313797922828) (lf 42333143932933)) (node (lf 11611234445) (lf 112162266251316) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097415308) (lf 8412580088802280210486) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144045712696983726) (lf 137998105182220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 15704612970) (lf 882786896194338836) (lf 14161191059)) (node (lf 169328549208114) (lf 13691125836) (lf 169328549208114) (lf 169328549208114)) (node (lf 1761367) (lf 9371999934020294885434) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 1103489671583268896) (lf 2056427) (lf 2056427))) (node (node (lf 15944730714125) (lf 1008911876090232843) (lf 828746999200677914) (lf 15944730714125)) (node (lf 137451504222362) (lf 8486421093999130017820) (lf 137451504222362) (lf 137451504222362)) (node (lf 14832803997) (lf 9150593979034708475980) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 16844980286) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3244369) (lf 8781478916191355863048) (lf 872488965)) (node (lf 30239724216359) (lf 1144042957541720170) (lf 1071953475720052784) (lf 30239724216359)) (node (lf 48933703852101) (lf 9371954890327439704108) (lf 48933703852101) (lf 48933703852101)) (node (lf 16644866248) (lf 1130480481410842632) (lf 16644866248) (lf 16644866248))) (node (node (lf 253969) (lf 3187075) (lf 7453250294686092181516) (lf 253969)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 8265123229802647207990) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 134700107022356) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 85771236016156) (lf 720658408449245206) (lf 99516339626117)) (node (lf 65425170161703) (lf 128657222615126) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603593) (lf 9150539929242110165056) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114808566) (lf 1103489671985922086) (lf 17114808566) (lf 17114808566))) (node (node (lf 990878240020267148) (lf 1053952271081603083) (lf 87966299439136) (lf 990878240020267148)) (node (lf 35738356228129) (lf 954857684640038952) (lf 35738356228129) (lf 35738356228129)) (node (lf 1843297) (lf 1035944470044786772) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 138004682096710) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3391835) (lf 972852292208951304) (lf 1105927)) (node (lf 1333096279248805926) (lf 126454307012636) (lf 972878680488017976) (lf 1333096279248805926)) (node (lf 99739700883462732043010058) (lf 954862084565925940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 137997836599304) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1433735) (lf 12080021515) (lf 972854491634925580) (lf 1433735)) (node (lf 26941055115281) (lf 12483166266) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698586323) (lf 9372062982216054931510) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 1103483073842315286) (lf 2040053) (lf 2040053))) (node (node (lf 100615985488019) (lf 954857684640038923) (lf 882787994900611094) (lf 100615985488019)) (node (lf 35737953558581) (lf 128658162139236) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904298930391) (lf 8634112159970596012096) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 1130514568553513002) (lf 3252619) (lf 3252619))) (node (node (lf 87971601793174) (lf 963886877550231636) (lf 6789194543922755797030) (lf 87971601793174)) (node (lf 5570617411) (lf 102262098051112) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 9371972927815693402198) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 7453115184498247565320) (lf 3178801) (lf 3178801)))) (node (node (node (lf 900799099506311300) (lf 3506533) (lf 7969660049559096819724) (lf 900799099506311300)) (node (lf 129205167038635) (lf 15435874344) (lf 972885277557784644) (lf 129205167038635)) (node (lf 44535388872717) (lf 7379535399074901999670) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 1130485979237498892) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219409) (lf 14228217940) (lf 720657309608706068) (lf 5436219409)) (node (lf 1466419) (lf 116561655005256) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 8043744288718243676218) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 137999044558874) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897410068490) (lf 100064618741814) (lf 6125039693076896153626) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 8486313007608072929308) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224209946) (lf 9371927884122838220872) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 138001057824824) (lf 3162383) (lf 3162383))) (node (node (lf 864779649745649808) (lf 119854284357643) (lf 882796791798988838) (lf 864779649745649808)) (node (lf 117111478853827) (lf 1026937269984591912) (lf 117111478853827) (lf 117111478853827)) (node (lf 195719848542276) (lf 1035947768579670106) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440955) (lf 675614715057192968) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p39717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a0638f8a80a87b0a347ac53cf80ca1c7c391934304864f3c77c543b83f60f42a1cd3cd286f183c34e543586060c7aa18c0950e3e1c8ca1854338e862dc2a18c28b051200d4071932aa85f07649bc542da66a0f5211cc1dd047150a604a87210e4650a2a15c0950e421c8c01f80411d2a3b04a14c11b03620652a13c30707560e5299ac10326691e363c688c10ed1509677c86431e0d4af695e8e46a8471c7438f86230d3d50862588f44a83f04049f0541d8e3a1c7c351541ba836507473e819b1d0150760d0819d1d51506e7568ef5033e3a0aa0cc0d50d45505e38e871f0d3d5056197822ea7f70c0c9fd539ba7361a2603287850f82032c3448248a82709c4a08c0cb26d21f3a3e6c8bf0f994bee02792faa81f12a42598fb8a81b083430a8248a81722c43df540982ae3b6aa03c0f701e238faa02c7b7280722c43b5537780ca09649bb54018af23d3a9ffc06301964e840ae53fd8a4e3d3a9fdc31f26360e523fdc8c50ff54fe607d80f71c954fde38f871d1abe358433c8d68a7eb3d2430a8fb4a7e723043ba533da67a0baa9f8cef70c2a3c129f7c5fb269f1af49a788768e671ccc70353ed8cf219cc70353eb80aa02d29f4c8c10f9d4e7e9cf87bea7cf01949e653e582ea34629f1c77f117e1dca9f0c093009602d29efc7230e3e1c7468d86751a2d4f76035807f27b71c9c025804d037d4e5625784b31f691d8e412876181961d8c3c447598f7a1f0c3ac87610ece208c9ca53d98f06032a9ebd38b056e1c8c390938d1df23d747b08e5309661ab46ff8d1902ea1d7e065877f0f061d643af8767103e4e569ca8078a7ab032c214878327a722c440f53d180ca019c7a253cf84160a329e6c20d04894f2e1ee93c98a4e10ba9e3c61508514f1601a828ca7874de478b53c189663dba9dfc64307ba15e42314239812a08e29decb6916ee1a0c5b75393811e0a440789392a777018c9ce53b9983209a45ef53b780c603dc12e80cb0efe1e0c3ac875f0ece1e5c9dac075000a055a9cbd39701954ece089939ca7631d7c9d7c79702ad4eb6026807ca757018c0ab53a9809a4bc29d3d3a101954e769ce80caa74b22c43cb4d618e3e1c746b68d650d0635829d1c0fb078e4cfa5f3c71f0e3a2f9c5f6867517d14e863cb939f91621e0a9cec78527374bb40ab539981f23dda9cbc78705da1f963b087e4a72b00242145393856e4cfc031939180ce3baa9c7c6431dd94e36046808f1df14e2e07f80f71cdd4cd604981b526694e2645f8792a70f032c99dd33b0ecd1e9644e87a4a70b183c21753838776079a9c0c52f02cd4dfe126833302ad4ce699c8fcaa6a74d4c3de537da6de4cfa9bdc1cd02ad4de60d69362a6ef010403a5375917e1ef29b9c8c10f414dc6108828ca6df4ccc7e8536d917e206a9b5c4a500ce0744065877f0f061d643af883b103e13242d28426a6d323043c0536783ce032c9b2d33b0f654d8e391872126c302540c95337a66e06740498ea4a6bf034417a535d820201f29adc11902c94d663cc889d0f814d5e0ab807526ab1e4c9a9c8bf0ecd1ed60f381310f6a4d46460878ca69f2314452534d8f360834121934b8ec21f0a9a4c04b00f9223e461888ea6831f0c06587610f0d08e63918721268108c6118802304714d1e2258082a68b02549a05343841a090a9a0c121032d4cfe174933d81961f7c99dc8bf0efd4ce607f82e90fbe1d643bf80cb094a3efa99bc199033606747698ea5266b014c05a533389623efa998c20f0499020e0348082a65b1c9c36986c126594cbe083807ca65b102c28a532b8e461c84994c095032d1fde37184070b3a14523b2c7650fed4c6e98d87faa64f1b8c2ad871a8437086410d86dc834705cc0d15325916a1fae46187eaa6471b9499145298dea108c294532386120cc2990c7010dbe0df438d531fa5d200ea98ec6df09ba156c0a185168feb23143fa531b918a1fa298cc4d509f522a645486bc90bb1eb4425c8b910951eae42e88c50f551cf638e86fb0e794c5e38c85d6a62b219443a8802a627211c988c8c510b94c3e0fd85d6a61b1c8c1ce839f062e0a1a985c7ad0fdb22e43f65309843e0b34143530785960a1a982c59d0cd2104424a53038a7e4c0626984f8a5ff008401b8416a5fb01a4084807ca5f701a42278082a5f304640a352f7828e00d411a43a18e460e82403c8bf100d4bd638e872ea5e703540728200a5e301a4083807ea5df2084976c89d0f314bae06d80e100754ba610982150db94b9e38c8572a5cb041c0ed81fea5c7166424d52e18d961b5c29950e5a25e43942929126a5bf38943828ddca5bb128c26652db820e076c10052d9820e4b5e034807ca5ab041c034844b00fd4b4e197815090d322fc43452d182320522104c599093d080e10480d104054b3e336872ea59b1b7c37d871aa59718fc31c86fd0e354b26034810901014b1e034844d01014b1608592c387960bea960c4c910364afe45f883a8a6f0b2435245318a6e1b3429852bd9cd615e473a52bb89ce13a495cc22d044a00ea95bc66d256b1b4c36292b38b421cba958c2cd05114abe10b8284a55b11643244879918621e2955c6d30d8a4aa633692a78b321cba952c4590b014a8e0948190a5434a846da85411bb54a862a2854b1b554a7e27084e300754a7610b82cb04a90d9e1b3837117ad4a6e26084c51b3d) (ReplayFast.packedGroup 6 0x50ac78e8fa101ea01d43b3876b0eda22fc458889d0f261edca5b815702b6331408685a926c952e6390871d0e4633141d28c84a96f1ee43cc81c301ae0184390872302ae056c08685a526cb06540cc81e8847f038c06882fb03b24f240628061077608fc15f9365291a3d8ca4681c301ca0344071871d0e3e0be435182a51eca3a2c25a8739011652d606583b7295f1e14a40c89d101550cea468f14a793034407180f501da52047415365857e03140b78add03b2070c07280e300c21c7438f8685113a1e643dc880b076e50cc11ec1c301ae01843908723047908fe062816f15ba07640e180e501c6035c03087210e463c7407a948d1eb21a1444e87990f7208f60ab81e7021a52ba062c16f15ba07640e180e501c6035c03087210e3a1c7c11e833d018a3c747d08259047e090407a8f69291a3d6404786a31f4612d432180cb1f361e0c23a88b11f320f5c40f93c8930f032c9b281ec847b05bc56e81d90472018438e87231dae3b8c07a82bf047a0f449c18259078251644c383ab1351516611c81d91dae3b8c1e08ef12962070c071871d0e464cfc14794311db609a4a2c8cf0847b08e49b78e7f007e3bc4a588ee3057e076476b80f50386018407194b301961e04460875b0efe22fc3d987670ee605bc56e80d101ae1c843918075047a115c0ca819903ce028c1dd828f05e9115e11c81d91dae039406b87210e3e00dc086811b08ea006c7538eed08ae0684052536f84723bc4a588ee3057e076476b80f50386018407194b301961dfc45f87b328524dbca3a54b3811e022c76d949d1cfd52c62588eea818b076407180d700c21c8438f8723067a50ac78e80f500ea1d9c3b488bf11821dfc3c9877528de031415982b91ed23d64a18949d051a0a3c74a8035014652be0cc8194a8df3e840e1806128de3b0408781590a4e3e62a56c4ad019551be0ec8f1d01ea3e840e1806128523a5404580cb289f129c2588fb8a7073da419e8edca6df06640ec823903863b5c9c1944e8d0b0ae4106808f0e3a1c7c3c287c10196092430786850d4e4dba740c0eb01ea03b477a8e81079651baa55d3a50f454da600d80cb26d21d6aa54c8710fa5529e38f87231eaa529604b9370a9471c7438f820d29460ecc1db838f0e72526c78754a38e3a1c7c404880d116221c43df87870492032c30784b526660b2435354a1a9423c3aa46c211291952861c78f64a933073c0469498902f22c440b549f901e2092a4ec0930e3e1c8c14e8288a9370b243515499876605e440688710f4d4c969929434a7c74f8c065549780aa0a7c108822ea92b1e0406552bf8196133c95f877e8f1b010403080f5033601dc3c68130a85f03d40768f13285e3a1aa49c111021e3bdc11c8ed8a9233d541c78f68a91f025ca26548d8e3e1c8c04b829b0515522ea0281e6a913018407680a300ee521ea018776a90b044c0ab5483871e09baa3cc4d70b4a15f2a39c06d28a951b6047826ea8a7097c3e488ba8327025439387210e460b1c17a80d1020a064c995811b0381514604a87270e421c8c010805900aa06540cb81d90381513638f872328d950ce7968739282f1a8c79752d38e862dca56ed44728e6514c56e47fd91861ff2785c06101ea071c0f381571d534e943db4add950208e4a2386d50d920d52540d43315023bfc1e88adc950351347548a811c8e2d26034804d265d2a06a198efb288e2a0436486d304ba096477e8ef706922d242998a8128663bec12e8efd0e3a1c7c38c945116e537ae31182cf282d2d26a198efb1502097477e871d0e3e3c2c38c8b491bd21d0c6f54b498e421c7438f8b73169216c47864f0ba8663bec540944d1d52016412c8ef7041e097477e832f046a182c77f87270d821c7c3698f0b0a2a4b4c5978add167e07ec29e8b54a86751e4a2386d50d921c7438f943306aa0df4a355433a8f2520c1639432a90751e40358eff0e3a1c7c5b99433041e093c3118f0f0e723c32a19c71f0e3a2dcca2386d50d920d4c1be9432a9030a9417c547f82160beaa3ec84528f7203c3be54799dfe2b7638e871f0e462b72a3bc7d310e21deaa3ac093020a0a949f5544da89a51ce38e871f28e32dcc3a48af4a8df0a9417e47618ec2211256ecb7315ba0e9457a546d842e0b2c146544da88e5134a29c37d28a551aea198b72a89b511c096946b15021c7c77e944d06de246c5b8932125f6391c12d825d1dee3bec163820f049e18b431882351e0a2c2c02e84371e0151ae36086d506f20cc2a2cc2390e3a1c7ca2c54699de21ce47795467858e0932a32c25f28c71fbc3e4c8a30f91518621d933b81964cec03b545f8042012ca24c1c10329511ea2494470e3a1c7c56383ab16e5517606880dd2759516e3518f0ea8b30394778873928af1a8c7795455858e4cc2a27c72701c603440ec945705e95126391871f15b9511e38f8ac72892511c38f8af4a88f1b0439086d50e46511c77f8f7f079e02540ec944f032e046c1985447a8aa510c1c28153288e3e82a2bc2a5038151561bf9453a896514638f9432a89f2a0438f83611559217e461885ea89b512c38f874518e5512e38e871f16e5511e39086c90e3a1c7c3698b731692169c2d88b55288e2cfaa24c71d0e3e1d245b954478abe14ca45bc8b9116d51163c380caa8873bfc11c8ee29093230c424544186060c82a1fc3030729)) (q (ReplayFast.packedGroup 6 0x10ba453c8c3114e1af2a6aceb103860184a6b94d50485535e07280e30e3a1c7ca66c2c1299953563e188710f365212a5cd41702a61b54364835b2971534e1d28bc8a9a30344071825905f63de2a64c20d071e0a3c13754c191621e5ca4254b9867a1c74a5b83a5159952de3918ab4a8df1c8438e872329720e8c1d38d0ca82f038c072871d0e3e51bca0b54938e421c743918c9b1a9e0eac672546f9e9e3cf40628ef70e3a1c8c39c94591e660e3c571545981c6035ca1ec71f285f1c8c9b854178d463d429d7ccd50cea33429c3c38f07653d0607280e328393b469c3807a9d63038c06b871f0e46082c106943c9d5b07840a980c503bd1dae01f876a93df183c353476b833a028a0c9d48d1ec903160e180e501c6035c39086d50d921c7c391823903b20314a2c941703260d6ca178f3d1e9e3c4ca598f411e6650c4146828f006a00e40ca847503323d24048876b078252e479b94b7293a2274743877901451daea59942f03ce3c2c3dc9493113a3ac43bc942901463a1a0c9d45903b208e4a478ed1047a51bc0c9423d8e4e1b24369808f1e2a3d7429385390ba63d842e389ee8327523ca0b945903b2070c03081931eb23c5407a876b01961e0c11e88b1000a4eba3b5d48f01ca038c38e871f05861a8c7b2423da8b20764a478f1501ea3d64a0b81c301a2038c06b80610e421c8c3bf8783117e22c43b987b30f2e055c11e810d07760f040ca8f5503320bd4756828f0145064ea64941728b2070c0308193000a50ac0ab82bb274d064ea648ed1282e51640e180e501c6037406b80610e421c7c3918193032a00d401b810d08ea055c3cc889d0f0a208406582bb049e3e6c30793cb1f31064e0ec806f03261dac0c994cf03323b44a0b945902de2b740ec81c300c2032c3bf87830f0a3ab445f88b1113a53043d9879710160a44134815b1e2e3da40f485a90771533e15d82b11ed1064e0cc81c301ca038c030871d0e3e064ca648ead01960aec15e94cd8d463e8a756d41728b207640e180610efe1e0c45f88b10f661e5c0ab810f1d5a08f4a65c75503d13ab674194291d5953260ec945181ea03e4794419383320764393809b038253041478193079e083ca289414a98303b4768941728b2070c03080a30eee1dd445888c10f2e1e040ad80cb0a4e508615d8f989da3523ca0b945903b2070c06880e301ae018439087231f423cb47b180f5011e0aeca1080cb0efe1e0c45f88b10ee61ecc3cb823d02ae0eec1e0810d000a043c7bc81951da20bd40cc9429051e028c750542181ca038c38e871f1f7612cc3518fd0a82f505c19980c51e9e523c7b1816f15ba039407180dd01ae1c8438f824d0072115c23a8fd10c863f0aa0bc0c501c6035c38f8723282e3d049b88f329e830314a1094591e7a50bc0b78add0386039407180610e3a1c7c04782bb01961e0c458881f1e823d243218f510d4e183c9e58f44a96700fc0208e8728523ac27a0c0c52842516407280d700c21c8438f84751e8a0f5c1f18527084e10dc7a05417a82e51be25a84572665505ea4794592966207c41088b1113a1e0c3cc94171eb251bc15e84571f45505ea59881f11621e0ca4781d903860184a0b8f1501ea530404884570196531e1618f64a82f52cc40f88b10f0605bc56e81d90386039407180610e3a1c7c04782bb019603d4a608643282d53167ac83371ead530e7cd83371f0952cea5994c0a70b039407180dd01ae1c8438f8f9b08ea3e6401c83d70a4e4e1412a54c1a91e0ccca2c81d90472070c07280e301ba035c03087210d921c7438f87230da6093401a8039032a11d40cc8f251f363d7c07a808f0576032c3bf88bf0f66079c7da8539074e0e8c2938d02a967523c199945902de2b7407180dd00c252cc32182530c1e4f2c7ae54b3866652cca2c54bf86664cc607180dd266152ce07180dd00c2094c30793cb08ae3efaa2cc0c502de2b740ec82390386018476c8ed71dc63bc4a4780f529623b6c04782bb01961e0c458881f28b20ccca5f8eed0c8652caa5fc0e501c6037406b80610e421c7c23a8eeb00720f5c1f182551dce183ca5ec437085152ee307824ea8b308e477894b11dc6031476c948f1db60aec0ec8ed701ea070c030808f01961e1444e880b28b23b741e083b70e7252ce22b8ef2a8b308e477894b11dc6031476c948f1db60aec0ec8ed701ea070c030808f01961e1444e880b01c60374107824f273e188c77953b58b8e133a9cfc1c301a2038c39c936f876e1a161dd82fa88af0394071871d0e3e08fe31186a6818b05bc56e81d90472070c07280e301ae018439086d50d921c7438f872304760d6c062823f1dae3b8c77880f5057e52c434294b326de032c73f877f0f021e0c01f88bf118222c43b9875b0f7e523476d820d08ae09240ca860f03321a9c0518ef304d21ce46494685847208fc77182bf03b23b5c07a80c50daa1b2411d835b02de2b7403083d11dba09641e0897928b108fe0ec806f047e1a143b5c0f527f23c5a342c23f018a08e436a86c904760d6c0b78add03b2070c07280e300c21dac12c8f691ef23c5ca538685113a1e643dc94b7297208f23b5c0c503861dac15f935780c24e7c43887c3048600540039356a73f01843b7879b27694d9625a93328f274e7c123476b818a08e436a86c904760d6c0ec81c301ae0184390871d0e46) (q (ReplayFast.packedGroup 6 0x77ca4780e50e3e1c7407186a3135207841e880c50386018476b938d0e3a1c7c39193971ada33b46b2868729423e8a76bc3c11f46503c1e383c1018a3bfc0ef948f271a070c03080cb0f06327664e88b126623b8c3cb833329093ac69ca8fbf09563f12756c77f01953a061e0838f185132fe22b81de993b3dfc1a493309353533c15a8f5883bf0394071871d0e3e1a8c0ef48c3a71a3be410687c28ed70e3c68241df83be1a2634482c105863cf2344cf51057e3e8a0efc8c303be076c07180d70e3e1c8c3448f511e5e3e8c7e8876b12f34dc47b2476b818a3c3c04681c300c24ccc065878111821f3c3d080e501a2035c390871f071e0834137828f266e05e40be80170af23f1423884751f7e11dc1f18fb3086e4dac7e54689918603143448f4f1f423c34a2c8f63071e1dac2598fba8ed751647b1820d018a3c3404681c301ca035c03087210e3e032c3c08783118222c43e7881f04ea190c7e184751f760f5c1f18615297a3eba344c8c303be076c0e180610e421c7425a876b07a21a244d4808d01961e0c458881f12f232747898f3d1e923cdc39c8cbe993b038c7408c9d04b2529a740c1db07a2038c06b87210e3a1c7c391820b1d620a34a5387391e2a3d7c65fc3c10af2353a64ec4b50386018404680cb0f0622c43df81db07a21f0c121861506663e6439c8c9d197e3c942bc946e993b1ce465f83c1193a51ba65fc08d096a1c8438e8d4f27d632762bc8f729353077c0ed83d1096a03140e180e301ae1c7438f87231dee3bfc77a8efb1df21ce412c83c1051a26a410593ea8d13077c0ed876b07a212d406281c3011e1a2477b8eff1dea3bec106825907824faa3b5c4b5118603140e180e501ae0184390871f0ed62b74a46938d284a032c23a878327e23c141eb83e311623c0440f94bc8ed7077c0ed8689286612d446181c300c2023406587831162207c34489790f0a2274437877f117e1dcc07180d70e3e1c8c65f8739193a15e47af8289293a0a3c3b58e9a997f023407180d70e3e1c8c7ac8289293a0a3c3b58e94993b070c2dc85c7179352347b04b858e421c747ac8f5f0e7215e4700497981ca038c06b80610e421c7c391847500720f5c1f1828d1eb63ccc4bc8f5c8d13230c36886c90c561a224bcc61529791a2606b80e50e421c7c0ef81db096a070c030808d01961e1444e880b0d1211d41eb87831162207c4bc8f131e523c8c21d93c692f3077c0ed87270ba61c7c06b872101ca12d40e18061011a032c3c2889d10161a2423884770efe22fc41d871d0e4625e439c838f1a36344c2e38fb90c2a3d324bccf9f1f32171c21d84c88d13070c390871d0e3e1a241e287331f350f1639c838f078a0ed2344c7210e3e1c8c3448f1c9187077c0ed94508d133c941c786430af234220efc1df01c6035c38f87230d124dc476d481b8e3a1a8a3e1d34104891a260ef80e501c61c7438f945703be3b6415c8ef12962031476a87210e3a1c7c3448eed0e6715e432187328d131a240628ed5011a070c07280d700c21c8438f847108ea3bac23b8037004a0f5c1f186151dce010c21b84291036207440f88bf118222c4409875b0f060fec00d80cb09e2044407a80ed1d4e3b5c73f81b502911a2607180d70e3e1c8c105820d051a3b6a0efc6d50d92054c75694172972230c19e835b0d1225e45c28bc901da0cf415f8153018a070c071806103be1f0c7bc8ea1293a52149a68f628f87044c19e82bf01ca038c06b80610e3a1c7c39194b7071e1f0c12382430c1e082c353828d294e3d94745873928ea07c465247c383861c843e187bf10e222c43cd880902ba0edc2d485b1292607d465f4bc9867a1a2415f81c326ad2e1675694172972230c19e81530daa1b241ad868912f2018407b8f41170a3f4404682bf0e4632747b1838f179132760e180e501c6035c390871f0e460a341448039051e11d499f84af1f852e1603082bf067a1a2407b8f4112f2023406281c301c6035ca5b8b850e7212d4a5a4c93a95e032a5c2c71f0e464df4a50828f051125e615f80c50386039407180d70e3a1c7c78693cf0f7e22c440483b70e72516a344c33d057e03140e180e500c2096c12c86891dea3c3477e8efb07965234740897929463be2344c259067a0afc0e180e501c6018438e871f0e4602345c28f17279250cc106838f19260ecc404880b116222743df8689049227bc7974b8584b2096c19e8b8529a23e3c1e58f78970b038c38e94b7071e529c7ab83cb292632940b985a7170a07cc64e4f57a91a3d5a461d4171d5a3c74461825b04b23dfc7b483cb29b1230e0628eff1d5a3c74a0b81531f4252e4a6a83391efe4e4c4618f411f45230e0628eff011a3ac40a981c301c60184390871f058212d49f5938329ae09143e188710f0e208c06588c301da3e6c74a8579293a35243218f58a7d70b0403080f701961dfc3c188bf11621f7c3df82ef048a19cc30793f6a727031477f808d0386034407180d700c21c7c39181f107964e0c07b82b31e823e8c25a933f051e0a247ac939327d63a52a5cc0c529723bfca5c83bb282e533412c94d981a2038c17d8f68a99b038ca5c8fa1282e039438e871f299a3ac404681c301ca038c030871d0e3e3e7c07c84a701961e0c45887bf048a183c3538fa329af18547cc48c381ca035c390871f08ea3e641eb85270962) (ReplayFast.packedGroup 6 0x3d72013c02708ad206e01680e8804f009c04687210e3e3b5c04c84b708e211d423b83d710360abc7cf936b1f31206e38f881b1dad19de7ae8f611db612c421d86769daf4ccc013c5790e421c7c391838f282e00ac013802d01be03841468ed688af3e8438f8723071e115c7b1544f896e1a8aa19c71f0af23e6c40dc4b71035505e2bc838f282e3d747da94218e46025c38f82cd051a00e439084b708e9505e1c793cea81f0b3435153cf8af2031439387210e4a1c7c39193c9013212dc238847508ee00e41eb83e3093e4f3c9fb8f61059a0a329fbc08d26d703e421d936aa79f1c7c39182af056a03a414681051ea94f2638f87231ebe115e04b82cd26e1077e3c1940300f10316062845701f2077c7844f57a91e3d820efc1df08ae03e47dc4cbf9fa2149c779475f8da61b2429c87210e3a3d6476d8f631eca149c39c8dd483bf32fc369875f0d92076c29c845701f2077ca478f611dde3e7c1c78fcb1f8e1cce38e87230e651d7ea288457818a3d5c7828f57018a077ca47938d038601843af845703b64f3c9e480cb0f0223043d08eeb1eba3e64089838f02fd3c8e004807688af3d5c0ef93cf197e077c22b8f5727921d7c062948f271a070c03080cb0f0223043d0938d03863c8c0be93f7071e3e629fbc785113a21bc7ac8f151ec63d9439c85b90b8e3d823c4c78901951d7e7ab80c503be523c9c681c301ca038c06e80d700c23e649e793c901961e1444e880b197e1d7a676c38f0e3a1c7c3918ceca7d73bc42bc8eec8ebf523c7ae838f0e421c7c7df8fbb0af21ce47da83b908ea0ccc3af53cfa842523c7ae5393a66e4e4a791c1991e460674a3a8e98a7930394071941d26ca3eea9a6c7390e3a1c8c57153338af23e6a7abc0c503be523c9c681c300c232fc7ab93331e1e3be49a682bd01954efe33a8d0aa7273d6415e8fa2a6674e4c7ab8cbf018a077ca47938d038601847d08f591f460af40658781118220ac99993bf1f354cce06281df291e4e347ab81c300c24e4c65f8fa31eb20af406580e501c6037406b87210e3e11d499983e31f294f1e2938158a7834e34390871d0e464f04686817f022651a29e0d4a1071e3b6c7b187390a4e16f29c9c0dd01c6070c0ef80c5291e4e3422b8f57197e4cdc03080cb269a4e4c0ed86d50d9251549628354a69b3d5c65f81df018a039407180dd01ae1c8438f934d08ea4ccc1f18f00a72703140ef948f271a3d5c0e18061197e4cdc0658785113a21bc9c98f651ec23c549e08f630e72171c2dc5393a72603140ef948f271a3d5c0e18061197e4cdc065878111821f3c3d0845701a2038c1c78179002a09bc14782f8a78303140ef948f271a3d5c0e18061197e4cdc065877f117e20ec07280d70e421c7c7b08f1508763d8c2bc85c71ebe13249dcc47708e14ece78a819b1d694e4e06281df291e4e347ab81c300c232fc99b80cb0f0a2274405845727660e3c9c953b38332077ca4784571e2a0674a3a8e8aa72f11dc264539580c205629c9c1df291e4cdc0e180d101c60374107824d06661a141d9538581a24df607182f8a69b077ca4780c526832b74a128f0ea673190c2314ba78e421c7439c8579174d4cde15d94c6a6671e0c458881f07ae00e40308437297610a295fc33304993d5e65f84b309623f4276bc4751ebd340e2e392be97cf500c41f467780c22f9a22bc67708ae3da25f3c52702b24bbc216445783be19dc5f393c108ae3dea676c6430e6a347a64ec2bb071e005c00c817f08ba09d25f3c0c503be523c9c686771eaa0aec0e1806101961e1444e880b018a19dc77d81df0386039407180dd01ae115c7bd8f79291e3d5415d838f0e421c7438f87230e7234341dc857906663dcc23a875f80720932399c5270e72340a33bc1df08ae19da343c0610ebd19de33b80c503be523c9c680610e421c7438f89a917ce3c7477f8fa31eb23e840ed8ee302261ccc3434be797ce077ca4789a919da503c0ef948f13522f9c67680c5271a070c03080cb0f0a22744058ed70e723c347b1838f19393b5e06281df291e4e344d481c300c2032c3c2889d10162f9ca5f83b699db03140ef948f271a070c03094a11fa24ccc0658785113a202c64ed4bf07652f9e03080c503be19dca4789a90786523c9c687210e3a1c7c78e8eff1f463d647d081db1dc6044c34386430af21d2470346878386513c06587831162207c9c283331f3219fe29393fe8cef077ca4780e501c61c7438f86a3135219dc1e083c71f463dfc10781df018a3bfca47938d0386038c06e8061049a0ccc1a48f991dc612cc9d9467783be039438f871d01c61a8c0f083d10d0e2f9ca4789a9018a4e340e180610cfe19dc107933903be523c06294a11e1e070c07180dd00c209741268f9106660d241d98ef32982202233bc1df266203140ef948f271a070c030867701961e1444e880b0efe22fc3d987210e3e0ccc1db83b30cea2a046a4817303cd19fe06281df291e4e340e180611dfe3e8c33b80cb267e1e0c12e8c9c8cef1c7438f86770cfe35a25f3c0e50e3e1c7407186a305c60b846768be71f4533b617082e30e462f6c17082e301ca1c7c38e80e30d4603140ef948f17ce5282343c1e103be039438f871d01c61a8c1e8948f0e461a1c76b8d6d19da35941348f651eb23b9e39c8f629daf523c38f872307820b749dc8f588d0f)))) (q (q (ReplayFast.packedGroup 6 0x26403087210e3e10ec9a6867317794d3621d809900c21c8438f93989f5702340e882bd1f3e3e6403080cb0efe22fc41d87831162207c04c87210e3e10ec3548bbd899e132c2d28477084e0f5c239468583a202341c78bbd058e1a145de82c705764d9403080cb26de1dfc3c187850e7222fc458889d1076207c4058faa977b2ef407c934d1f952ef615d936500c2032c3bf87830f0a22fc458889d1076207c4058bbd26de1ce47d5c3b527ee1c743918fab1eed4fde38e871f0e46347c390809926ca018469186730d5a3dbc21d9399a8ae10b41eb85a5272f4e5c239536fa6ca0aec03080cb0f0a227440587831162207c3bf88bf10761c743918fbf1ef63f2c1e283b51f57348c1728be0977b4d9403080cb0f0a22744058bbd0e720ee41999472977b4d9403080cb0f0a227440587831162207c3bf88bf107601b47df8fcb078a0ee41da833307762ef43078252977b018406587831162207c04c87210e3e515c1eb899708e9184e3098bbd1a3703e47cf4bbd804e4d9404681d1071a184c7d182bd00c2032c3c188b1103e1dfc45f883b01763e7c68d808d03a20af403080cb177a3cf268dc3c51f312ef67cc878710e2227c15e86152949184e01386c90e3e02ec368862b071a0744046871d0e460e3c309873928d125e61f18105093d184e30980f91f95184e7a882bb0d921b44315936500c2032c3bf87830f0a22fc458889d1076207c4058fbf26ca184c1e28fca9037206c23a43c580c210ec1e246138e3a1c8c68d83b904822f821e2c0990e421c7c2d885a7084e13241eb847708e50e361c683c5291e3d621e2c027071a3e8c05d809926ca074404687210e3e0f1430980e7055e0b1423a8f991e7a3da41f1861501ee0964a198f948c270f1405d871f013250ba2bbc71f0cea19e49ef817317610f167ac838d81760264390871f071a039c157847108ea11dc1eb8577291e0f122bbc0bb01321c8438f838d01ce11d401c82af0e4615dc162828b0c261a1607b93988c27009c364871f0e4202ec368862b013211d41f1847126ca0744046806101961dfc45f87670c261ce4393871d0e4a1c7c391849f0166528c38e871f1779184e0308f511f7e3dec7d98259008610dc03c457781760264390871f071a039c23a83d708e211dc15783c59eba4fdc7b0438d8176009c4cc8979291e3d74a479337013215dc2bc87210e3e3d841c680d51f550e36a478f6126ca02340e88061266e032c3c2889d10163d9439c871d0e460e3430883c51ea91846a4793370d0a0ed21c6d48f1ec24d9404681d100c24cdc065878710e2227c3c2889d10163d9439c871d0e3e0e34a52860f0c22184c35e88ab1146224c9b78f550d5a192c71c536f80da094c199936ea94b1aa4346499981ee03b407c8f611eee527474f4979804e1c7c05d80990e4625e49b88998a94705cca34cd1f1a3619cc6915451807e029a5decbbd177219cc5da49998e72009c9b2808d03a21a2403080cb0f0e21c444f8f5d1e66185434686a91ec125e604c871f0e4625e24cbc0d505f50f0e4cc8fc48177009c2bc83c301763d7c7cd85791f823f1438e8723071e1ce4a2882c7132d51462bc8fc50e720e3c4ccc6d10d921c74391862b27ea346a05dd365011a07447e080f900c20abc065877f117e1f7c06c8fc5289a0b147cd8f491ee61ab412c80ba878715e47e080f9004e3f149b281d1011a0184a28945b1ebe0af40658785113a202c1e149979ee60f163568d22878703147cd82bd03a21c74391838f0e720f144cc8997076a3c94074810b07863dcaa2dc71f0e465292a28c4b9004f1c8438f802728a2026425b84751f760f8c7d78043086e3f1c046806101f21294a0e82af05920b3c7bc8f4f1f4209640e781dea8a3009c7e1808d00c21c7438f8fc701f2128ca2880e7055e0b2416782cd1ef23d3c7d08f6304b208340e78cfaa8b31f7c05d54518e3a1c7ca2886a2a8ab128c03083dd28a9515e0309455887610a2a28c0271f863f1c7d080271f7610ec1ee80db094603e404680610e3a1c7c0e7943d1ec60aec06587831162207c21493338c1e1a7a22bc0f701da3a3a013c027055e039c06c85790e421c7c22b8f991f363e7c7d5c47108ea11dc1eb93f688af009c16782c9055e039c06c857903a20234390871d0e3e115c999847108ea11dc1eb83e3286e3eaa0efc1df0195505e41d84ca9f57074404694171e9a3ddc7dc8fab04b203dc2589433886e1a1aa0bc1d1011a018407c84a727ee3d147b7820d279f09643e1533380c21c7438f8fc11ee63d2407c84a7041a096467dd4370f8502ee1e182ee804f50cc38e871f289e115c15d93330af20744013808d00c21c7438f93eb1f82044c07c84a701961dfc3c08783117e2304458883b0f421f3c40f81790d463f0425380f901b6038406a8fb5087633ec05d826e88af15e4390871f2792115c04c84b7005a11d29b5ce9b055a3a061488e80a66701ac013871d0e3e115c15d944f0e3a1c7c351808d0af23f0407c81d100c2129c06587831162207c3c088c10f9e1e843bf88bf107601ac06280db01aa3ed421d8cfb04de02ec0bc810d002e109c76bc51f02cd33ee030820b0032083421494bb1e9102ee0cc87270e4a0a3c67d80b50176015c24a4cfb9f82129c393871d0e4a1c8c24d8e9b014233ec2d384c888af15e49e49421279e) (q (ReplayFast.packedGroup 6 0x2f2621280270e421c74391943d1f8e3f2c39c8d0d071e2f220c9c0270e421c743918fd10326526e1c787371a1950f607380e1039e1094013808d018a018436a86c9096e3f047e38f4d1f720f7415f80cb0f021e0c46088b10f42207c9e493cb085e3bbc28f94af258a0d4c0b553c98e3a1c7c99953c1918220aa7e7c097058a03a27d9c09908e11dae030843b27911096212876b1f313e9e2538fba8ed71dac21280270c223a6639086d10d921c7438f8fbb1f7e18ac39c8e011c0e19cc705482580c2032c3bf88bf0ece01e400387c28ed710947cc8425004e01843b5882499e71ce464ec5c50b7116f639c85bc904b009c390871d0e463eec7df87391a1a0e3ca468f5c8ed7073c25080e701b6023438f8723096e3ed47a282bf01961dfc3c088bf11821dcc3d087cf10561dac22f8009193a3d741c682891d320a3c053476b857e035406d808d08ee11e423d8fa71d320e3402b8f5d299202e2212c027011a018439086d10d921c7438f84a50876209430886890c5610947d08f3d1f46074430a80cb1c0237f43bf87830cea22fc458883b103e133c2d493c8884b2094308868908761294013808d02de031403087210e3e073c06587810f061e1446088b1113a1e8440f886f2792147c3b5810b084a026423a802d006e03a41628167278110963c188b1103e1e04460882b0d921b4431584a5004e0234212945719e64fd430a845f267211ec799838d1d0d33ce25280270d921b4431584250f022304415843b011a1c843918fd11f8a064c290845f071e3f3c23c8cf308923eca212c7210e3a0f742128fc31f8a4fb639c8e008ed7129421d86110f0622c440f8781118220ac3bf88bf10761d9c01387210e3a1c7c3b5943d013211c423a847707ae132c9f69456a87b10ec2528027011a50f4a2b93f50c2a118c7a78f130ce64ed23b5c7270ba6009c39087231fa23cbc0c985c70ed550f60308f22a793109c21683d707ba51a49fa8fc4904b10ec2528027011a018439086d10d921c7438f88251f423cf40e893c91f461a243158615019638046fe877f0f0619d445f88b11076207c26785a908594f2607384a5004e0234030871d0e3e12dc7cd83dd272e4ccca2a5397903a207c46088b110561e0c22f80cb08f60ae474a838d1eb1209621d84a5011a031403081cf104a1a2425c80cb0efe1e0445f88c110761e84a4d851f287a529c07080db0e421c7c0b393c9006e16fc9cb54a781c2009c06294a6a87b02340e7806101961e1444e886f0f0223043d080e701b6009c0b7943d2781526e3c188b1103e1dfc45f876708761294a3dc061293520960e780e701c2036c252808d018a018438f8723104a147ca5880cb05760afc7a78f330a4e0a3476c803502cd4f2606a80e10daa1b240b5820707960d4a412c4b7039e039c06d843b094a0234030871f0e4652d406582bb057e4f2479983dd071a0a242138e87051e209423d947b28a152d603087810f06230445887a1103e529421354b1896e039c252871d0e3e1e043c188c111621e8440f94a52666515aa57c0e1294f059c9d9c1cf01ce036c046871f0e4600d40868119051a05fc0bd838f276552960e78027011a005c1ee817f071e4f22a51c0cb27420562a4ec0cb0efe1e0c45f88b10ece207ca4dc0770012109a676c61519d951a6390871f28b3026423a54338e3a1c7c3918d1f0cf233b29fbc747099d33b63918ceca7af01840378f551e66096430a93d6a73301b416380e8a6df3a7c1c68f60a6af110426446118e3a184211fc71d0e3e08fa7d7c0610c1e1f0c12c8f6e82e3073c04681709f57035468cc0e705f133b69ef8d18847f0b3c11f498f84b21a1e19e93568d0b0ad415f8f368c27018438f87231e8a3d747b78097059a0a3412c820b0489184638f949a82e3044c05dc33d27fd009e01380bb02e21a1c7d08613011a073c1c78fd1057a1a147dd84b300c2032c3c188b1103e1efc4c786111ef233b47e38d1b8e3a1c7c39186ad1a461a0c68e4ced80c2032c3c188b1103e1e0446087cf085200641ec826f1f5e083c305805d13330a3c11946118d0a3f447dd84b3057a0184065877f117e1e0c458881f0f7e263c0368785113a202c3c088c10f9e20ec1638fc70c22515c307824f04a6082c19982750d060ee2308c2c7057a0264390871f07ae006423a847304ea035423b86110cea132a4c7cfd1057a3eec25980c500c21b4436487231e9e18ac10686150492263c2168333067a147c0b58ef08d0f009c05d8fd102e23eec2598099011a3d8ca268f4f058218544cc8fa1039e1a1a4ccc0bb1ec603dc4cc82c51ef11a1e04c944d1e9e1a147dd8ced0d0e09647bc46858d0a3eea676c099058a50f2342c43b1f8d05c605d81710c2703e47e344559e9e3f4436886c90e3e1c8c7dd862b0c2a345a1c6c2c5293905c605d8fc31f42009c05d8fd102e2523c6768f6282e3009c05d8fd1095e02340e780610586032c3c088c10f9e3d3c0b88f630c860e3c106827482e302ec7a780271fa212bc04681cf00c20b0c06581711ef2096435582c301961dfc45f945882e3025c3c088c10eb61dfc45f877301760234030871f0e460b14a4e8289051a3a84147820b007e5144051845502e2006a05dc02701760e3430986851a363eaa1e2c3c50d5a2ef43454fab804e4d941c680bb0c261a147d58fa2977b) (ReplayFast.packedGroup 6 0x3ad40208add00c212dc6838f631f4e4f1622e93bf8876149c03b842727734db43b34cf3804e0314390871f0e463bfc7ac809519e53d5e308936f0592009c06d84b71eae3e9c6838bdd057e3eba9b7c0ed01f24dba7d7c09109420b24013806101961e0c458881f15ae3c247e393c904724f2c7774fa7804e0314390871f0e463c146798f5c9eaf009c06287210e3e1c8c77b8cf31e65341e01380c50e421c7c3918f071ebe33ce9e2819697bb074c0eb8ef104723c3256bc71d0e3e2636999898b80c202443b19454822b3cf47d187210da21b2438f862b1f3218546fe4027822a03e407680f71eee3e7c9b7838f004e1a9e390872315ad0a261e08ce4822f06640ff4115822a3ee408b81152971064ea379492822f04547cf811703260454013838f0e3a1c8c3908d0d0e3e34249df8fca822f04547ab811683270454a58808d00c2262c0c98117291e26a4065878111821f3c3d08f571f3e0454013808d0e421c8c1c7898d02fe05f400a8111033209bc14782911d9a3a7c11f805901aa02d208bc117022a3ee208bc115022e009c36486d10c561c8438e871f1e9a50f47e541178512262c08a80270e421c8c7a681171f3d0a264c581150e3e1c8c7a68f611f3e0afc04b82cd051a0a240e7820b051e1a9a4c5c11503263dda08ace9902291bc61c7833d1909045e12c8bdc822b262c7cc8115022d1a9e046806101961e0c45887bf004e096499f8243066651ba08ac1151316009c7dd8fbf0c271c8438e86ad0e72382a08bc19313163dba08ac98b004e1c8438e8723022a523ca5a4115a962262c7cc898b19e619c40c98027011a0184390871d0e3e1c8c15a80cb0f0223043d08613071e3424686817f002a045c08a86a71a0e177c3788ee78c2e3b5e45388848d4f3ebc7a2461383260234030898b19e60ad4065878311621efc76b8f5d0e3a1c7c16686a70c1e184a76bc193011a018438e871f01ce52c47a28f99057e0964065878311621efc9998f4500c24f343094cf383263dba4c5d4b113163b5ca479393004e064ca5e8cf30876023403087210e3e032c3bf8781117e230441d882b1dce3e8c7ac86ad2672280426593b91f353b9e4c58ed7291e4e4c046806101961e0446087cf0f421dfc45f8767004e064ca5e843b1dce0e3ca634ee78e421c747734ed78326262c6798027011a018436886c90d1218ac76b94a101953b5e36486d10c561a2421d877f0f0622fc4588767103e1efc3b58ed727ee32fc0358fa6a7ef1ab49eb4fa78a3e03140308f51197e096403c800704860ccc0b54ed78d921b4431587210e3a3da479b8f7b1ef227be39c86151c01262e679823f296210ec0c9808d00c227bca6780cb0efe1e0445f88c10ece1e843e7898b298e0e3c79e825900f5262e04680610326533c06587831162207c3c088c10f42099401380c50e421c8ca48898b02fe043400b8113084e3b5c76e49ef83263e9c4f7868505663cf24f7cfa719e610ec04680610e3a1c7c06593f728420b344f794a4a7ef023438e871f1e660964a1b88249f4f064c7b48f5528420b34a604cf3a962009c0c98cf3291e3e9ca5e93930876023403087210e3a032c3bf8781117e23043b3883b0f421f3ca5d94c7071e3e8c35693f71c15531e013808d00c21c84391817f1a16001400a807905c209baa5ec7210e3a1c7c39194911ef634249df8d0ca9771c8438e8f591eaa3b9e7b286ad1dce382a7d3d4b11f4d4dc67bc85271db93e9e25b80e703260234030871d0e3e52ec25b8cf3291e039c0c9808d00c21c7438f8f591eaa0ad47d34cf38326009c36886c919e618ac9b894a1839e07447d193d70d5a3de29ebc7210e3a1c7c7058e030d0637fa9b8c19319e61a249b882650876009c9eb94bd29423d3aa5ec6c90da218ac39087231e6e52447bd86151a0d4f5e13281930d12009c9eb94a11e7a52dc7a854a1811a0184065878111821e843bf88bf0ece009c0b78259104a01e430a80051f4652840bf53d79ed252dc7bd537183261c7c07380db0e4605bc21d8cf326e21b24368862b27ae3d92679d4b119e52f761c78bdc99e7039c06d843b0e3e1c8ca5e937119e553060c9808d00c21c7438f86851f4d52f625b80e703260234030871d0e3e52eea678fa781964ccca524cf381ce064c046871d0e3e3d547ac8f33056a096499988248327064c1638cf309423a64a0e8fa6a97312c47e354b78e421c74391838f0e723432679d4b719e63f1aa5bccf30326523c01387210e3a1c8c7cf949b1ec14ce61ee9338a8471c8438e87231a1a34142d48cfe99e752c4a5b8f990326523ca119393011a01840658785113a21bca5b80271f7e33cc7dd54b7a962064ca4794232726064c163806d011a52dc307820f049d52de03080cb0f0622c440f877f117e1d9c21d8f2328ad52d67cc8f5d29363eeaa58c1cf03a23e82a11c1931bf30b1ca114df38e4e07842e385d30e421c7438f87231a0a37e46f9826b075a3d62a52c7831162207c3c088c10f425154a2b94a51f353e9e9b28fc69d3312947d347938f26032a212c2b92685064e21281931f3d2f267d18f3d0e421b44364871d0e3e2f220c9c027032652c49b28fd109663a62a58c4a10c212f26315943c832710947a68bc90c22064aa53c19d174d064e01387210da21b2438e871f0c563a640c9943d8c2a37f470086751bfd))) (q (ReplayFast.packedGroup 6 0x3ccc76d833d02ae1e6444e8785019603d40768f1526f23a2a3b5c02717ba1c843918095018a065c086823900c23d947e88c9d011e4d943cc889d0f0a1dac0654d07a91a379222ec6c9075a1b4431586890972009c06280610e421c7438f8bdd08ba026423a803707ae0f8c9958f011e1e3c349f8843709661ce42148a35103e22c43c18e990195117636483ad0da218ac34484b9004e2b7406286d50e3a1b4c758845d1e4608e47d3835b0a720b1467f808f1b9e190c9fa8fc31dda1ce46834dcf8e421c8c04a80c5032e043411c802717ba3bcc65f8f51067a4ffc3b5c0f501da373a22ec3ad1d62009c5ee868909722b7406280610e421b54364872301f23ebc04a8239032e3e9c1ad810d058a33fc22e808f01961e0c458881f0f2e1dac64e8527271d3ebe07c8eb1004e3c3c77b8f070c2a262a7d3c7270e421c8c7d74de5804e4d0225cc3ad004e12e45ee8de5291e4cdc7dc80e1291e3c8c11c87210e46036c0628197006a0434250946706663a647e38eef1ec2149c04793fe9e47009c7844de589723ee436483ad0da218ac25c80270e3a1b4c7e58f091e9a3f1c30a82390e723bbc29c8d078a4e379267fc6c90da218ac7b18dd519fd12e625080e101b60eb401380c500c21c8439180f909722f74683948f266e19dc11c8197006a04347ae8eeb011e032ca33878306664ec2683c02709722f741d6868901f2128407380db018a0184390871f0e4619dc11c8197006a04341468f5d1e8a3bac047833d273932760308ef3177a3d423afc4a101ce036c0308d071e663b6c048833d01964e84a044677804e3c1225cc3ad193a08e405d80e10e421c8c06d80c5032e00d4073824f28ce0ccc307871f051a4cdc21d80f90942009c0308bdd09721d7c04780cb0efe1e0c45f88b10ece207c7918428897312e40138bdd0e46039c38f80db0e42031464e8197006a0a3499b810d047203e425080610cee023c065877f0f0622fc458883b103e1e5c9a681571de119de39180e70e3e036c39080c5193a065c01a828d004e2f7411c810d0cee3d8a7abc1d31de63bb474fc6431db52ef619e8156817708e436a86c906b61b44315872301ce1c7c06d8721018a065c01a828d266e043401b9363033210ec07c84a1004e2b7403086d317ba12e429c847308ee117405d875f011e032c3bf88bf0ee620ec26584c90b7e171ca11826901522ef43398dcf9e5e4de47524bbd8e421c7470085a91b9d11760138bdd0d921b44315933700c21c747e88f631e9e3bc40478615041a0cf49cd8cd481774cdc21d80f9004e2b74030845d1baa023c065877f0f0622fc458883b103e13245de85a51de602ec7a84dd59eca1854799445d8d921b44315933701f2018467f808f08b933fe38e8f651e663b6c39c833d19a9327607c84a1004e2b740308f0f058633fca47938d284a2f7478680cb0e721dfc3c18785117e22c444e883b103e21bc5de8c9c99ff009c78787210da21b2438e862b1dee185478693ed131b009c7878ef70c2a1b24368862b058603e425080610e3a2f7425c8f0d0e7228d422ec0cb0efe1e0c45f88b11076207c9a643ad804e031439387210e460b2474c83ad1dfe3e7c04a9363032e00a408d8e9f004e510c77f942b00c2128425b8f9b1f423e641ee93be875b1c7c38e82c90d46117474c8027018a1c84364871d0e461b4c06d84a1096e2f747d3898d1e123f1c7e08239032e02447778539021a149c6ea8cff075a3d5a7d3c02717ba128407080db1d320b2406280610e421c8c7d38f05011e0aec11c819701963bac086878311621e5c0ab93cd067a3d124c6c02717ba12dc25080db08ba3a6416480c50e421b2438e87230da626346838f071f86023c15d8239032e3bb429c810d0a4e375467f8f5787564ffa4c6cf57291e009c5ee84a101c2036c74c82c9018a01843908723131a08e40cb8035021a093c30794551316208415d889d1ec63b6c3cc93c6931b3d5ca47802717ba128474c82c90e3a1c7c77c82bb13193d5e0138bdd096e128406d8e9905920314390872326de3d246838f071f860afc0478f56a6df009c5ee84a101b60b2406287210e3e1c8c9b78197006a0a349e282bb286f0afc79953c59d320b2456b536f804e2f742508e9905921c7438f8ef7057e263222ece990592009c06287270e421c8c22e8eff1f3e02549b181970052046c74f802728863bfca158add00c2128425b8f9b1f424f147cc4faf812a4d8c0cb802902363a7ea1b80e888bb3a6422e86109d33009c06280f501da03e47948e9f26f23c2222ec02717ba12dc25080e101b63a6415d808f0592031403087210e46032c3c188b10f2e11749e6936f1e123f1c11c81971f5e3bba9e6c027018a018439087231e0a08e40cb8eeb006a04340ab833328cd4dbe01380c500c21c843918ad71e0e3f0c11c81971dda3ebe08693c688bb3a6404782bb004e2f74250806101961e04460875b096e036c164845d26de3ebc7e0445d811e009c56e80c500c21c843918f051e8a3ed40cb820d08ba043408d801b00823b1a9b7c02717ba12dc25080db018a1c843918ad71e0e3f0c7a48f578472065c776810d0cff0cf433f4e998592009c06287270e421c8c9b78f57291e3d8477c8e99012a4d8c0cb811b279a4e64a1bc105021607029e6c0271df208e476d87210e46025406281970236) (q (ReplayFast.packedGroup 6 0x3d8c78a85790b8e16dc28f94ae817722743c84027804e031403087210e3e1c8c1d680bb1dfe3da4a2180950472065c22b8035006e04341e28f9b08ea11cc7cc80e7094212dc23b8cf3051a4e4c7d18fa1011e07543b580ca878b009c05d94431dfe1c843918095018a065c0868029006a0eb422b8add01220f1479e948f1eb212e43218fa3059e08f422e847180c2032c030878311621e5c9bf43c5804e02eca2183c508bb07547d043c5875a02ec7b480271dfe1c843918095018a065c08d8ec108ae4ddc3b388bf0efe0acc0488061019608f62568fa081770eb4013845d0176523c25c823f17ba1c7c3908099004e031403086c90e3a1c8c369823d1f7e3dbc7828f5d01ee08e40cb808f006e11d423984a108ee032c7dc8fbb0a721dfc35686130e7222fc6f7883b0b4a133211ec71f0e42026406280610d921c8c3698471078a4d8c0cb8457006e043408d847508e6128423b85390cee1a243b580cb011e022c76d8f631d164de411e476b80c21dfc3c188bf116220ec3cb87331dde4f1c7e3473388761ab4265468980c23d947698fcb011e0104a3046778332009c56e871d1ef23b749b88eb91eaa3dec7bb87390e660104047843b04d2522461c80b31d1d0f160138061078911c6013806104720f1677d938d1e1e03dc25980cb0efe1e0c3c388bf116221c441d881f113e009c78784b31df603dc7848f0d078a184a11fc4b7047d02ee0138bdd075a1a1401380bb1ede3c147a280f70472263a05dc3ad08ba1a1433b871f0e42026406286d50d921c7439186d308e208e40cb835b006e11d405d8eef1e9a3f2c7e38539067a1ce42938cbc88e31a1433b802700c23c3c77d8ef727e212cc07b8259118611c4a3483e31e0210dc412875900220912238c0271e1e12cc9f88ef70e421b24368862b08e23c244c689fa8cef1c7c01380c500c21c7425b942128d200dc1f1932b1e023bec7828ef71df2010c21b80f704b201e43b388bf0f7a50e222ec7931f6a117433b8793004e2b74a478fbf0c863d7233bc02717ba0eb422e87930d1219dc22b82390ed62b5c7b7476b88ba1a241d687930cee08e436a86c906b61dac3cc84ad095e3f423ccd431051e02443908723012a03140cb810d26c6066422b823900c2032c3bf8783117e22c43b98797193a1e643ef94b301460a7c74347df81220184065878311621efc3bf88bf0fbe1dcc147802715ba0964175933f0ce651bc3e1824708b2001c19e80a7053e39fa3ccc0611dba2ef479b476b9e461daa3c9c45d075a009c56e8793291e379411c84571eae4cdc3cc49798782079a3cccde50e421c8c04a80c5032e043411c8eb1004e2b7403087990122032c3c188b10f2e25e44d48643197e05624d4c061278e3d8a4bcce9f1de51e660308f5f1dda3f0c047852729451e4e0138bdd08ba1a241d68979012a08e422b87210e4603140cb810d1d6201844f880cb0f0622c43cb89a908ba0eb43448979047227c43908723012a03140cb810d0daa1b241ad84571d621e6467d9431051e1e4a4f8c6d30d9214e4368862b01223f147768fc327ea149c4f8479384b21b24368862b00c2373c99f933d0c2a4f7c1d1879299f73dcc9c18edd26e202449ff479992f208e422b8eb100c21e6467f876b1ee6023c10693f5279d25e636486d10c56009c7878ef70c2a009c77d82590e3a3c3439c8c1688e3025c01380610e3e1c8c073828d04162f743e1445d88ba08fc1d684710cee08e422b86851ede3d144bc898f931e3baa238c45d047e1174238823912f20eb422b8685283a0b343cc8f7315af3d244c78eec92f3009c5ee4457818a03d407b93c308ad1e661ee84ab01221a143908723012a03140cb810d04720184065877f0f021e0c45f88c111621d9c3ad87970f7e1e644bc89a99db24ff40ac49798e421c8c04a80c5032e046c086823900c2083400d80411d723a9c12c833d26851e663908723012a03140cb811b1eaa3ad49bb8f3288e311740138f07047e0eb40138efb004e3bdc12c941d059a3be410684ab01220ad407b80610e3a1c7c5ee8cfa88bb0eb401380c500c21c8438f872301b6038407384a11d322f7422e8239032e00d4086811b051a12e42388f6f1f6a3bac763809101961dfc3c188bf11621d9c3cb937702ae4afc7a24471875a1c8c07380db0e42031422e8197006a0384238875f8c46093a25cd4cf13523d52238c72301ce1c7c06d8721018a0eb422e8197006a0a3408d810d0472009c5ee8e9909420184342875f011e032c3bf88bf0ece12e42388f731e924ddc76444b99d323d3476693771eed11c625083ad0d0a009c5ee8e9901ce2b5a22ec02717ba3a6425080e71df63c1c7848f05056a2b5a1d6c02715ba031403087210e3e1c8c1d6845d1dfe510c7d18095032e50ac01b8471011e0af43218f9b08ea3e642508e991f3e3e8421d81d5267511c622e8cf3058a3d6222ec3ad018a1c9c39087250e3e12e422e948f058e3e9c6f2809908e211d44bc939888bb12e401380c50e421c7c391845d0f32026423a8f05006e065a3ccc45d075a1a2425c80c50daa1b2468382391f4e0d6c16287210e4602540628197021a08e40138add00c21c745ee876b1e463d747dd8f491dda083439c833d02ae1e6444e87c119ba19cc1244f238e421c8c04a80c5032e043411c802715ba018404884af0c86) (ReplayFast.packedGroup 6 0x3d547458f151ec606741e0857917310a2601387210e46394c72b8e4b257a0e3c144417d818a11540be8f33071e1e443788f371e663d3439387250e460ab424d8e8708f60a44615479182fa3ccc1c780c51e6e1c8439183d11e260f04a008ce482fb031422a847502f91bc602592d88d4f012c034935c88eb013c96c417d818a115434283d102fa11d203fc55d00fd05f60808065039e0234353838f041a1e443c088c10f421f3c137828f27c21bc40cc817d02f2044c9f547918f223ddc7948fc701f652b23c8c4a3019603fc07e8f168de3012c080809300d21c9c36487250da64f8405c81bb27ba125408c844b27011a9e39385d30e423d5478a8f631ec20f042bc85c71a8d11d606283d10e4e1c9424d81bd0e4a0ab439387210e46174c353838f08ea15e45cb8cf71a0a339461680a103ca3a0a353c7270ba63d547458f151ec63d8423d83c10b8e34c222ac685039e02340138e4f1cde394c72b806501fe128c1c7820d01961e0446087a10f9e09bc14782911c7e024c02a8115266a040c72180b5022206640bc4115871e1152062c0c5022a3d04a4693408d13013c97e467f804e1c8438e8e4f1c8a39e495e8e75067a19fa308d4a71c7d11d63918ea11e5a3f1c0ce847b1729115639385d3004e1c8439192bd1cea39bc72585c71a090e36390871f0e46323464284591901045606280e50c220e347cd8fa3022a190ca468f5887874f2c7d0411581ca184408a85791f410e3636480c501ca1844368862b0daa1c7438f84551e923f149fa86f101ca18447e293f50d921b4431587270e421c740ed8fc30e720f0c700838f02e63d7c5da838d0379115606280e50c22034407180dd01ae1c7c39186890d4e11d422a828c8de30d6c776833d275e333a23ac4751ec51a9e36486d10c56009c390871d1c9e39e473392bd13de39d2062d48d01891156011807c875b4f8c05340c5818a52c45ee8efe818b11541d693410d92009c368871f0e4618ac0628e5f1f363cf47cc8fa300d204243de40c58d920eb4368862b08aa4d0436a80c506b61c8c1c786a71e923bb47e293f5067a322a353c455075a4d04344c38f0d4e15e43448fd088ab0eb436a86c9018a0d6c7ac8f331db60cf422a467f8e72331222acf650da21b2438e8f5d0c56375439a8cd4875b1b5436480c506b60eb477f8ef71daa0cf4364871d0da63c1429c8f0d0a4e1cdc65e43ad818a115416486d50d920d6c1d6938d0e421b4c9e88611094214e422b867f1f363cf47cc8fa11dc63e7c1ee85270af232cc19c8f7f180e09042179397258a1daa33fc6d30d9214e43088723071e19fc35393eb0de23d247da8fc3067a149c64147879db20cd477046f18da61b2429c87270e4a1c7c39193eb0af23d3c7dd833d191a320c22c852519023f3424d849500964b5233fc6d30d9214e425093d10e4e174c3c893eb0de2044c7a48fb51f861e1c33f47918e421c8c64294231e9e0cf477846f1894215e49f58f4f1e5a3f1c089833d01fa4e7222bc6d50d920d6c01387210e46393c7228e5f257a1bc222ac6d50d920d6c7ac8f5f1e663b6c19e8edb0e421b243698f5d0a723d8c29385791965031622b80c508aa4d02263c5cf040d1156263806b08aa1e443ccc79925c91e4603586d50d921e4222ac6c90da218ac263810900d61c7c39184551f363cf47cc8fa30f7b2f2430a86431a2e05cc5d893db00f9115636486d10c560e3c22a8f491f6a33b47e24455871e1c7438f87230f7a190c68f873908a91ef63938fd10af2174c3de8fca8fbf50cc68e47bd8e421c8c1c794b71a0a171c79746898c861152263c0270e421c7c3918e5f1cd639e41c78643257a3422062c611018a042c03580270daa1b2436984c70f7a391a263c0c50216115c01386d50d921c8c36987df098e3e847a78e75071e1e4c297868907960d4c7c7833515691f7e085806b004e1b5436486d31cd61ef63c9852f0d121e461e583530f220592344c20725ca15749ee44c7a7a21284062845700d60eb49c685790d1223043c0881d10d6032c26387930a3e16dc2df92db0f334f6c997479380d6059c3c8c021265d131e2bc93d10942042c164806b004e1c8436a86c90e3a1c8c72f8e6f1cce0e3c1ee8d0d098e16dc28f816b25860d4a263c5a9098d1a262bc84a100d620ac3c886891f3e3e641ee845f08f6117474a47918af2009c390871d0e46526c72f40c5875a1e447848ef501fa031430847918c22115c1d680c50ed61e1c3448f2d01fa3f1a3c3cfc101fa3c92263c4c7084d1dae7cf80fd1e391a262bc87210e3a1c8ca4d4677804e392c07e8e6e8c271c8438e87390af22d3a23acf650da21b247ae862b1baa2e12043c051010d115e0358f5f1ec2128c7998065004e394c1d6938d08ae032c0798e8b08bb012c9ae44579ebe3d741ee8ef91ec615e425180271ca64e343c088c11056117c23c847b1eb63a2c028935c875b0eb415d82b91e790eb6a1b8f58818b4f44250938d01961e043c18785118222c444e87a10f7e202c06283ad01aa0f1616482fa875b03540358027075a0ccc1e284571c8d0f1606a806b004e0f1472f845780fa00840b243c581aa01ac013816500424ecc03e92bc875b0eec9e883c5270e0eb477b43c5a7a23cf41d6c2c90e3a1c7c1069333049103163c2889d10de1e0446087a109423d647af8ef91ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b543648355288e064c22d84590cee523c25c83af0e421c8c04a8197005200d422b824d04de0b3c19b94c50c863e421d7c725291e0ab4048871d0e463b8476e8ea71cfe3b6c1de804501e20a449c88c3518520ebc1d6467780fe05bc36a86c90472055c1aa9447018a0f3403e81d926f21c9c39286a3093609ba065c33904ae2f2a03ec07f018a055c03e80ca88af1c9c392849a81971b54364823906aa0f3404a80271cbe395c7228e5b056a0ef419b80cb1796513412b8e4e82af031403f8095004e1c84391815703b2065c0148021265e39ac72f809103b24d8c0d5819926f208e40138e571c8a501c71f8e43056a018c0e9804508ae028c3ba88c10f021cd222bc027051e0a44a188e5282af01fc013868500fe009c33b80c508ae523c25c83d100fe01f4065c0910472009c72b93f91c8a392c03181d307821bc4721810f1cea12b4065877f0f0622fc45887b30f2e07b40ab8159066616940c94735819612b473a46f1804e394c72b871d0e4a50a471f82ad052230d439b8e7488af01fc01384570d0b01f472f445780fe009c22b867780fa39aa22bc07f04721b54364835b018a0f4422b807d8cee1cd4034872700fa4d7406886f08cef046ca2e932a88af064c0b7944708b60244342823908ae009c7278e5727f2391419e81d301961e0c45887970c22390c19783808c23043c0ab40c5818a0b1c036807f0472025439086d50d921c8c30881d90216065c01a946725860d52308c0c500da01fc01386770c22397a33bc0c500da01fc33b8611821218423b5c037083919de062948f004e39ac7298df91cf239d439c864328950316390872300fe025406281d9032e0084014810b04721b54364835b004e19dc03e8e5e8cef1c84391809503b2065c010802902164de40b79447047201f433b426f84de064a351c6a30f0d19de01387270e421c947278e6b1c8a0cf455f845909362ae2062c07f018a009c33b8e5e8ebf1d4c0f64735809a025439387210e46517a378c1c126c5031603f82390daa1b241ad80c484df116413746a3866e0cf479d426f84de325a062c0c50cef04240348611812a1c9c390872300fa4d24010804d2891115e03180651db103160b79447047202540138e4f1cd6392c72282bf03920cf40628e790c86523472940c581220194013871f0e460b2473786770946032c3c188b10f7e0314124820b041a0a3472940c585924f2203fc0c5291e01fc6f5934080ff184422b807e8c2715a42e7461180fe11d4062948f0c22184a33fc0272579184630880c48c27009c3098e788c23083c16785bd80da1d7a257c10b071b0b1c17c428983b603a208ac039083901fe03f8f9b022a0e3203fc11507a20314a478027051239ac7b98f251ebe1e841e0838f00fd117610782328513031408a83d1291e0a2208ac0c5291e4e34a5881151f363e842bc8fa1095a009c72f81091e3a523c0368f9f0ed63e646f9806707ba032c3c088c11056117c23c8f9500a201f20bed41104e90456062948f0d12009c08a8e52818b03140be802708ea391a22ac09725610316062817d1dfe0f4477d8ef507823c3477a80271c8e01a47838a810e4e1c843928f090ba6171c6a384591a62117424d417d82fa115422bc02708ea397a22ac17d018a3e6c1c6cf1d1ed23e842bc83d10e4e1c847cf85d30b8e0f246a3426f8e3a0e341d28cac82fb11540be80270b7905f60be845504de031401384570c2219fc25784751ce912be2578685039e1c8436a86c90e3a15e439c819314120d6c0ed8799011a009c351810303fe081c0cc81b50b7e390c2dc811110e605ec40787a88d471c8438e8a0728b6501c06980cb040e1e142df889d10de16e233fc26f08aa115c23a8613804e394c95e94b71ce905f622a802702fa16f623a8e6a82fb03141dd845504de009c390871d02fa115c3098e4f1e9e01a42bc8739140e11742de461388ae0eec03285bd0de2009c95e8e750e721c743908b4e8b7b12bc3088685039e0234a2d80df01c611d401392bd1cea501c39c80cb0f0a2274405886f076e16f4199851f02d619fa22bc02708ea39e20bec17d08aa076c22b4611804e11d472b4455818a0f44137868508aa3d247b98f2500ca0f0407d8fc31e4a3f140e7808d0e421c7439193650e72032c6a78cf10efe05cc45f87b303d6171c7e04455818a09bc22a86a3018a0f4413786110d4e009c390871d1cf2392c95e8e7507821ce46a7461187a21c9c0de945b01be034c3098727037a18447978f2d174e4eb4a0d46138e3a0f043de86131d42067439a8b9a8f7b1c847e88ea50af206745cc4611804e39e472586111ce91a8e7bd86131ef109be38f826f012e0b34a17426f8e3e1c7413785b381ca038c35144578b6611d422b45b3804e11d4729426f818a1a140e7808d004e05f47358f491ebe0194106838f0f7a1bc47af8f730e421c743928723055a3a6c14880f1185a09bc61787cf11821e0406585b31f851ef67af838f004e39ac7b983d11e4a0f043d0807f8202012c390872319ca1c7467880271cd601a43938fc30b62169c6718ce700fe17423d0cf5f1ee61c94391936a8f231e140654455818a0f44144c2890d4e1c9c3928723055a06f422a838f0f221e842bc8f2d1d023a823d0c7210e46339461683c105223a0a3c8c7210e463c5c7478f79033a15e45cb44558e42) (q (ReplayFast.packedGroup 6 0x38c0ff4d05854e1cba67fc2bd27b133ee1c781cf02f133de153865f0db208542f38cf3866208d2676c5ed0cbd339e2ac84dd0fed33962e484c899c70f642134ccf8a3e059a662cb97083532fe2f3865e9967028c098878f0eed2ee65dc8424995b00fc03a4c9d88fe029264bc41b0cd24b8a646c0390469322e2e481e8990b0ca411a4c8382b24d641244c818c161c6431f4c7d8c1e18f261cc60d0e5d30be01c8418985321d43c48767293e30a2616d2e9046530ae38c856e985301e40048426984f1b7c3974c238b86148c0f48ea902b10576293815c984321d4a0b4bdd89ee04ca345c8710d15045e07b82b1011e0a4401f811697a30e2c0bc4bcda80601e25e4c75d0fd127c64f887d0977b0f642144bb98f821fe41b94bb7907613225dac60b0835215642a88aa976352a41384ba78cce0ab25cdc0a328ee09c25cccb950e5d2e5e1f383e50db92e5602a82ab092602e25c2c1d110e92b76382873a95af1fd43f44ab585561cba540c04d25ad28260a6859f0379281e9a5876f00e927ee1ac816693e3502c21249ef8e3218f225cc05309710d66386835286a30d44367835888e301b423843ad81160eb23e1c0650f851cce07f8732931712ac4c5475980ce1d62462c08f2905230607c9356917f129c9da48b981224ce20b8c2bf02e122c6033940c8f1b04443c648af81165222456c05925ed18460e386109153071c9ca48a3894a515a450c08b28a1227e02c941480f3018403c407580c201d203bc06100ed01ee030807a82f302340bc424380ca090a053c08b014d02ae04580aa84e3023c138417b811a05ea0bfc08d02fd10ae033842a8853019c21440a38116028a230c09108c1109e0338426885f019c217442d80ce10b2124c065049109160328244848f0194123415d80c605720acc06302b1056e031815a88bf024422f40a581160292054c08b015109d6047827488c702442314273811e09ca44ec06b2759226645c88a8910f22e444348539172214a43dc8b910f5006e458801a90b322c442c478f91621e3a43ac8bf1d591d5e45f8756905322fc44c4811917e20a2402c81110091fce40887f28fbb20443ee47cb90221f2a3d8c8110f61219643a886490ab21d442a484f90ea213a41bc875106d1ebe43a87ae9127228c44948899146222241ac8a3106921f6451887c8ebb23143ae488d918a2232441c8c51105203e40788a090e7203c4394845901e211240cc80f103121c6438889e90df2274437485b913a216a3fcc89d0ff11ee644e87b88eb723043ad48159182205235ec8af0d7922ae45686bc914b22ac35e475d914a1af200dc75d00351d6e3ad801a8eaf1d5c00d46f181ea018437849a9871e073c15d83b2884b0194212498f8226018c9bd498d80da519a461c59f263920c637f93269057025c9844825812e4c1a236c09908d902f604980bc8173024c05c424d80da0932237c09908dd11ce04c84728cb71c7c32d425580da0952128c06d04a1093e036824e84a701b4129428d812e0a32142c09705090a1e04b8286903f025c957428b812e0a2a3a0c71d0e810e76391839c8e771c7439d473f8e3a1cfa28bc6e30a2d161e39085868cbf1c7c32f45898e4216222c5c7210b151616390858482cb01ac0b2416b80d605aa0b6c06b02d902160348084816f024c05b40b5812602d20b4c06b02d1059e03581668a3b1b8c28e45198dc6146228ac6e30a29146e371851a8cbb1c7c32e46618e3e198232cc71f0cb10206034808086631b94198471b8dbe1c6a1cfc723073d0e6e391839a901b02549514191812a06420c7c095031d065604a81948b1b1c842c6480b88a601f23f0c04f25911f7e02892d48fb301b494e47d3804e39e23e7c0271ce91efe0138e708f7b009c73747a9804e39aa3d0c0271ccd1e7e0138e628f33009c72d4797804e395a3c3c0271ca51e160138e4e8f07009c7254781804e39123bfc0271c851dd60138e3e8e6f009c7234735804e397a25cc1b50971115e03584568de3522c03a46a383b601ac9ad45f38be600ea342c6650e5d19de45187d88aef03dc9bb44b98206024c05b80b52552080222dc06b03b6059208bc2710f9e1f4c46088710fc21dec17480a30776045a22bc04b265d0f0e3e888b10f2e09ba1d7c66d092909be0e78065067a521211ec60b083108e69d28808832f1c642b8419390e220320abc2bf00ca073c9c393430f7e22c440440cb8e421c7438f80cb03261c7438f817302ad064e38f87230fbd055e5dc8577176d032e70393d70cf237f2062c80f106101fe45f879e80fb009c36086d50d921c94391807f02de08e40628157079a0d54a23807d1cd63e6c7b98f851dda530c03483bd18fa032ca478f5f04d209bc156942900960404107833104a20204317823481971b54364807f0472055c1aa80c5079a01f47768f731f363e141de80cb1e9101f603f816f0daa1b2411c815706aa511c06280950e421c8c048807d03b24de49b18197033206ac01a80290326510c7b48e951d82018c0788045075e523c7ac864305223e8c05182cf047a1ddc12a8f991162183c40f83c2875f064c79e815703263dfc0628f6904ae01fc0b7944306721c8403e81d926f21b54364823906aa511c22b8bd108b22f32137c71d0e46308c61083a5184d064e03f8239018a055c1e6807d03b24de49b181ab02de) (ReplayFast.packedGroup 6 0x25c04a894d1396465c1b48948929b02640498097014242fc85d845906d2253249fc967243a28642cc858f127d4cf684b90850672424a49fc099012600cc00f8097012a1d2c49f8a3913ce28044ea8cbf02e6028420e8a2707f2426a455c8ab2677213c27c5339909e22aa99bc5a1093543de3528660a1d343dc874819d20e54cce2c792d4872b0e54999892c92cf1d2c4b353338e962492997c5630a294c9e2fd931d90fa1fba984c30106414766049809523b14c1e3848534a5fb165c2ab8f08a5ef1a344389444a5cb4214849833d213144ce0d09132939724dc0b989caa5ab026404a8588a593026403e52c78e9624fa90ec093012a28648ecc59b03f606f21cac39506fe28240fd9193921e24163a88924872b0364018824d149a0e5446991d911ce43e4017801f06fe051c066835d01ae2384475890902e624149639193243a159410092aea58f236400f8031012a44d412089190c5a08d28c9c35d012a48748c992bd8a46465290ec33d27f547662ad84dd0dfe14d287cc099012a164495e439586fe43e41ca88e6a1f3234c470812f11fd0e5647f88d311d600bc00f837f028e0364018824d06ba293487c8307012a2384484832102e61fa487190e70ff60cf41ca50f986fe026404a85890b1e243c183835d11c20c843f8884f1e7a43e4482515184d2116490e9151067a4762961c4fb06424afe3f988509413024c017801f012a28240dc52bd89be162a6e7c4d72549293606b8dce943f287c3a38a4ca563187436e52af812602548bf90e70342424a954c269072e191c4498800a54721f42fc497d92fa0eac51f51cb8bba17ea8c1c0d9019a0be287cc099012a13942c650eb806208ca853d0a721d528663a6874b1431429e8e590f9033e429a875d0eb23054a7604980952302425c0d090e892670da449952978dca1cba943c20d0ead48c601f8077290e22824d3c9a70eaa287a8e6c6ff0e35427e0d0819b213d43ae87581a12131472e0cd819d20e942be0cf90aea29b0b2c10b824ea2774d549d550c5858e3f325ffc05701712fc65ff8bf507ea2fc210fc21d043e1b727e8c08f056251127e6c20f049d3f2e30a842c9f8f044c7b14fc5812212b443a4fc3857e075c9ec4fc18b8617248304fbf8b8216ea7ddcfbb252e171c8e54fbb8b8217248e64fb9820a0a7405c4fb5858a0be27d7c2c505363e9e10882849f471d2c3a18d929f433e847d187450e9235aa7d1ce3b0ea635ba7d0c74b0e861d3c6b64f9f80d614c2778c4e51de13e6e2ee85fe9f3311ec23c90769f2b1d4c71b4f8f8ea6382273ace75084d3e16330866508d93dfe2cd85ce9ef7040c83e4f798af2117a7b9c2911ee53dde02c814c9ee7028ca3b946c9edf073408981789ed3521c0514bdd80922f727b2c6650cb53d8e03194a29ec307340bc94ab02b13d7e02e803a9ebb17bc7adc70b0db93d6635682ee9eaf0774090816c9eab071c9d3815a9ea31c041bd871a9e9f155c2ae841685530aa417ec10501710bde17e80d305ed3d360db872e9e930c441cd4f45a3da0cdc8a64f418bb617ea79ec4d30a7a13ea79bc88310ed3cce2ed93ee9e5f165c28a415189ca161a0a5c1510042052a796c4df0a29107e2b28f28882b1054012841e946b015c24583e3082d28c63f9831e945b28c451a874514593ca62c884df0a2d3c9618583a09e47212443c8f1d8bf21adc27c4f1789be146a78ac70d0a713c4e26e85189e1b102c28e4f0989ba145a780d31b28813bfe33a86489df7179c32c4ef583f60f3a234c59308d21612779c5951de3062c2c34eef811a024475a84d510c2212c27d4eed8282146a2f5c5eb0bd200ea775c4df0b0907e6048808f0c9107ce0fc81f301d13b8e76d85849dc304bc0d34edd8fba0a5a518ca2d14621cfa76dc6cd0e7d1936350864d0e5d3b662ab85ce9daf09fc32d4ed584fe0e6a769c303072d3b3610882869d9302440458ec09d8f02440478eb8916f22dc4484ec18986120a518c6fb0e9628c275cc5dd0c953ad626a85809d63019441193d326964f6400882449d5b024c08180e89d5300841174ea79dae1862752c057016d0ee61c783b89d433ecca2c83e304113a7e197805904693a6e74f81cd1d353a7e74f913b03aa468a74fc1d3039e075c89e4e9b83a2073c8b14e99a7e6207274ac0f901da03dc8624e8f88524ee403c4611808a018c0778e8b0c224e243b94e8b8342028a743c2b507820eca741c6e50dc208d2740c5ed0cb139fe2cd81c09cf3010c21b84291ceb4ee403b4e719ce248dc221922e9ce310dc21e92309cdf163c2cc8191004202da735c04b016d399e0ee8121031d398e336849c9cbf049c185818e9cb7042472bc051258d394e0ee81648de30f040e486f09c9f074c19e93aa9c97182c20c841d0892164428b4e47823607640d5818e9c8b08c4119830d06612e6e15c820d1735390e079804708fe029a65fc663197d38fe0c7936102521612703c04f089e02024f8c2b9041a0e3c19e89f08be717d42f94e019c02129c25892849c034a5425292869bfb1674371872e9bf3167c3974df38e0e1cea6f5d49f084d05f604782bb071e05f24f8c9f104e93796164873a9bab129c43a4dcf805e05926a7c10505f5351e01a81469a631c1439f4d1f807e110423f80771a2f521c0524d0d80424b5a684c2c905f10a2603582889a0f))) (q (ReplayFast.packedGroup 6 0xa400e86e50dc60532405c80b0f514dee82e847d1fc14de6188839ca50301a482c927da4fa10dc220928ca4fb49f489351c7a38a10ec8e3527d804e10c4016801d24fa10ec9b29280a4fb00b400e927d26cb14449b25377805a00749b253718dc24dbe33492b2a6d710c431e53658836105c3349354a1f31c3487c4a1ba6ca286a9b3c33d24dd26de0369207136e48129b2c74b1429449e8939365087644b29b2c0691fed4d8e389875d11654d762928900a6b73fd421c8ff2a6b320849e992ed27b2003c0ac53578b7e42ea9aac029003a05340a486e525654d3606f80cf0c7e19ac17c5349857e1a1a9a3c60b1d3d4d0e3a1892ea6831fac193533f8b3a3c2299ec0dd019e081a971d25325ab10dc9264bb5805a00745da51878c160a94119509da13a461c0cf90aaa13b06840cd909ca58f49ac0b891a4a0170cf415f8f549fd319b4059849e9faf0f7422f4fc7839a3f1a7eacfd51fd23f4c0ce8fe69fab3f547eb819f20153f560d0819b1fa94b0e4638f62a57b4a7481b4e8f8032001c74752af8bb617e294ec43b0882492a924c593252d487690e843b0882447290ec069242f3fc42198feea3f73a6405251f9805a0074303841aa3e719ac97a51dd8cd61cba8ccc90b098a248273cc3d91cf126de03680690872111480f49b3936e14f42a489b2936f26dc29f89eca32f2f2418f519591b63d028c9c3010bb63d0437b934ea26f242c47985431201235646a913711c54026035806920ca40242929058a31b01ac8b1c5311201451e2ca818b037544de1208916a26b167c2d08416a267165439750f986220d6a87bc91711e6108c48050e384b2235285dc9210ea2242a42ac6f510aa14a284cc06d00d60d42846d2d7210b008c1264f858eda208421d947a9d0f07247434f7385661f0a3acc759048933b62ca81c0992f0f6421a8426979b167c28a4a8989922f3441f4a238096288a521c051268d28fe1f1846c947b07241df9366946704440cf817a8f4f086c1264779871e0a443bc8179000a005451947798f4e1e94a548779118a001c0514a398af205fa519c2b11ee528c603181d5288928be1f586dc944f0ae41244a2382020202329c4b70ca60fac2374a0b83e62522502c89310c528060b3835a93f31bb4377874b1a62250c65c49f5955229740978b2a93e701ac0b3802f01d1279e036824f006203a24eeca89014229424ecc7230e5d2616381873a930313744bec70d0db925de026808292e7159c3fb496f87ee3e6a359c6b30d6a4b0a4a4c59b0ba5250e383873e92771c3429749198ce6177c322440f8802103c01d476b80421daa475c099012e33b2473c8d911ce24644758307072a095449d89430dbe0364018824d2592033404c802f012e1bdc1208949197e08a44b9831b0e36182c70386330c0a1b74268896f0ce6177c753496f92de27041b08955a036479421b91e692930e5412a88eb1276250c4a489550bb6177c511497384aa036c06c86a1072a23ac49d89430062093452680970dfe1bec38a897712fa25cc33991dc92ef451c8fd91f323ee19cc29289f292e702541d5838f1e8a27e495e913492ab252412086f7122a3d0443b88830c32254e339891e9293090437b8099012e199c32f865d0bb219c430c888510f23d0448a49438132025c4c08953145e0c1c12086f71286289c4a485db0cce276432e871b0ce218e42b085671d4e27d426989e69293289c517894910ee3d024a4ca2f1472177c06d80d90d421bdc4a9824111061864341873d1491250e04980970cd608a4156897305a20d84a32943492770364018824d04aa0e5406d8099012e18dc65f82290d4224ec4c08953145e290c51c83690482475c8f4864323e124ee06c8031049a1d2c519898512aa28f44bb82410ce60d848f849098482097a47cc5dd0bf6236e518888084ab23ac473919304aa236c8ec88d3072a24ec24d91d9149a0254484817311f21c6c37d89d91292250c13489f30b6228fa4a1c097012a465c8c68335233123e604a8093267a0284017801f0aca15a40a489dd0b9a23e404c80930066007c64b84969213250c2c7890893b3036c06c8099012e1b2c37e86fb21ed25ae37d873e92874b544844255a32647644738255072a29344b5894313b2166450092d5140928064b591d91286036404b8031012a05cc5008a3d04d2465c89b8339049a4632500c0990126199497149d9949a024c04a89d901424ccc5028173212e421419b909893bb0254049933d255e4a7419c913321c5275631c89cb8ac247324b3c967211a11e4843496788f611f48b4494da492458c19c91f89293468489e8339232924fe8679091067242e249dc0d9126700c4126449b8abe473212ac2550e96260212ad2c9072a259c12a921d258e1b8c24d872f0b2e286224dc74b21f2024c04a8a0102e6126c1348a390cca2754050893f212d126e3a58097012a252212ac967243a24cc9638395149a4b543a1849b04aa282c4ee81731275126e3a58097012a126c5008a3902e609a44a4d197127f0da44a942558e96036c06c8099012600cc04b8031012a275450080a102e6425499e826904aa28e434885ed1f0a197249dc0d9012600c404a80a1049a4cf224dc0990126199424d49378ce21d02499c39512ce487404c80971432163c2cc893f04d2252449d893708b224cc90b494984d2) (q (ReplayFast.packedGroup 6 0x12ec25e8a148c9f01a40359003021e037c82a90590c9e23344ef806900d6400c0ea84a700da407c15980ff27fe0cf4821464f80d2193c82b806b200641640ea9055094e043c44f859b00da407c06f855713664034962902f01fe05c482149dfa58a40ba4d9c06920aa0664036901f1cca1e8421880df00be06b47ee872f0116011407991f9209232749628773205e0acc43a489f80da01a480f806b20060374067802903fe41641e581d5205e410c82a82b301fe0cf4253817127fe403446588cd21f2063a327c06b0a76458a25cc59f1e11065e034806b2006065c25c45ad808a067c09944c7805a00742cb938e832f01a40cb851f206e131c2b28fc0898f10c461544b9a0b2148c82b419780d240dc28f8069086244dc0cb90568657137428d4117822e277c0348c7d13be045c19584c7201201a438c84b90b5a193c82a85c71435193e4ef8117113e131c38c8431201201ac19585710ae6141c29c87090e0a193c25c85ad00da01a44d984330b8e40748298615141d26ce03680692042418c30a89168c9f038406f86a48b5b01a480990170866405225cc06b022e277c44f84c701ba0cac067820108621c6497385710a0e050c29c870d07090cae08b89df098e402406f80dd00d601a402f802b0b7e0cac4f58f730b5a26cc88e87a1209240548018ff10e5e075482a84b9094e3f74045804701e611fc962902f056613341d686ad051e0a4482d90270c9e0a1a88ec9b30b5a10c433f872f0e324e0a7b9c11713be01a463ed037206a10cc81c49eb822e277c4d981e10ba526ce014801d0b2e166c0a4889e921710cc802489f80d248747f9467f81c203740358069005a00a436986c90e421e04a34932b0a72149c33f89ea8b5b01a4014801d0dca1b8c0a68e408657045c4ef806d00d20a8e80f901d0866408208bc06d06560a8c2209205022e0a8c220832b004e277c26392532246402c014801d065e0534287872e822f0a8c220832b005616b48918117041a227c91145ad854611044ef92e2822f131c15184410656402421880e100d600b438c934d22de48d42d681d501ee096408b88c90c7e183c7b986690cc612b42378e008b5b1cb4035805f22de48d42e981d50ae615c4463890b0a0e147c94885ad0a721c14497411781c2037c06e80cf005a007401586350cd2198c335846f0d420a1c05c9285251e488c08b90d685470cac01389df098e4024218806b249644747d2916503aa49e407c84a70e3226cc8aa91c50b9a1cbc8e3806d23fa4d34917825905660a8c63e8244a38f01b48fe802b041a487c44fc2a1113d0a8e03691fd0566017ca05934b27b23f44045921f21a60a8c99a41178c86045a8aad24b0e3244740f091550a3e15bc28785d2a2ab00a400e89010aae25240a449b3a4f21c6425380f9086215c428f89b3238e171c48549b380da47f4035916501ba033c10081ab258d0cae21d89df25c6277c21b843b223e277c21b84312012131c8aa85271202009c1959280917b16dc439879c86574dfc29d806b0e1214e42838719065624a442788bd136545560359155268f1c647e0c92909fb1d2c490432b8a7600a400e814d0ade23ec1958fc10e1213f426886dca5031c649b5527d8922124c39747618c1608ca266c7610999493e218863e93bf277c263871908624496305863ea0330eec9c04fc180d627b636b86cb0a71277e263806913be14447f69113087644524efc0690f32131c21889ed13be44524f6c9ed086201a421d8fed00d21e649bb4a458f3a21cc2dd49ed80d21e6426384312226277e016801d2502105a4d9c7130e861d2c4fc8a44929710dc92744c7898e40247cf802b224e44944a589ed20323f049ad843100d626cc221844524f245bc289852313bd40664a589ed1f3e10c40349019136610f421c8521086a277c289904ca03300ac80c843708764d1c93f49ed81ba033c0db8200929700a400e859b0b2e0522263d00900d200ac2639127224a252c4f6927d20be10cc9a3904ea4fb3e7c21885cf226d27b60348f9f00d6415482b90030b82148c2e789ec9297449c7cf806b24fa26dc9ae844522de48d4291894aa6bb00ac9add28b08824d1c93d527d9f3e01b4035843d087648348bb927d24754a4607b8259056621d47b18767000a01d293ec527129709644a55125a4fa4a44892844522454a4621e843b225549f6034935b1fe1131e8048f9f00d601a4263927d206e3ff49ae903aa4fb3e7c035927d24aa455c2918900a4fb3e7c035843d22b646662938900a24f4e34893843d0876497a893d255088a494a263c4c72011402e7db84411f49131e26385d108623e7c893900b226e40667cf806b00d2406482f90070b8e149c4f6500b89623e7c036806b00be10ec21e91cf241a45dc93980f50a4e2334805512788623e7c89b919925153f067cf806b00d2405482b8fc12006148c4f644c781ba033c1e584c6a013449c93e9009272a4a429cdc327272f4c743005395887a10dc21d802b24fe4d1c92f539185724f9a948d00924fa4a44222928ca01349f4804538f8b32105a9c6c069206e40ec21c9038a70f1a4439d5365805a007437186e108354026804918ca6ab4d3439752818a224d5293ed27d224e10c4034802d003a4a043e7906108664d94828538181be033c17d5355a7024d529c1c6090c7d4e0628891f8a6ff) (ReplayFast.packedGroup 6 0x22c04782970fae1f543f6887b262222342fd86011d8e1adc35c83f70b020c943a58751025a271c3328a3b13c627f420f8a10938f27244e389cd083e275a785c6fb0aca1c6a784c87b0bf53c0e35784829d1f24ec3514e6f8ea225c2735c5590a29362e16382529b0f00d401082349a0b527400180131ce931f61a282509857083c1284a0781ee1d62060c33904b6043c02080c12756031c05f8a07048d0306020825b0f364bb49a5876d048e030403a4bef86160e725dac3d908552e6625b82cd0cae1a823acce8f0eb1289e1068a26943701640a74a1587f23e6a195c32b215e462a507c5970a2d27ae5b08b1f07f22cc24efc10b0ba926de4d98d8b0ce6363a4d9c6790cea361a466c10905f5232e1fc83f717dd231e0808e6a913f0a6c412c60b0fa30844119477b89be161a3b1c5f100751a7e10b88248d3b010407b80748d0f1a74073869e8c9f1b2c36186d10dae086c163824e832f0234033852103a21d8c64b41178212381a015c06b0056045c0cb864f087a10ec8bb464f80d601a48038439200915de2d081c0898f167428d44bd8866418225dc1ad016d045e08b802ba68e00aa1e4c4d509f10bd6a3694a91fa1045e21890bb032e045c21d843d086e49fc263802b0bae0f2417a923a879301b4871920c865706840cd90a0822f045c0cb85252319045e0cb80691f3e4664832405f8aca18fa015c197022e01ac034801d00560cac7fe810f207210cc25290350976075429384bd205a017c02291871fb1017e034832b0862045c0358ffd2072065c21990350976149c1e4879526a2017c5da806900d63ff4087812d01ba033c27881330332080497e8900897b01a40358ffd00da406c15980ff258512ee195806920790f261958069032e045c0358ffd021e078c81e405f865601a481c8197094a045c0358ffd021e404446381c701fa017c9d283c902b1017e034806b1ffa071c036901b00be4f6415f90328793149c81e432b832e10ec08b80690f3210c4036801d00560cac89392e31f0e47ac2bb9229176a182c2868d0504650cae3b39389032e10ec08b806b22b2043c0f1926083df49a492e86432435078e0ea852702b1065e0f18197022e01ac8ab810f24a603e492b81d5094e01ac8ab806d23ce017c1a89243057e0cf4465939c83c7078c0cb82f5065607bc91b8445246907be19581ef022e065c1e4810f008210c44db85770ed24d4400e802b176a182c11a84f1063a04d21e4c06b22e211148b7432b886232040f7c1e3032e045c096843101ba033c0f7871907924b9c10085710b3e0caa1e4c197022e078c0f785cd0e3224a40968431079215bc69893428793146c366873f26850bd606f92c483df07bc222844324f107be93d84412515078e0cb811703c646e40f791b505ea0a9406f80cf05f10bd602090ab01da0f2425d877701460a3c035913f00da46c406f80cf003a00ac11782f506f2238c19e91bc89770f24035913f021e0104218878f026613c45da91c5088247221e4d0ab00d644fc087806d2362010406f80dd019e00a40cc909d031e0e2c8de81d3057e0cf4727879b03260ecc1dd82f5051e0a6c8d9806d2362083415c80ed011610c402f802d003a51b43e894a900361dec450847707e208f48e241ef822e01ac0f1913f021e01b48d881970aee1d9c9c48e4f2379078e08b819700da01ac07a81e3097a12ec0e3914922a64d5c2bb876d0f720f240f744bb832e045c036806b0c9e48148b79235097615da327c197022e03d4020843100da01ac220935703d21edca01878f0d0e15dc8a4864f23f91a1e035922f22a6193e5da810f09e204ca25ec197022e01a43d0812d019e12f432786871f0642ec94e859b173239fa343c431022e065c0f1864f088212f444f8445119a043c80c8686913f01a43d0843100da00b400e89b71e86227c8fe48cd80d21e84035802d003a3ba48b29171113f1c6489a93548d0f03d402081c71e16079c19e87b724d61e3c09984f11769193e0f18197022e01b4035920522de043c9c083bb26ce3c2a25ec1e3119d12ee0e380f50eda1ee49ab81e883c7065c08b80f500d606640d081e322de435c0e3947500d645bc0369205246a12f412c868724dd078e08b81a10332065c07a80690f4210c4067806d00d6017c00e8441088a12ec7749157229242248b29171016e02d4248871909160a3c9aa916d22a612f404884a30aee09643b3876f10ea1f940f182e8897700a40cc80dd022e065c22084bb0322068421880cf00da007432789b7216e47f405b849300da01a43d0889f1e861cba327c1c7022e03740cc8029032e110425d8191088a068407a80690f4210c432790cb21a63a5c86c8719113e4d5486184bd04b21a1c868489f805a00742c9850d082d193e0cb864f019e007405b80b50cda037401481910b2601a43d0848b20161cba327c0cf003a02dc05a866d01ba00a40c8859300d21e84218849526ca1cba25ec2b3057e48b225dc19b033201a43d080cf003a3c0c84e91a524fa02da0cbc069022e40dc0cb84bb202a42ec82a85bf00d201ac80181c7021e05649d287b71cca1e8406e80cf003a03f40f481990342066c7ee900d016e02d473792ce897701a40359003021e193c82a933d00d201ac801904303a601b480f83cb205e0acc19e889f01fe12ec9ff8171011640340d68fdc8977)))) (q (q (ReplayFast.packedGroup 6 0x3ae2869c52720cd1406280887ea1a31c041be83528bf30fe42fc50cb8fde21f47a050c38bbe1a0c30b50b786020c7a857c5930316161c36d839ca1131c2c1ab4a2f8bba4c9a1afc30106be0c7a49cc87d1f3502f602a80bc9073165441c491d87d228ba20fc91d1272107c84450ab8fe60c92850ce2b0e8e3842844c18b029a06fa82dc6cd0b0d247601a80371239414e02a80b695af0d0456b93088d771aec27f4501909e1402819c4ed031a161a817c6cf073931ee0978c7aa05b0fe4980483390661cfa3d5c7ab1d693cf60978eee90bb217479e4e8f9d1e14c2813c6fd0c554066384862aa02f026494f85150a2e0f8c09d803a9ddb16742098eeca02b4c541cb4dcb9b961d443a58db69b9736d43a68dc69b9337243a287431b8d37266e4874b1b9536e66dc87450e8e36d26dccdc90ea236e2809ce4b202338943a287431c4138967258e230e963892725c7470ea21d3471d4e3981ca059270fcc791c9535563a28e1e98f31d1c3a88e3898df31e4635874518dd31e63a3875118f131d663a87530e9e354e3aa8e2098eb31d43a6874b1aa531d66b587511aa9313e63a874f189d403601a8037051a039ca2c4f5981c603947ac500b91263ae2804c02504693ff695f84f8805b00b47fe500589ce00ea7fec0e128b13fa6384852e9fb31bfc2974fcb89fe3f0e427887e9f7f12dc1668f589f0b1c0c3154f73859a1d027b0c1731d693d66146803928b13d561aa8f1d83ba04840c84f0f916a1fac42483210d7613ea783c5b11e0d3c2637f85610a5d3c1e21192929b1319d43418d889e0b19d43418e149e0719d43418dbe9df704bc5334ef989d21b7277bc4d51d6a4c4c27c4c2181fe30823d5c7ab1dc13bc635f872e9ca707641e84d6d9da64c6ca1a4d419ada35043a28d3c9adb1d243a98dc89a7737043a98d3a9897312c3a98c5e8c2f108c30b4891913222443254d579aae1d4c3aa8e529aaf355c3a387451aa5355e6b687511aad3b761fb9302936726cc6c64c7b8fe64c2262ac8991121314662887450ea63152628cc790e923142639cc4f0ea631ca510ca210e8a1d2c63d4e8b9c261d147074e539c461d246a94e4b9c3e1d1470d4d1f80c63d5264ec12f14b531f63a58e1a98470d8c1b78a6c9513085c165828c94731d0439f8703173128ae1c283ce944331e43a18c76943b152429e8b00840b07641024a11a20244ac2e3912e941b1d0c55948b7916e192a4fec1d90401278e07c8a888ef30ad43bc49e180ba392a4edc1cb184505f60e7817c832f12c40cb49d381f23e124e8c1070109273e07f8f58939b01947e149c981ea07a24e1c4a71f7d0ee615d83b88e6712a4399498b81f2262a2d6c1110b5926fe0e88a3893031b8c4c049bb89663f2a4dcc0f3193926be0898f609357011474549a581e6347a462c2bb118922fe07e88be917312ac45c48b1857a22c2457c03f115d267e2cb932e8d571644355499d843231f244fc05d113d266e2d08fe892db076c0b349658b2a3bc24b0c1211ca5228607688a0852b02340488f071e0a023c77c948f1dee508478786d10d920a524afc7210e46065401b871f26c20394a2c807c8cff01a43d0867f0f9d2576185839a9057198c77d464f8c3e193a32ac6551055207e165881e92af488c91084372051107e20f80b91273008c012891d850e039c23748df8c2a1d6241cc18b0b0e1b6c1d04485811a023c769441f81a60354143803908dd06960d28922852b18543158a2c834b237c0d2841f0122022c14a8663127216fc41c8485090613044af875312b920e614a866710721f743a9808b011e0a5c4ab4295852a24724afc3f9122506960d289398ea22432419c6cf0735069646f872d0b9e0a544b081a51066244c331891c906714ec20f809101160fe4242883310f6212c78e41a58e5a0234045808f13c6199c4af82970fb61ebc2e981e103f6069449c4961852a107c048808b0ac615944b0866312ca25b426083f5090620cc43d860092db1d2c4e149658e9628a24b0c74b14752576396899f133626744acc5630b9d251e0fd89488d57062c3bd4295883e0a54048808f0d563b1c3248eff123219c45168985128d253e107824c928f25b43358a2a8d57107c048808b112a20dc24184c1090a0fbc3a9874b1d92225c3d882950e5a02343558947138628a44d28a1d07f227a42b1851d0bae04b40fd81a71281251e048808b112a20dc24184c1090a3b24448887b128e173c8e58a0c928f251c50689b907f2159c4f049478ad215944dd83f9135d1aae33589590c6625a214ac0910116023c3558649112e22543ee88371e060a52355c08b011e251c3558294928f024404587db106e1aa4241441f8122023c20f86630cd619a44e889d312ba251c3248eff123219c44b189da928f022c04788970fba0a541708946883f107c045808f139e19b43328961144a28844b2829505c2253a4b2c091011e1f5444686491dfe24643388a2b12c72614516441f8116023c20f896313a6199451b89651d8e3b7444b49638cda274a20fc41f12c6199c4e4441f883e022c04782970faa223476389fd0bb628b43a589cd0c6226ac33289be93fb023c04582971e121f5a4e6ca3b0cca275a4b1c95d0cca258a20fc41f139a199c332895c939b107c4b189c98cda271c4e8496392c6271e76385dd1e12224220fc08d0122) (q (ReplayFast.packedGroup 6 0xfe42808a14a6c7139c7ae4c63805a318c9b1937f271b1d2c707537f8e9a4d8e631802d1aae2d8a8cbd34f1e813766a3e84c898c734c46314dcd98ee0d7c66d4cb58eaa30ca17ac2b105e9318e62a818b1e0e4dfc9c69395202e34f49b18dd918c632d46e685dd06020d8c26a9196a6c74dfc9ca874b1c364dfc9c693950e9634f463584d30a823c1c80b85dd198e0c041b19362a72b4dfc6ab8b58a71f0c041b19196a71b2ca49bfcd570e9a1d445a18c55031605bc5b88e0928f2218443d91ca8de309643784e8b8ea22d82714ce8b0e8e1d447144d5792d6355c4b5875126ef1d1c5bb5365a63a3e6a8dec3010bba134c37c9364a33346f48cc536b9f863e6a5e4c30109ae1be45e4835ea6cf0c049b2c75d10ee472a9b0c6f926bb0c045e440b1816215da40dc09910354d6e1fb88aa91330c0437c8898a6af05bc0dd42818b3e0a029aac3ef0bfd4d362d385a9166d4d1e2ee8646a687041c0e0533d8bbe1bdc339933b84821862502ca050c894cbe01c84eea64f2a04228531b8cde1cba77bc18b07393ae622c83f907923bdc426816f11263ae41d04e3b972e1062712c54922a5382e37d83809a973f0c300402d805a352c6abcb570e8a2d6a6a5c96b1c4a34f64ae8211262934ce3a086a10c931c0c39f441f870e0cc20d9c1bb037a014c0a6402d805a19246dc81b31072192420f8e250c661d443a38c799b52382c63c92ad1b2519263a8802d166219240d98e250ea220e43198b6f0ea22c7c3a88b4b255a2c3232ac7230ca919260c58c54836719243a8874d0e8e38ec0d98d570c931d543a8874d005a19246e381b31a7919260168839263631540b787510e9a34cc4ae82651c12192471b4d3390724c6c3aa8751036635946998d4b255a18cc69652dfa5be2bfa973d2e716094c6e0c58bee883f00b420f531592ba3dcc143531389ce4ae2325c12502d119266d384590c92371c50292928c93192c32485df0ce22614718530d89ce1b72980d351103906ce391830b06fe0cc41ce860903664a5a973c53f16714b7e2a18b24a26b0c0489a4e259c4a062c62a9012a45f0fcc981441f8316165420f85889c4b389496f922f18d94b7e71292c78e9a4882712ce25258e37dc3a88e08a58f1d343a58df49c4b3894961d1c516b138963a6874b1c4a386c4a18839258613546ce8459243e21843f68cc706020d8c18f52c584223c1290fd21f0b0138963a18e24a58700b46e552ad89aa11642a483f3097e13e4240c481106a213294ac1bb037e040c05c529389aa4a92948c0230072105a7adc6e10bca3d6a942c54b0a9a2c12940c2e1052549f61b6836f14e149d65ac8b0f0a922cca92ec36b1509495e01588f2a487471c1cd523796221d0c5875235812a0e72510c16706a100b6016859f0dc21c8c61c402d944225ac016522d896e1cf2016c59f144200b40a18edb0a3500b6016922d0e9a48be3a88c76a45b31b4910c74b18d5487e0b7902e98df177c33986469443167c510883918de0c2c0a183310a3642bc1bf84e109c608b495c80cf267a487a637c02d18dd2886016922102862882910c59f0a3642bc36d84e109c6488495c822501be488e143839aa44300b4510521f817207021cfc39d073e025c8e3521d812a025c1cf51f98a8a153c58051c9830e0e72783d379030e3c1a8e1cb050a8e2ce2783d3791e0e060c0b351bfa37e49d42e491c2a37f170c2e091bea383470493985c724ed471e18b8319007542be04a8093037d31561cf839d012e1b3c857402d805a25ac62a4e399f6638e429c502fa05e1cfa62acc550e9a47163a88b74a37b1d543a88af6a3732cfc22c8b1498ab1aac62a4f05858a0a1a62ad11d005a1b848dc8f0510721cc439f896b10661d04373870325be37dc70e8cc91b3e09943388c551c2d46e676d802ca3332d5c3a98aee87030e0438d511d8e962d5a62ac301255a135c2ef8c54a15f4c341cf82cd0e75405e37686ef19693c1e188870723320d6a782c723062237cc38386558736195436e402d8d5600b2500c363158100b601688391c3e3bb47128a0108162d6c3a88e0b1b52364c51c8459097e37bc2d29294940338942cf82810c662d6c3a88e0b1b5237bc6c984590b4a2802776c7451b031d1c5ab4a01897e4a5242ac31114010a0626e855b0a2900b6016859f237220e41408fb308e612dc01c8025202e14ec6c08e4b0e8e1d4451c862d0ace382c66e8def1c6621546c94d8196b61d143a18df51c4228e431685671bb63c1470a8f071b0120e63708669224d0a067a482811f66447423942818cd200b49bc8f49030e3b34073828128b20fa4776441f8b2a20e4857841ea373236c70f4fd987c611ca51cc4dd1fb1236e51c88328d6b1ad446d51b580a602d242ac5a509ae177c18088549fb3156c7ec51b39a9a0d7c66151b197d61d5460651a5806e00940a351998d3e0e6a776c59d01323bb401d83e3093e06c428d4bd586c60dbc5ea518d8db20e6a8b6c7ed10f60c948b685fea317016c20c51878e121b728b6c3ef025a146a8b1d327064d455e2c884df22ab017402c851aa2a70fdc4b7933b10fd452626a84d31ba544de1fc8ef69c271d34709513586c20c7a893c7232565448e02e841a9e470fe479149399272213427c511d81ce00e414350f98dfe1b7249fc0a1127d438e2939080a1b3059429c4eb984ca) (ReplayFast.packedGroup 6 0xc046434cd9824614d20bec20d02f9330e25f8cc299af13b42c34cc387e6152493f47cd8f9a1eca658c27f1e9132ae3878c7499371d2c9504c998b361cba63ecb35162214fc5a24c7395d215045754c6b964e150459b4c65966a1d145984c618e8a2de262ccc650a8e316262bcc570ea61d245bb4c5795ee1d1457d4c5398a62cba625cc4b166515362a68b2498a72cfc29f8b0a98a32c34627c745162131366bb87451af5312e587853f1685017e016805f0a763dfa624cd5715f1301e9cb831e97ab45a4800843b22c92f261b08a8495db166c9874abf93f21c4a374c6e90dda37ba515c6e90dde337240dc70f0c7d017e02f8d4883e712dc40d405f805a07cc2b1805e942b1d2c5b7496f8e961d0c5bb41f3805a251c0f9496589aa134c6e8493989a6301a452c30111f1184e45a871283e707cc2bec74b0e9e2bda1c0c4d509a6350a1afc74b1b8107ce0f9835f0702184c6988dc928d600b44b2859b03f61aac698857c8d5715742eb46139b320e066d2831106161b6c7798cab18a60e042ee86130d56229457c46139ba6134c64d43819b5a370c6588d3f1b66135c50a435f805a166c1af855f1a620e049879470870300b41888d310abe25942cd830b261e1b3c1c08d4118a225bc55f435f8c2600b4188830b0d9e1b6c7798939070234ec6398c6b1456363466b8d6507ee0d7c95f83c894571d4c66c8d2a8c2700b4309893983f60f3c2cd93168c2700b4188830b0d9e0bfc49c8a2b1986184c1c0896f89aa366c1fb8c4f1b261d2469643818ad20e02309c96f0c262afe5e483f71f3622043f98abf06be2bb25e4cd7f0e9234a24b7c61312dd28ae016831106160bfc36d8ef318fa28ac5e48d9b07ee2f54621c75316192f5669391bd19292f2626a85dd1792319462c8c450df24d6a5e4c75322a631224b7c5dd18c2310c62b84d30df24d3c4b74a2b97aa31343a98c6692730c441858cc31271185e3398616927328ac2ee8c4b179234dc64c84d71271330e36d8ef283e707cc6618da51b3115f62be84d522a636526d2c947005936566ca87451b2115f62be8e0c9b374dac1e44d999a623e826a4cf7f0059330e016855f1efd32ae7ca8d6692731be465544ef89a624e20f9c1f309de31de5bc89a38e8a2dd22bec7451c1113e61bf83ce89df00b42cd91c909de31dc0fd89a31a9205bc6618d99165e135458583f709f2211c988857d0b621d146f34d998b3607ec4d18dc51b1e336626a83f71a9613e2661c02d09de31dc0fd859b1346330c3a28b3109aa33626a4c02d03f6166c5f781b299b3454c5864cc3805a166c0fd89a3166a13548a98b10995717749b34c77a8e213bc0168d4109aa184c6278c770e92454c6964c77a2a6364a627c7530e8a454c69746138b36184a277cef709dd268e2b485d689df2d2c3a28b4e83e700b44a384ef03e5229618e8753134513be37d84ef0ea62be20c1c183073913be37d8b7483e707cc2778c770d56313c6618f07114a359c6d28cd907f23ff41af48a58bba3ae469a8d99114a32aa661cdad1b8634fc2ee88a51e0e32c2627c1f309de31dc016859b0e4635246278c5d8dca4c6a627cc5d1d72313a63bcef71c0a36cc6e98d9b0bba134c1fc84f90cab4a8c42644ef805a166c391866f184d07ce32a8cc30d5613bc3728c5303e61d4c78389a2942b177445249a39c6e37b46e68cdb0bba4d82452c6f926ba0d7a0f9c02d246a330c35584ef0dca314c6b38d450bba3c1c65189a30df20c04452887d1e82358c50a81f298a7314c3a98c7689df3bdc01691c909dd355e3a98b749a9334fc3a98dc699873bdc7c78d4c9937330c9b091b28cab3bdc01691c90dbe13be1ce84ef0ca931f62b48e0a97931d4c6578bc91b5531ae6a487531c052f565ea87531ba246f46604bd5993646f46a14a2b9a721d4c6d84a159ee60e6a0f9c73b12921a640f946ab89aa135c6d646558caa1cea277c7230d9a13bc5cb83e90b36125c0d689488d3f167c28b402d8d3e00b43558d57271a384242acbd515511aae3a6869f1aae00b43a88e268d3f355c35588550d56355c8088c6b142a167c355869f06220bfc36d8d5718fa46645158a010a360fbc6f8d365063d31f663586ab0d3e0c2c9104c6b9aae1aac5ac4a2b86220c2c62a81ab1455318e08894988d57355c34f86cf0e7e392a34fc69f0d56355c42acc7d1c391aae50a86e30d3e355c63186ab0e961a7c6f88c3b18d61aac34f8a010d561a7c80b8c6b0e96177450a91990b3e0c746ab839b04ca38d442a87d705260b4498ac385079938d6268938f198d1aae50a86e30d3e355c3558c6389ba4e8480846ab98d61a7c6ab8a150d5637dc2ee8ddd09ae38d466486f918c538d634f8df19aae3c1c8084c638602318a35ac6b50bf531b638486dd0ec717bc3b14c6b98da1d0c636874b0d3e31ac34f931516b531b634f8d5718da34f48084899807208ca34fc74d1aae285434f86e309ba4e84725485590f61fb4193831f025a1ae49aa851a8d3f4e746ab91c911323c1c7a493790d3e05bc0c188550e161d1c6f88e3528f2218443d8f4091334e746ab9395073a2ac43a8816f1bda51e44308b7109ae177444c8cdaa7431c1432a8adca73b355c50a86ab16994e563a687471aae2de498ad31526ff08441cd4c638d7a1fcc18f8361181928566ab8c632022355c6318e4a8a03))) (q (ReplayFast.packedGroup 6 0x25c04a8f24a91313ac2c25485812e026465f542b9f8e0164a1554838e9a51ee3a58cc691171b84372888aa8ef171c0e581eca8e31a241ea546f8ea22d62a36ca9928cf2aec0978a50a8c30dbc53e545f8dc21b7c31f545b8e9a29ea8fdc19923f5515e07c80f71ee9323602e8c8d0835222e15282308d731ae418f47658eca222aa28d36d10ad4ee69dc936aa89b2abc3a28ab2a8971d2c557424585660912409d36d1025512625292c126d5510e245841ca3f703cc9b5847b23f550f607c8e74a873152c5ab5437825e2dea8cecaa314ae04bc5924d99809246725a7cd99169e2d6aa19c70b06b550be1818269072d50ae13f8283046550a62ce93a6a6771bdc99d502f83b240baa12c5ed0d22196a6fcc6e31bf1508e1b088a4a843350401d53878e064e1a617c023185d50763488df2a837041c1004e038b3a104428a4d5f9c0600ea675c241060e0d02618cc311abe09a467554198b8e07aaa0bc06101ee0ac43c854158e5a06f2a08c20f1d3d503637187210b221cbaa04c58f0b360642a03c72d05594a8e02592a2a8033c1c9fec3e300f94fee97e85970aae4fe602d8514a3030eac1838392a203016c0a35097a202425c0cf9180a347167c28d4e6b89ba39aa87ec33521f946160e281cb0392468a880c1a1212d424e0d0819b212543f615f82469b371b346cd48df8966237a87dc0ed00f143d60e480fd0f1143ce166828ca153167428e509ba136067c0cd90a8a137426c0d09184a1cf439c83c50a5a14a41b2877d07f21e6067488050eda1da067487d50e7a1fa067487750a5a1ce067487a5097a14a066c84b4bd78e962f5a5efc74b17bd429e1d590a6926724cc07448ad865e22b29fac74316c905660898158843f087c14253f1842e16f24c3c2b5130d4fbe30f86dca7db257c39b53eb857e21d29f3c5250aa14f8e1ee84ab08514f8601f8076a7bf2c3c9eec74b16194f6e2928b00a7af028454a53cf804200dc20c42ef85620bba40cc8190ef947063338d42991703f464551bfa37e47029e6c217059609329e5c94f009e4f2606992d6a78f086c1298125278b038c0b250178242405a9e1c04d02994efe118845d276b0c241bc805906611f0e00980190f85079657d8b5b03ca299a672c43919c94d9e33193668d1f12d434753b38b1e161a9d8c11902d14ebe16782528d6b25747e783cc8d6304bc98442378d621ad208ac05d022a08da9d6c14326453d763728f5ca74f1c7c3328c26a7430de499152498e4249229cfc05d19ad281e1598a06a73b07640c753958cda0bda0efc06103bd086e10d8250a4bb05ec92e8076a71f07542918f7e992f12c464b538d894a149464b536b89560f7421349c98b86072c4e4415d83aa05728cec3d9086a13dc1fd519b8cae503a89cd19b2272149c8ce53678bce196a3bdc5910ef5209e4248826a48f0cf4923536581ee01e29b0c2bf0765463632b846ea29f05cca3c4337866e0cd48a74ed79dae09fc8c64ed78cce3b5a4e9c4a513a5273e15b89ce8773073c1dc4d29816634a27dfc6571f7d26ae07789aaa6bf163c0a841898b2a0622796c5911e594d7608c896c9db3165c76c535985864e7a67bc29b19ed12660319358892f126439684969ceb110402180769153274c21d92ed1152005c0028e74a6b70bcc17880e8a6ab163c2e9534f809a02029a6c7030d361cea99bc12f28814c6e02d8416a6170c3c19841a383464c2ca2053179e920a6c1e8531381a65062986d19905f11276049809909394b7e0b083569c070c4c70152a3820202e23bcc0f10ef149f636c86cb06a949769b987688c5318a436e522183f639fa8fcc47300f947260ec9328a38707040de811b1eed35be02d814c99bf337c6b751bd89ce0fb26cac70d261936366ca8a9b953649f46c651b3950e1d1c53d4db3845a36ca7aec3091eb90a4e13482929f2b1014270851a9df31c2477c4cd781323e524bec721062625f20c4c18919ad25f6272897ca3330b14164865aa2d30b14142516580a2020a80bc1dd02cd4046071935e9373011c4dc500184220a2a7fec7431e293f1e18583309d5300d47544f9587c600ea78acf15156528065008aa69f1f056400788749eff043c0ac4f1586de2a1a783d46900f93ae61f4846c9cc71b8470686e11c064c4a725d03b245609648f64c638576318a54dd27d153538d62b987be98c70e3c6314181830206ec0ed812a9a4b149c7e34cdf9a4a0e8c66f4e0d861225f2537c38f14dd382e1b88a8693f727ec1a84d2789da1654693858708de06249754185830a161a6d9d2b91b9a382a648cc911b65382e09c83309ad30e9463f4cf1808201da323c88d0c8d2f6e67882691ad12f2e5ed94d3179538168fc91c29c071c3477c4def827200ea6e6c30d061e00ea189c3131b990d1e1a386dc9ba714b46e8c52b0db926be1c789ae9b9b0c5401d4bdb874e0eac5ed4dc595fe152c5824db399de0eac6514c7398e62be26d6c70d09d20c5436e413b8b3e4a7c01d813b0a2d369605993369b371b6c1a94d99a69a2d1c2d88b38943b287496f4b4f969e16945a24d0580ce34126cacab124ba2be26c6c37114d5359657c8acb06ca2a12648c3a7074a32426a4c1631e2934b63808d2c9a87166c6134d41823a047c36e4d3b8cce1c7c3974d2d862a0d4a695c36b15f534a62d08e629a4f16542c24c878606) (q (ReplayFast.packedGroup 6 0x270e2198ce28f3741f40b8906703b641ac84085c720fe175421c8b0488e341f4252817120ce0774834808d038601cc836806503b641ac07e9075057e1e4443793d927a6420407280e30862113c83f852113860dd621689bb0e62183c352908282e3438c83e817120d6129407e88a91fa60dd483f80d11c0d05c683e84a500e641b423a81d91fa641a4840907501f2149c0b84375a0fa1294039906d0a4a0dd4835847503b23f4c834907501f205c21bad07d038603f42e483750f3a4e9442287b70ebe52e21bac07320da4bc4a5d424b81a2021210cc0fb01ee057e83584751fa501ce03980d120ea42040af8fd31a3e4b5c01194ed1286420c39c8a8682bf057c10c81db20d603d403980e300ea1db43dc87f9129e08640ed906b210241d403981c30666058c1a48a7920e60efc1ba837303da0c742d489431e29057e10c80e301ba035c73e8e7b008641dc107824f049a1c2c0af42198432347c99890830496419a10cd0671fa6423483590752102076483480e304320934a7683332106263c25a82c30f3611c40c980f726b10866835907503b241a40398219042e29bc8375331841e53b2846d4bf29c5347e06880e3211901ce03980d1009e4b5a125d079066611d4835907d01fa347c83a407381c63f347e9806103860344071860f0c4618948419079096601cc83381dd03b641d4834908120d60b0c39c808d01ea39e4a4a944520ee4fa4438868d049609349e6820b20de231414782e105f241c2125c0dd01ae39f473d824b02bf0d340af8b9680e7188c841907909663f4c998908120f2149c841860f03860ccc0ad879d293e53a421780730026005c9dd94ef858641d2a76c0e30b7929be1d08a6ea9d7148464b85bb10de20827e8c4491fa210a29acd35920e153a6293842c87730ee483754e7887641f268fc1c3058612cc87184991a3e023ca72c01320de10bc307914ca9c73f4c07a907501c6253c7e690790e16188c84182c30966420439d87390a4e24c468f54e185360be2238c113011a070c0718470a8ef03e4a3b54df89460f6c23054dd801e4eaaa6dc6232189203e307907d059641bc04782c720e20b3c8418063055e03fc25486ad0f12203ca6cc68d19071ce48404011801e00446414c218d5a3082a67c4b52101079e1e088750f6651140c9833306923a1c4d49067071641a49dd81e7021a533aa6bd07d094e4202a6ac51f0a4e531a681c4a71a053e3e41f883b274a3e3aa69c09920f641f4780cf0120f15346034810901d1533e0cc818e947b0efc0e4808f05761e4451e9481033226a41d99353a0d20e2c0c74f5f811e0aec9ec4247a6a6091a5cbcb971ebd53260368e7d1cf601d401e820f008600ec5cb90769f330ef40e990730692419a780d2b101fa019c25180911f3241c49f894c91e013e668408e5b1f3203f425185c7099220fc9e9936b0a42045c83f54c989460f749e984290c1e4dac28f80fd00ce02449f890810396171c29388750f22419c41d886f117e532480b86ad01a6035483490830d4a15e439885b8a99b11348b253f1855e0ac415982b720de41b49f89082a56310cc83b80512561532625284c91cae3e622e2c5c5099d531e0b69066a98b12c484052f1867a41d27e8c3d920ed1e4e0ed879291370084978482981f201e23f3c43b087210cc7e9907f0fbe41da177d43f20da083c07f88291076203c3f3889b27a621c425980670876133c2e2860f229a41bc7e8907503a6419c1778251069241ca177c25d077a0bba2e2c43b0966228c21685c50b564202a61d07d287f185425980ff0d5a4a147e992fb08ea41fc83594b9087220fc9e9842d0a424202958c43101054a1607f82c104b2237e21d88dea4ff075c84045c580260adc35680ff094a019c3c488450b8a133a93ad14d20dd17162e29080a12f425c835845b21d3048483481d12101425e0e2896120d13c069ec8dc5839642026aec61507b212cc2174d159e0250fa674c6212561337e66f904f087649fa66fc433086e417a2a7d2751b8a4a142a78b2894b7295452d854b14c933369918cb580b2052264fccb51879322684b90e8874f33346ae83a31a290e961d28c9f075633a21d2c3a7074a3222648cc9119bd186e2ed861a83cf03d40f34efb9df62cd2894c70d0a6506162ca818488fb530c894847d20f9530e23f847920f553062e985729cd33984a218e68a97b1b84372820f046952ee0e3852502b552e625285c90872133aa5bc05d083948c607692309d231b7c37283891b1a3a42a5ac053029d510e02b86e10dc6510aa59c3331161510e1f19442a95f1b7c37283891b1a3aea527ca6b14ee04bc52754ad81f211142678be700ed52ae36f86e50712363472c54a79ec612644a6c017084d0cde1ae833712993bee77d8ab2a94b049c0c754a389ee10d457f4d69874e35a2a50cb110e8e2c12a4ec36114e5526e87b909ca30f13748c350af8286167c8574a498e961d0c524549989a6150427d449d8cd21272a49c2690132024c04b8095014242fc84a845902e62642877c597252d0cae19590ee893b1674208849ca923166c97a4f0d8b2e158c786436d91c20db4478548d803e00c411a548b8ac6283a502c37906a915ee22c8a050af523ae33388ea8fab19b49594647852609a432387d4890f028424350e7833e428a84ed09d21cd162e2c7858a9e4b) (ReplayFast.packedGroup 6 0x41cc1e3825d03c20f4c53843e186660d248338fd120e90ed61998164868f12cc15b8219076a41bc047834707bf41fc21e8c2b20ea0d24833852503a6529a1dad14d068f530c836433f82ce0594295852d068d0a36008807302c908e6167862313cd064e0088073199d05760e58fc4802341e4a628011210103162df84c8802341d483c810d018a419c0c9815d0f3a527c9d2801120da075429380630b7a4d949ff8f5f29c9064e008906d0666031483381d5006a0944407824c8023031483392f120f2064c8418615018a419c0ea85270b7a04349b2801127fd064e0c99071059208e419f9069006e00d4047809120de0a3483d4239a6ca0f7a0c9c0c520ce075483c85270b7a043410c83b51fa611d4835819321063d8c01a808f012241bc83d82390cae43ca11cd079018a419c086838b20ea0cf40ae82391d0d0ed610c80c520ce075483c8527067e41a42de8037006a09641da861521060f7c047809120de41ec166828d896e195c146818d28b10f7e06290670b7a075483c8527021a3d8a1daceb10f8610ba19fc0c520ce023483c85bd26ca41f42528d2521010ceea2a907a800f001c03c427584b229bc003c007048509260ea9080818b41e4062824921060b3c83682cd20de16f4164907100ca04848349075071e0864874808d021a09d40bf87a5298a1e4213ac0c50492420c167906d059241c42de8065043243a40909069011a09d4a62949484eb15d4062824921060484166906920ea41bc1c7802101a60b3c836820d0b7a4b5c7e980e7006e00d49f48815118a09d41478641046651642fb860b20f641dc1ee8459086e010c1fe4249818a092483882c720da0194874812120d202342de833b299e4d94a4a433b824241a4062824920e241d4162906f071e0b1c836820d21d2039c2de810d006e4fa49b9827502fe1904321857528b241ea124d079024241a4062819320da41d4165906f071e43a410c808d0b7a09247e9806109661e44a40833b20e60ef464183b48677048c092803506924d641284249818a034c6864193a98641e2062c0c520e905f63a285b8818b064c8368065024241a404681230b7a043401a81cf04924d9419f87a502fa128425b878920f2420483d80c50af226fc1ee838f0676118a0bec24926ca0484834808d0b7a073c0c9906d00ca00dc091812529ae1e24062833f0f4a043401a908102fa41ec2bc89bf071e41bc1a7864108c60f7483c417da0d205f4a2c846f0b26161a0bec0650c82195c0be906e867f4d940909069039e064c8368065011a16f4a6b879084934d94124433b8c820d3c8374249a106048483481cf032641b4032808d0b7a189ca67944527b24d2c9e986290a3e41e430a8d5d137610bc83b843100320f841ef8249066a0cfc19d916520e61d747e988b3087a1c4c83f871916d518a60909069011a16f40e7819320da0194a67944510e24d2c84086290d1f185483c46298e72064c8368123024216f401a80730d1e19041a7906f144e0ccc0b5462780e6189c384870b02d5189e841812120d2073c0c9906d00ca04940918021006a39f473d86dd0bda17941a7906f041a189c4cc88c48c4f02342de93e9299e52521a7c39d0519064e0909069011a049409185bd1cfa39ec9588333069e0d2436e907520e6073c83c80672662189c2f690830c522a24259906f26ca51140c989a907760ef41df907128fe41aa9b2c15f20f94d6673d8e7d00e605ac38493ee8b7b53bc2de9082a66300d412752b1806a093293fc43b25623f4a314c31502420e722dec24b055e00d42de46278c4e18a293ac07302cd340e0e58d029fa3074c031815f1fa249fc3b3940326da4e249d5801720f212944518f5f0c1e49d293fc15f211b01dc21d90789fa3074c004800527561e74862949f0c1e228c83c4f1589520b0c9ec4c81a4fe41d2212c08f02be096c19a84252816320268fd06f011e41d4a018c81939a4202537c25926c9261e2e381cb20f21294227907f29d61ce483a48098782261a23ec15f20f611f425184c88f3703d403b44998932075c83a449989660af404784990f361854862906c8f37023c15e84b30932019c0af944526961e24a4f843b00e653a421690670a3e431483694b302d51266033815f288a4d2c3c4949f087601cc73e860f114653a4216801920ce147c0b3816b062a04941998f5b0492361c8368349264511c615f806b20ce074c19e938107760edc4049481274a53743c843b98932109a1bac753117d057e07c80fd02bd01ce0399078849741b40b8c2bf20e901ce83e807320da01940e180e501c612940b8906703ba076c83a9069210241ac15f808d0b8e03f49ec879110ea4f4ca40883b04963f4c21d84c906ea11c4290907f0f36420c7e8860f0d4a1cc42249077008611f40ef8b9904820ee23cdd07d04963f4c21d807320da01940b8906703b641ac07e84a503ba41a404681c320ea0afc9ec940327a618543acc077001210a2238c07320da05c48339075057e070c0ee9069011a41f40ed906b01fa01941258fd3087612949ec93d30f361d6430a847121051d663ac842904b60f648398c8120ed11c607280e30c1e1a944b5863c86eb01cc836817120ce41d415f81c303ba41a4046907d03b641ac07e908100ca092c7e9843b094a1e4443793d927a6171c07280e306ea16ea125c4710495)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea0bad0790b0e147c0ef876726da0864838817520da0acc0f58fd304b24dd4008807320fa12942138019076a090a10cc1eb29ce3f4a0efc01100e60594838817520da161c28f833321020acc0f58fd304b2001c25881df039641ac7bd87e70b7a09d40048deb0f89077e00380eb03d63f4c030907d0876077a0bad0710b0e001c07580cd03d63f4c008807302ca1c341a4834d20e609740ba87672991077e61480030b7905d683c907120ea0ad42c3851f03be183c0ba908083bf001c0698fcc82eb12c49b6800701d607ac7e98061085a10bc21d80131ef60f4c43a4007800e41e20afc043088220a2003d07d02be05d483682b303d63f4c12c821900e64a14003843b094a420c0ef906f012e0b34074806b20ce0924464823883bf077c83a423980c23b420efc17520da083404784a503d63f4c21d815f0566096410c8061002201cc0ef93d91852502c28f84710485077e25281eb1fa610ec0af817520da0acc12c801100e6074c83381df04861f149ba876714de00240b3851f1bd5077e0e9823882eb057c0f58fd305d60abc167908320ea41f425486ad20f20bbc0ba860f29b105d60f58fd302be086417582af059e420c165906f20ea41f483c81750952023c1bd8c2b20ee010c0ef825d20e627bc1ef41df83d63f4c21d84a90432077a0bac2eb059e420c0af907d059641bc0479075055e03641db9079086212a410c81eb1fa605d43078c2b0582077e2de81df0ede3e643f289ce858330ac107806d03d63f4c008803d008600ec83b8401089208d41a3932282eb1ab40ba82c0876f07ac7e9815f05d6083c06c806d002239f473d825d20e641e41e283b70c4a0cea1e2d07703d63f4c0af825d20e60bac1679083086241f4254806107b211441e28c2b0692419c1e393d321c6109a1e2c1eb1fa6018400880731cfa39ec307861f11460cfc9e983c720cd0dee107805d0c1630ac31d823506120dec19843b780da07ac7e980111cfa39ec12e9073041e30ac1a5833b80ba182c6428b9685d741f40af81eb1fa641e42528fcd0c1e188c84182b70d5a0bbc3468c8320e90b0610c81eb1fa616f401e80090086228c83b88230c16083c3f28233051e0baa0bac6ad094a07ac7e9843b04321d9c3b8936d108a17120afc15f20e105c690e839482bf0cec83c842500e641f40af907b02ea41bc04b8fcf273241b4035906703d63f4c1248171131505d683c842503d63f4c83e815f20f65154411934b02ea41b415c8a27076e262c11cc333212e419a0bac26520f210940f58fd320fa057c83d9455103a4f0419d807300da193c163893304724e643308f492106025415e8643117241a44c581751321057e83c907d094a07ac7e9843b02be0cec2128061002201cc04c939920da0b04231906f078a420c83a8c811ebe4f4ca05842d1162147c238c333067a531a160c33b00e602649cc906d20f212940af842503d63f4c03082c121060b24074806b20ce0edc837919b0e6211c483a43b7894a07ac7e9815f00c241d4640833d1ebe502c51342c1894a07ac7e9843b02be109403082c10c52096c83983cb20d641d40e482c520de347c7af93d30eb10b1616294e0867741e407382fb1a3210940f58fd30776189c83683b720d641f424c90830676420441087b928ed0ede1dd81eb1fa60f2c839907504b60afc19a90fd0f821f14a40949f0676420c840873903ae0eda314c1eb1fa6057c46f433b83d63f4c25b833b20f9189e8628623210641f468c849983d63f4c84084990c5116f621d882888c70b1417d442588c641b42128d090d1e420a212d0790b7a118c836907d051e183c30a84a52106420421286370c4e18a614d906e8c4f42040af81eb1fa6018404782b9041a41d44b581d70d0e51143208bb0884b41f4252843102be07ac7e9801100e639f473d860b0536181483b845120de0f640479075139a10949e99073084e0cfc86945bd88c641b4307863d0c7241e430a9083053625ac29b8687096e32fa231c60f218907ae83c81eb20ce438c23a906b03d6419c83e815f0b7a41c49f8846320fe113c25281c70c52189ca5346298b7a41c49f881eb20ce41f4252847520d6071c0af846320fe113c00983b90c4f10cc8b2907688c712940e384390a4a118c00994a688c710e423145bd88ea41aca6981090b7a420c31480848b7b41f423a906b00e616f431346299cb641dc83e847520d6261c84041eba0fa11d48358dc50c5207ac840462988ea41ac313cf0120f507ae0f5907108ea41aca6980730b7a420c0f590711cb641dc084847520d6261c04245bd896e0b24a684587802249d20f5d07903d6533483b41eb894a4fc423a906b02be10cc1ec90810b8e019c23a906b002201cc0b381650a3e0ccc83a8427078220849e987b929024f640f58e87011a06649a94463838e14941dc43e1809e020a0c9c4a508662ef2003d07920da0acc033815f094203540088073287e420c25b907b210202441ee927f0326511443a93d926961d9c9e9842729aa1484199907f000e381c7e94193802201cc0e581d520d6419c23a81931fa64dac411949f26961dc41da800687a7072c83543c782be0b2c167907520de420c0e9808f1e29079e07a833300c2004403981e720e6535c51e41e783ce41c41f0907c83cf0aec0478dc501ea018403982d1078e535c0f343c7a0e2) (ReplayFast.packedGroup 6 0x20c81c80410f1e02ec3bb876d00e246ec00a90cd01da028c0cc819f273a467a00ac28f0862020c81c829f054a486491480150d3901c605d876d0f1e1ddc1478431010640e402080f5135601d4866829f054a48649148015805601c412c91eb0c4e49149319253086e12cc9268cd724b6190c00a81d724c1005607b80610562341445480bb002a04d25ecc08f05624f625e9ce05161d152e5e98bd90a962f3a6e8d46304c5209e01b9468888f14fc9818827088d371625b8a3e9b4b138c0a34d818ea2349a6bfcd6919e92606189803b0bea26026b9c0f31ae532b60b0812a964f03b46564aa5964e04bc5524d7388f635ca6bec4dd1e5d35ce25183ac9abb1d4c6904d2f966629940978ab0874f0e9c5784d2795ee2a0c1b58aae85770afc15d91d69a4b4afc19243a794fa0dac55443a5874a0e9a68fc74d0e96376a68cc127032934363a88da693331fac4cc44638086118a683c6e3230d119623294889a0b023ca0b4ceb8b1e173a5f8c03517e1017e2fb805e8ef3073c3bc4cdf89563f5a667c47929bd261e2cb8986992f1c7c1ef49c3894a270a642c71f2381320e07693e0990300fc87d4c4b896e466a616c521192d30a62c88eea878b06d41e243c783560f1a5fbc4dd27f52fce0ee934497e300846934bc98dca38321b6c36d125915362a68c4a977b0d8c5e44bb19ae635fc2d48d7c917b22f47bf4b97846208d41089406947b040c75244bb820612ea50ec059263d05660e6815881730a9405c49ef80ae0f8c2458418939f0b3432b8ecc939b075c39c92f684eb09d466f843d087210d4826427584ea2734221843f20a9273693c8445209109d613a927a937f4af492949bb8b2e15942e747658bb61d947e185f8933300b433691269323167c73549878aca145a32ac6551db9237e2cc92f4919704b49ab48c98cda2762462c5db267509d613a928a91731c8426f91571859153645c85470a9922e657f8541160122ce50e92e7165122c62ce85149153023ca0948a79d1e175244fd0cb064d181e30386389053138427192b8901f137429748078612398a3f5c665224d1f9e18388a68f87129426547c1808e0fec40c80a48f2321e43f586b98d7217ea3b2c53d20591af63a18c1e8d331c3c809468f9b022dda330c4a51151193e0e381e88c8f176c37a86bc8c530c0c60346278c464eba2fec7030d321cea2e2d04d08f6412a296c96722cd126624c852d17ed16f655b836515c916ee01180350291161e0698d068a5b2fc424c83f317e514ae02d8cc4895f0cbc7bb449991962fc2064ca5f165a04bc55540c38aa2215c42c936d0f6e109c06480c303d111f625885c30a42109ca28855088e30e8c1d58d2e88c7110c4e494050f3510be2568f78878708341e188c4884b09a46374401823e40121f5cceb0eca4cea1efc667184d0f4e08d8190878f046c0ec8190878b040c1dfc053016d0ede0508269048242c21dac6e51b9a3c1c36e4347868e0c9a1d9c035004208ca1bdd40925e90d2e20984c6868f4c742fe433f86120de41e683cf095e0d4a177c1d928350bae64d8b59166614f45a142cb96262c5c2a58b2085831b3436d8354853b1b848ee428d81c6093a13accdf0882415a125c5ed0bce18d2124c6df0e024c848688355079a193c6e890168487101c854423984d2460210bc541205907ae2b8851683cf19b46d241df8ce6177c3234175894e075c43a40b9820a015405c92b328e901ce2458fd8802303f46ea4007820a0a747da4005800a092c0029075056a0b0c83894db21050016a6b807320ce001c07581eb1fa6018483a81d3002241c483e81df20da0cf40024011802207ac7e981e704b205d4107906c83cf001c07581eb1fa601cc833907503a6077c9a4906c83bf0044107800701a609320bac00701a607ac7e98259049a41b2008d07502ea41b40ef81e720ee0044047906f042e024483d8007019e4e7a0f3c1df001e000c199807320ce074c00380eb03d63f4c83e8441227601da0efc07320ce074c00380eb01a607ac7e9806127b24f4c83e81df20ee3f3483c860f0325077e039906703a607ac7e980070666033c06680111cfa39ec0ef9071276e41cc1a2834b041e2e5a0efc1eb1fa601cc83383331fa105d6199807320ce41d40e9800701d607ac7e9806126920964838907d000b05d443a93bb0ece00148464175800e41f4039906701d607ac7e9808f001e41bc9d5889f25da41dc3b68e7480e7077c83694d700e6001c0ba810b20d603ac0f58fd300c241d40e482bf10ea023c8378faf04720eec0f3423982ea0a6c17b42198b8e16ea0f3c1df20da0a341998073100e001c0ba810b20d60e2c83a81c926c1077e146833300e6201c0038175021641ac86283491b8a41d483983bf03be0e2c1d982c30c46420a0efc1eb1fa6001c0ba810b20d60a3483a81e71f5e41ba039c587000e07ac7e9817500e641b486287090ece41f407580cf019a004473e8e7b1cea41dca39820f069a2e5a039c83b0ece001c0ba907d0b0e147c07581eb1fa6077c12d907300e641fc2228e7520ee227c83782b920f212946408d0480e7001c0ba810b20d641f42c380eb01aa033c06681eb1fa600440398e7d1cf614ac2968719067e41e497490810c0a10ec252833b0b8e132483b847708fa18dc1f585ed08dd077e003907d01d607ac7e990790876)) (q (ReplayFast.packedGroup 6 0x1ed6047808b012242fa3c5d1cb10fa22ec55f46118ac6165c28e43b5a53e146a0e3c3d9069d01a63c584750c1e04ac02794bd041e01a422786250c6218bc30f862308ba08d4147832927960ccc34492d70d4e033407583b504e61b7494f878d038e175417590db225618448e7478d9b2a357a0e3c5d50e760bac3c681c723aa44c430890e0838f175403184a90d5a0adc3da81c7169e474a3dac5d5223644bc5088a171399071e0e3810f12464eea3c6d0c7236e1844887478b841e013c31782350f6a0c249e544299c561d14713434f80ce12cc9ea434d89ae34e21a2c74b19f10b2e3a1874b1b5109ce39086dd026b13b4275803a8257013ca5e820f0d124f2c96b86a7019a034c7e6870b02561e2c1a6862f0c3e11743da83b50f1a4d8c09a412b809e4b5c0698fcd0c624f2c4548345009e4b5c0698fcd0e1603ac06a80d1019a1a9c3448475089a10c4a5e820f00d24bec317861f0c46117411a8e9f051e0de416583b50dba4a7c095872d0e76175c29881b904e504ae38586dd253e06e4156834f1d020fa401d812b1b5a3ae4104873b04e710a452d909d04e6326c5a14429a28245f48bd91610e7207921dac725291e0ab2165c70b059600dc09483b48597183c01d932b07ae3d7427584e107d2064424b81991cfe14b41658429211d14b64b3852d103e422a454d3cb009e4b5c0698fcd0e16083c3178235105f0c241aa481f88fe45ca214c0a9059645dc40f87770efa4f4c4228429099245c42e4913e903f129425484a325111ed61078cf285c730745e182e317d51e9e25486ad099d093e9e4824e8f1b0464a2e81668f170d249e5457b8bbe19cc2bd4647a156191a3b0c547168117d69508e211bda14f46e3427d8cce17d413e865a8de301e4640804100091a7640f835288cb1504598442f896e4632095c4ed02550f0e4e18e991c850e360468b84859f148c0ac415d894603f40ae8bb6859b10ec50342738a421494872913d033e4242137c5a70b4a35ea09bd3250e2504d6034804d284103de3a28b9080e3298c0978aae80572aec56585411579006e2548c20802b44540158fc701ee399c8cf8111011a4c8c1988a4d061e005491494751f5e51cc866921923d60834032801b02ca01ae0ed83cf2021006e022830f00d60a3c1138dcd07ae006c3bb89ab00e100569228331061e4c8c88a802b1f8e03dc733919f002a04dc866819f0ef248649e28fa6802b0cc4187932300563f1c07b8e67233e0c7488a8227002a059406881db25ae46ec3c6903881ef00ac7e3915900c604d4166809302060e3491493230662015409b905304260c3c147829f04de48648cf808f05620734353903901ee49141e1838f23d601b4615824d0c1e0b3c9318273085e5252139d3e904e6190c92d939f24a649341f8c4b31cf10e36166802b28e90b3688a90cd008a04d48ac810f00563f1c18e82cd051e0cc4187939d233e067c1c6922901e232ca1c6c13500563f1c1668331061e4e748cf9323051e456414d9473243247ac1e19244859b44548668045026a4564087802b063a0b34914810b071a47ac9228e4f0f2a4d44098819f233e076472f8330859b433404591591f8e03c41f8881f1f4e0b348f582af248a498c0e9833d222a456408793bb085f12d493043f1a19a445409a802b1f8e0c7490c83f1033e467c9ce812706610fc614880f1222a01148ac810f196504de015805507e202d209ad11522b246ec0158fc7063a4c8c1988135219a024c02a83f128ea02dc914826f01f6467c0cd86a7207201042174135838e043c02281a101de04c43da878f0f6e532a015c31d222a0664991802b237604d48ac8137219a0114077842f885e491209bc6a7026d04d609b802b1f8e1a9c09a81b8826f00ac8dd932303320c7488a9039008203d4922842f026e4562217c1c9021e04c43da878b07824e249148e4f28e647aa015c47500550fc688a8f871f12034c0828103020248a48dd903900820fc40cc932306621b6c36787a723d61bc492243f1820646ec88a810120720104082922901d63f1c18e842f22b2399c8cf8111033607141f8442f81a203ac0829229020646ec88a8101207201040e39115021e0c741988e5f233e066c1f8c7b507824912137d4a51a3203742c984651b99079e9778158805740e40159323026f25840f3402ba22a40e4020932303320c748ac810f005604c4137919e8057445418e80410332043c09880bb0eda1e3c3bb878b00c20cc49918fc7035a433404580ed1906028c052828f005604dc914924d1f5e51cc1f89219250e47aa137c78b271201fc922826f19f647ac9e6921883cf4c8c7e38a4d00d644548cf8111011a01040308331061e084c0cc831d02621e2c0f380eb01da03dc866922900aa0a941c68faf007647ac90c83d7250d079e88a831d008206648cf8111026202ec3b6833100ee00549718137842601743b0413599da2fca015c10f01e20114098878b0f1e4e243bb80a30522486440f91eb1c9e491200ac431044e00540419038802b00ac198822726463f1c5268dcd07ae0c3c218831d044200542788229222a01049298437249a335c20a925b08ee079c733919f00e244540889261033610bc09880bb105d005600a911480e305940ed91ba802b10c404190390082005409b81350332043c08891591cce467a00ac28f0862) (q (ReplayFast.packedGroup 6 0x18aa80ac74b08c9404602d841c9d0f0fdc1fa8b1286971c0c38e834a9c771b941138e3a86cf1d2c1b3499f99b2267a1a5c7631d0d0c361868d250696371a69bc53b0bae0baa1a6c34d1a6d336620683ff1a4a357ca454ca188ea51c2505c5b321b11a6e3a68cc6883f158c576841e8bfb17f44c2869b14152fa6564836915050bf615282fc86cf0d9c5f48369194132e666c86dc88cb11945a04ba98e962ea2376c6ed0dde32e2805c301191d40162ef92a89fbf429484990e722fd3f5e2ef8fd388b2224265bc6eb196d30d60a180dd066210341ff8dc698471c242ac880e94d7308c5354bdb97b630d27e8c18509ca062486c406b80d614e27e7c4e70a5d3f164768dc706613f0e0f883d09f8307d42e94fb5870e3f1a7d1c369159927764ee8ab8939b12d44e64cb586620ecc65a4b8b8e9a2e2a448c307112132de37686ef196d138e2cf81431f2a145c2718d949f3f19b46fe4a2b93f228aa72dc6e31cb53e66370866911bd3e2633492489f0b052c0024cfb860633ea791c309044a08b47914f7ba6ce32fc34a846c9ef335040a44f639abe14527aec0d501693d56a1c8b309e531d1454146bd8e961af2791cd5f1eb52dee3a68b7a9e2f414c1564f159b2a17a44034f0182ce0d52775cb2d0a822cf2768c58f0e5d3ac601c80250465061627281849d5b07c41e74e9f86120de49df83529d334ed41194a0586122812743cd5f0db92aa6a308aa889bf1b8c39084df0db939fe026851a9a4b05146924e7d9cf60ab26bfd3f90a2d35f608d81948dd327e43744d758e9a38526b4c3111eaa4de25d4c74d175115165ab85451681260638f89808a6b33342dd81610a69349609e803a99f7134c0978d2509f531b62738c6c99c3046c0a44ca78aae35f22d8c46b0cb1169e5d885a70b6235d220fc143083e283a64ac59919f511c64548fa287470e8c64a83a308e233821d1cd7f074635a46534e63860e09a47314e7b80aa08d273ac36b1539224613488909cd70c048ca4e6388b2135c0b990150b01397e43b888d268d396e26e8c6c9c9f1c0c3b186dc9c8b146c27184e1044e38fe110803a9c57188c1a94e2783b605aa709c59f1e52145c27181be9c1b45dc8b5847922e917162e2937b08f211fc7ef49118d421d020dfc911037d37be0a18fc688ab115439d441f82861b6c20f4d399a72294a6bbc3b30321296e3a58d76803b007452d43b5803a0ed229ac01d0a6909ce00e8272826b007409a478d803a1e324c0c01d1301287600e8a1c905300744144401803a1002505c01d14151d8e00e876298db0074636433b803a0cea6f5c01d273d17ae00e85ea9bab00749214933803a24ca6e6c01d26b51ad600e86b499af007466b497d803a25f26d9c01d1b65201e00e88068277007409d4dc7803a3732189c01d062536b600e91c6873f00741cf440f803a103a6d4c01d1d59365600e92b89af7007495d40e9803a03a201dc01d0075357e00e929e9ab7223c4424d39825e2a7267dc66d252d33e646487eb00bd33ce2ed86f5232d2fce582875116192f0e71f8588937719b497a497f894e1322309cf230c2525463368c269253177c99c48ab8b424e9a454c96b0c7d2136383833e8723177422c84d507f222a481688ab109a0e448054921806a4cba18cc3190616051a2f9c01d0be5246e2c98684922f1cfc366858f11b61612488d1c903812406334820891f7100c45848f38a4e0f0a476c01d027e37ba471c11902cd17162e28fda91bb10dc8ff46178bbe185a154c2a903810fee1ec83fa8cab19a432a48d58cca19562cc929689fb4c448a7437b8cce196a070c6e301bf165c97a401d89fa007449440298ad24c8200ed0bb003a00a41ae856911b9007600e90ba80db21fc05087af03510076014835d003a1d2c476401d80520d7400e909911c50076494837b00520d7424d8901066600a41ae92cd0aca14ec47988fb09a600743168bc31222454c48d401d80520d74966856511f6248424d88f301c2037c03690f7122e1954488801d11aa246c3508673241119561fb85db0ca924be050829891db254484c836912fd00a67e0925700522fcc46ed2cd06f500a692b892f11da00a41bf837d0c62240447d88e309a618cc46e8916925f42ec2af8f9e91bb23748c9891091db26ec85d48cf8b223c5a014c02912411aee25284268cff19ac6fc437b92421d1449743218d760c8205fc0bf00ed03760a191a3019f1b6c19840298ea623b200ec663259a159400e86df0cfe0374067802925ea0dec6a185cd0b32233c829949a803b19fc014801d1a860522659c63919371bf438d49598b2e2562610c5970b9d2fce2b490ba978701b42f686911f092ede26f880c843f1b741cc821e972301747224b858ea23482557c59f0a39296e3718d410a162872508c47b1141281e3a18e1292cf259c0cf819d21fd259e002819b21590ebe463941f0b320eba0dcc1b9005a4ca2034c06907c10ee623f804708660f640c9881307f9004ea53801307711a361cd932882bb171c0ae412b9ab61d4c713406980d2083c02792d701a63f34095862f1d3d04ae9e5804f25ae034c7e6870b00d204ac0a9820f0c5e08d4196835489532d3c94c424f89520adc356868c80d3083c0278069049d14d6386853525c21b4c36d878c9153116489b42dd85ba0b94620481f894611ec264947d014d) (ReplayFast.packedGroup 6 0x457c7ff825b093108e61f0823885472374151423984721a0c31e864928d51a0e34182390dca0dfc965860b04ea2c2a417c74d16a91a0e341856f06fe15ac372882f0c1213e41e681fd28ea0be40738c7c905f15bc1bf8d850d061c544178f910ad632d431c86d909f20f340fe8d09204d20be1bf882e8d0708a431c856f06fe15ac37284f9079a1734a3a82a70e5e31f434184b700f9226644c841a9fb7127c7d94f91a8e60f327c6c037004a052211cc2390e1e18f4324896e9e0709d491b4ee78e962a0a738ce7104b23a869008437240d37866c983cc9b13034c6c44d938b4e0f3a6c4c0e3040132a63a58ca89b0b4134184907c9aab30743a88c0c97630a6c96245a782164df41004239847218f43248c7684730f8411c426f8b4e2ec41378d84847308e41ae83cd04720d746aa86fd0e3615ac6c482c909f225ac08585cd289e342440582a7252d36261ae86fd0e3615ac31684f9021617343419297054e0be465a82c720911a0e37e86d10daa41f43414d5584720d7437286390c1608a4304906b18c20b44a3a84f902160be407180e7040231f413a8ceb961a2c2454581df159d31f62e6872f0e423a8403e4c6186ba0f32628c27518a12cd612d88dd91ba110421d91fc91bb23749024b1d808200fc0024b019fb63f842198fdc95eb22a46284adb81ea07b203ac3770ff21db403a8b2701f2435c21b90d495a3110421b916e8c87418c82e864320510e561bc8f250729252e2cb832f0c12146c3699296890308e424083e10c7e252c30589bf14d31ef43cf84330f4126fe2cb8609252d100e4df8ee725aa40e2186c51108060c324dbcb590a862d0a4a5c57107c2185c31f45a98cd237f2240c37f090214ec38d92cd0d921b3c37e8b1d0d0e221c58689b716222c0458285a924d1221e19889770c72185e30582748903185c2404885936e2c32425d3130b66080427c461786fe15947c68b1c89030dfc4b586170dfa13e41e6810b0402035c2d981db09021a0e5029473204d17c637285f08ceb1d44665461786fe13e41e6810b0402038c2f782f88be33c941858fc7090235522f7c2290c71120636c85ef0be20e4e6928330847308e429d854d1ea20dfc826871b259a1b3c37e8c7d06621a1c4bb83931b1245749ed925887270e4c83f903e872719d478186830a7e378211cc94b04722c3c4a58239072631841c9894b047215bc675863f1f322ccc5a18b21169a13041f9922f08b212021c9c94b16ea08e61c9896b189e08e21f5c5cd252d0e4e11c896b0c2e0e4c31683eb09a6454c3fec74516c90e4e11c896b0c2e0dfc83d8639045241ac1e781fd010a1e6432a86f307260fae3a28b4487270e4c1f546f38e8a2b321c9c4d30df20c1c1c983ab16da177c3398af48c2f1d1459a43eb95a23e4456d4393860e0fac13483930c2e1ffa1f5ca6907d62a4230bc84b110e185a11ccb0d12d62d0483d8b3109a60dfc5bb8ac922a61bcc5b0888504521ff48358a9304722b7a379c6f309a6454c8618b610c5a2da24a5c94b06fe2dd41bf946e929742046c99013116615ac38d86cf0dfa0cc4343894b136e499a6c9d081202622cc2b5871b0d9e1bf419886871296499c6c48d92a10315ac84092cd28dd42069668b74a0ff10f492c4ee7a53a10cc81a4af588463b9a494c30712510fae2ef867307d5032e57a8b2f019541f6198805925a13b7616486a0965f2dc45b7837f165e14ec966907c965f0dfc3188b2f16de4b34343926716ce19e45b94b2f8ad22cbc5b74d4b87ee352c76e4c53886e46a2065caf501962dc429d837f239a1c6c62986c9163a2cfc585854316a9032e57a80cb16e141e671b87511c3940ee114863e8197032c5b74d8f8dca1c8c1858fc70c0a355628386dc8197032c597c75116a926ce3a88d5481970dfc06592cd0e361b3c37e83310d0e499c4a589b31b1d2c761bf871b0dfa1b342cb8f2f0c0e4a5a4a5d25512ee18e481d860b1295032e5b78565165e41fc065837f09362cfc5858b1d16ce3e462609078888f13041f984468197159483d837f0b3218e43348f99252e1a1ca2380cb1f2141fe83e86fd0e7d41f63a28b72a0f70dfc9d08701199a0464502507987e6108c2234f95893a10442ce86691f2a127c02a83b5044602d406a9459260941de99a85d6a0eb163c97a44ff8d6e13fa7e9c5df0d064cea63dcc7b110133662ef84d51fa5184e390913287030da4309434d87020d3218bc411119d09ee18b827b07351846308822119b10c36186833094ab29542a08a5689e713cc7cd4b91a0de2e42839c5e51a0d266e305899aa0e315cc297506f81ba42bc2028db2a0db02145118977268541ae1858fc7073a08b46704b9182862e4406e407180e22cc230bd22f163e185c58d418182d205ac0918180861b1b6c1865069a66617f27e0c58f1f8133e62d08cf892371c8448d47a781fe1e9a10cc4a70431339607e8ce4a0ab03f482a466181ea1982503ca072141419e367873e986b42bc61a44e3a15e138a46ac71f11a92fc601b8bf084930df412443eb8dee0faa7c7c36f22c5018e0318f8e80370adc00d48b98dc622e2008c1cb002108660e5821899cb1294672505583965062414d4851051375690e8dd48c2f1bd430b504da7624c2c0b44ad5828612e2569cad30a822b52825c70920931b64315502d8db21b3c36d83ed289e)))) (q (q (ReplayFast.packedGroup 6 0x1b541c99297055207dc5ca8c29037d0aa62cf837f02860cc436a929701ba017415490068a1f0304283856f0ae207ec2cf85d28a0f03047ee837f1ea21c6c9668aed0d921b3c19881431166141c9b886091f22309c2ca828b169e29cc40d90648a0f3f741bf8cb28a071d4453d4481805a0a0c4ae41299b2235c42618d8281830304094837f044a18fa094c0c1090204a225ecb0d15fa130c58244a98e963052240c37f22490fb68218433208904a6060832f072a0dfc094863f045a252c6af85710a3103061f080c08727017404c83e307250f7e3a88cda851712a4067c48116ae130458b40c18516030438f8129019e182c31f8639193612f428683de819f04a4060871f019e18fc33190ef0ae209d45f9426fa79a189c9b340cf85160fb4094904d01821c7ca148f91097a18e433180bd184e50342cb80cf259a09d41378a8b156e2bf449f8a52819f0304094828b07da12f431c871f0cc6309c2cb9429017a3e44387904d07760c7438a8d8f019e0f3219cc2e102e644e2067cfaf17e6100c06782a300ea0ce44ee8b00897b3e442f69027079e0f340858d0887db04a4145904d01821c7c32083bb0dca0a3c33382290442089c0f7863f0c721c3ca148c270bda23ac37e8c9b0be250347c8850307261b742878d190c561a441f68fbf097a2e9c80381031e2d12f6a3a84bd002a100c137925123de40f490d90cf2342446402180f9033e2e6a25ec31d294201d45a784bc85170304094828b06121c7c31f863d10523d6a145c30927421c7c37293210e02143c28386dd25d2325c2f38e988473196c80d40cf97aa2b442d340c1818204a4067805d0cde1ad43fc80c1025208e4067805d05161b94965466f819e182c09480c10472033c02e828b1ea218fa145c5970a224e8419886b50daa371c1869297080a19ba067c1290472033c14546b59e4a0952145cf2f0d9a1c6c2cb86d327064a5a143c2870516034c07180e70d690ee686283cc819f04a411c85650182165c06786250c7e17dc304863d252e183c3cf87bd0eea0ee43d04625a8ea50b22d3c90b20050dde02e841880eb0a8c59a807484730ddc11c863c86ef169c11c871b0d9e4b3444394a086e73c9447342398b4e08e43058376866f0dcc5e942398b4e030411c8377044a04a419b8145065a326c312827517a6392c539484b916212746af46258bca3cb4372862504ea2f4c3df86dd1abe3c9424e89348473169c64d80c10252460c11c805d0c7e1fe611285ef880a0e4a11cc5a70252030464d9475066e0514796863f044a17942fb832d0c1e1b942f7827517a61efc11c87f90e0609bc539881ba4ca096c90947f98c561b7468480cd1abd17bea3982c705f209d40668bd30f7e3c8a2d3c3cd018215c42d384f88a9b1d1454344bf8e962fa2060c5ef0252030425f8227044202641c983e31abe3cbc2b2903a897f03040948221044e02641c983e3097e0f321c9cdc7072512fe1788221044e02646af84bf2742233c28c8331098e26342398fb30ae248b481644bf854e0884113809904521b9409e832d06964b2c2b8850f184e50343d0879f0f7a10cc13787ce890312fc2628b1e819f033c28d40c181820f321bbcc9b0c7d0dce70289b6866f033c28c41ef8b2e1cba060c2a7045204a431f86fd0e360304288850d136a0cc2060c229115251d409482a7045218fc37e871b0aca503440d82f10536183c1108373049a202c613884b0a1e41345a780c106ee2c2c55b833703dd0dde1bb8481066e1534536448187761204065454d892e0cdc12d85c515710dde81284412405030600a920f225a4184060917886e71bf438d93a10a1e01f4613407586ee1fe43b6837300ea2c9c2a648d58e8a36aa349c6932042110c8ff4693888a10fc80e412987c204a232ed027131a0f3232dd1e7087647aa11cd04f20be415c1dc8fe2825304a41bf93df02520dfc2b786170cb504a632d86050c1608b409482390e3e1b947e3865d0c7a3de4381856f1e0519760948fc70cb61814305822d04721c7c372896b1ef21c54628465b825208e438f86e50c7e18e41bf85ed0dfa3f1c02c8f78897b414425e90588a9b010c19c908687d3042c986424b8cb6197404c85f2825308e438f8fff140a361431f863d04960894114860b0c1215bc80f83290a9a4a5c0948285269a3c0a094c60b045a0894a42871f0c821b9465f936707d21a4c34886230c4233a46ca8273024a04a475c88d5091a09d4479826f24ee490490991ad22f6489c12c89f0a03f3ffc50283cc87d31c7c65f936707d233a26c2cfff140a0dfc1e64a0584720f2c0858faf203e18fc31c86fd1b0a281438d501f8452407a502c10b0e3e1b942b587150b9a28143978c9728e6198c68486390bda409a80fcd0926cd401e1bf83d49fff13e42b78fdd8c7e182c13a93de9e8b09047ef4bb980b6106a479d05f2062413c8038fe32056415c4799064936b1b54613498980b24ba436e8a1d0bd208ca4adc0f515b61edca018c8300ee010c85a4935938226b44c4895b126a524c4da437384b62ee41b987f90eda2c9c85e844121812266305889891e70a444794ea19d42408421c901e9d4310f422292049c97392c750825704b640c2750d02304ba478263ecea120450cd663e8335248e456a19ac339066a458263ecf4523ed2376811920708764832341c339066a) (q (ReplayFast.packedGroup 6 0x14ae3908ed08a0349cc823843b24e113e638f8dfc880718047a083f91b410e5603a835796ea0aa63a88ddd1a2233247088df71c2e0c1c26b8cf2835f36ec98c8dfa81bb1d1c5b640c18e8e331a03ac74d223900ce3a28ac8802b00540428107055100560198947002a030401980dd275a06bc03a93a1079a04e43868309276a0d5c316835987720d4a1abc357051e0884152835925d63c1a1acc77527fa1e8428f879f07861ef21abc7210e3e3eac7589459101506be00a93a1025a0304386803301ba4eb418493b50dca06bc1148cc506ae0264694863f239a14ec31c88eb06b226b44de89b10a0227021acc30906b2187c5e484d1121e23fc48a8e25123d0d5e00a8309018200cc06e86e5035e08a409f93630c7106be0198015274204e406080dd275a1b940d78f1523060d5c80386091e990d5e2b9860b04ea23d20d7c015276a43ac00a93b506120304386803301ba1b949d081391312117436b83571ba64c8431f40158066251c06080dd0066005436486d3079e07c41ca40758ae6174a00ac01504520374060863f0066005437287d5118606bc52688f50e1e0eec18e80cd01ae036c06c89330132024c04b841508060a8c03a86830b8a25ea0d7c033018218fc46180150dca1f5420a80dd027e00e401b80250c721d8c32e91bd096e13e40f88dcd079904fe11082271f89005609f86b5006603746d985e9004a00dc0608d7b0dca00541858c6d0dba1bfc31e401581ba0f34019813f0a564dc406080dd0dca18b435a8d7b0dfe086c6d985e9007241bc0cc851f05a245a47d585390c12309c2ca84f903e207dc3bc873f07d206bc6848fb30b76387c67585350bde033c00a45ef819e190c12d919123ea452c4d791da8b772d545a38ad9162e2b048a88a8e8a7304fc29586b5006603746d980c10dca35ec37f85e9065a1b7229ac7511816300c9568bf88a571ad401980dd027e03046bd906f0c7a12763849070827f04fc48542338ce6401209fc6b528e600cc06e80c104660cc409c813f0c7222c468481f7079d11ae5608751159108cea3986d90465119e57f8afd07f22c1a119c0330c7e18e48138d0903ee13e2019c0dd018200cc24d903b01ba08cc36a833100b200cc060849b079a18fc112918308ce1b2436985f0867f41f41aa4233818208cc386830900660374235833f194e32541148e3a88d71c3418493b527421b947bc907d13d908ce01980dd0182126c81d823288cf17bc65342338466037419886cf0db600cc06083cf03ea0e563bc85388467016419686b50066037406082330a6a0c3e24d863c8467126c31f406b8e4e1c84392871f00fa50047ed403381ba00cc36a833100b20304405806b106223cc413814880d740ec06e8de08067037406086e504661bfc418803327424ed41848f7920fa49f2019c0dd006608a46f040338c72037406082330dfe20c403586e50c5a378401983310a5616ec1138887072900ce035823301ba378411380c10dfe3e4436c8de10c5a20c43728f79061e00cc20d8886861f0c3c36d86ff1b8e412c233873f1415119e2338cf7079908ce81d80c1126a4ed49d0806b01ba1c3418486e508d61b9426e813d25d2262424e8232910f024c04c84968a6b1b9444342f1936e3222035c0dd01821b9403593a1276a0c2438682f110623de483e83570c3e0ee2235c5731ef241f497042f18c7a030403593b527420374178830912950bc60a4802f0a6901ae49a80dd079a3e4406086ff106201ac11482f1054e089c20a8639184e168c272853909ca2584526907d0b1a371c39f846b205901ae06086ff0dca460c4ae86391af6181436e830f00d5257637f88310c5a0ecc65a86db00d701ac86c49358c7a257406e80c10e1226d419886db126926de7ea825b1fbd26d648580c10dca18fc2f28059065a089411491830e29257631e80dd121651cc4ae8331018218fc114904b1a12042c1e7495d81820cb44a5d0730c7d24fe3a58bc0926b41c4060490b81ba0f32479d2f309f114d637285730a6922c638487630c551ff655c824116351a4e3498c7c8ff32c5c3a68b208ef31a8c985816481bb03744a387fc8ba72b542a787be8b4f2584298432987a2116c29840dd86fe0de406080dd07960ca4369871f0d921c84393807d0b4e14bc31f85d3082253022e9c7270e4a51d424f45a79c7200dc239440196c20fdc59843958e12052420085d281bb0e541bc80c101ba08b4114860b0c120ca436986c90e4e0f442d380371e0e3d7424f43958ffa0f440fe9053065e037411483290e461c7c4af87370f2e1dfc39a87752002067c3bc878686530374112822d01820ca41ca837f0dca1fe21f6c8b107da10dc220926e916349b4820843b24d5110e2218fd4910f08942f287148ff318143fc47fd86520e541bf80c10dca037411682250c0a1ff42b9854f0f7e1fe240dc24114bd1ff606e822d0c161814112832f06520e541bf80c1076a1c9c683863c8ff318f438acef918da00ea337d2171fe5196e38f85ed1a0d17c60a485d3823214e22d3c45b0a7115c62208c528a1f00dc20d40dd86fe18fa060c0dd0182141e04281f7055304241e840dd8182141c28782a906fe03742b585a107250c363fe8b6081bb42bc18680dc855303044a382a8872707ec2e942a98182143c1bf85070ad6167c0a180dd20de37bc19893cf185e) (ReplayFast.packedGroup 6 0x4a46988015083e1c743728c990cc632dc335859b03f60aa4178812b069a1dd41a28eeb06d22afc45a884910be1d2c4b28dff1b4213ec46592a4869b1d2c71643458e9636fa095c12b068a2b1c65485df00561d2c6128cc117d209a422c88b7157d0d161b48a150e962594232412b82561d2c6cb412b897e0d7c3a585df1b5636c40958c3685e30d14698871d0dca3264331866b055213f4312871d0dca3264331859b03f60da43a58d1d1a1634042a08abf116a212442f949911964a4a154cbdf09520edc65b82a917ae17d465b893f0e9630647eb8c0a855330045df8bcf17fa2fec2ef812b88b2135c448412998ea032c461857d05e204a43818d65070e1c743729491192a11549ca82a8825304a4065834d118615f4698812a8253032c178834d0afa35941c3880b134e12742b682eb0be618bc094925e893b35ec317849c9017032c461857d05e21c0c6b283870e3a166c14e82f708aa0aa640582a8869b0e1c61a906f0c7d0bc631b82f11a620d32469c56d05d6234a1a6c0cb070e41bc461857d0452355c1a648c3a70e230a469d1b11aca17cc1c382f7193e0b8491548c398ea032c37294911163198c31b40cb9a62032a34dc74b0d361bbc3a6882f1b9630ec70a8d0f1bea33646ce487985c230ca423c26508a632fa376c53b0b9d0e063a586ed0e9a516ca418dcb1c1e0e046ce48298c5e0052405cb7511621d4c6198d6705c209a490a40cb8c92032a35ac9191ab64cf2339c3070482177c753867316e918963a58c8e8beb135449c44658bbe1f9c3a588b508ca2afa2bdc74b1c2914f65c28d108a6b1d2c3a68d0e89fb1d2c67e44bf8e9632ba1dbc74b17f10e563a58b608197032c19cc2290c6d0c5e18b8cbb0dea334a18bc6f70df2378a065d06701950bc67cc8c7484670c5c7ca40cb872a15ec65a82f10af6032c1ca8339046604b47c484bf0a7a13f42fa8535076d13f66e59079229214d427d8e091c4234846f68bbb09fa211a29eccb70e9a1d2c4178dcb2906202c6878e1512ca24a2178c57b072a32d41198339072a032c3128f910d6a12fc80082f11aa90ede6f48e1d0a7a370a178c2f120f214d46208d211c62336c1db8bba9017347ca4c8dca897f179c25f457b8e3a15ec2d4c5a90c6d15ee31b86b5067208cc1ca80cb027a016412a85eb097e15ec304940c8d6b08cc03a44bf8cc60f341f483ce867331d4119c637019623ac00a825500b208943528ce1029208cc08f93b28467032c475801504aa0894352871d0caa3e3435a8339101608cc5b84339897e0ce235ac5e70cc61d0432c842f1ef50aa61548c1c835f1d2c0d74395865e032a154c75317d5032e31b82a901960e542d8c075258514d63a885b1187912f63508edd076b36241e843958dca182429542f19a1a367a154c0950062007c04980cd01ae239c12881ff25ae0e1c116c8d905e2234a0cac6a708a1032e065807516ea0aa4198835d070e08b40658075032a0cc41c38015081215b422884750d120f420caca9516ea005438e86e50b461cbc3318b2f0ea216c2065c637045a0cc41c383bb06ba1c7432a81950672032c405823394ca2dac5708acb169a08cc54a435781c6230a19cc3390e961ad219cccb70e2622d442f874b067228545a58459163d0656116833106ba1c7432a80bd18561d0434b8fa71ef632fc01b845302d206541ab86b50e960e521abc0bd18560d5c1cacb2114ca2b845658b4d097a2a521abccb70e2622d442f874b06732cc45a58adf1ec2298a116c331070e00544ac871d045a16a41ca422d86620e1c00a895906ba08b41ab8545076908b61988387067200544ac835d044a08b42058d5f0a3214ec29a857a8b63303470b8d1103bf0b840ef4535996e1c4c45a885f0e961d345d4882f1a3e36746fa8d0f02e6373a19cc331070e00544ac83390a6a15141ab453586ba0d5c1daccb70e961c4c45a874d10f2383c7a08e1486731b9419883870a6a02f400a8959076a30ac1ae871d0cc620a42f3840b1ef632fc36e8519006e114c373853b02d206542d88b7506721d446068cc91c2e3d145d5433996ea2a541f48751181a37746888df706722eaa2d8c713116a217c3a5874d1752347c6fa85b11a1d0ed67b98fa683d7089411683b51abe102c0f548eb8afa31221c8cdb707f2367a0a2c1451cb504ae0958d57194634d46a28cef1a9a359c6398d3f0df20e42461c0e5122122c66ae8cee84670c1c0b982328ef31de49aa475587e62c6232fc65f0ea61d54707465f9aa21d446ac46598cbe196434b8fa6904f426c87680048ef306ac3bc873e869b30cc6518d631a6a33bc1a68d4d1ace1bdc7eb457b96ea2c845b58b43169a2d645b884d70b4a15ea405ce371b4e336c6f68c41177638247318d208ef31b349d945f39aa635aa25ec0a10be5033e06784bc8be705cc9724405880a34922d8c4d70ef1092e12580970be616c401d477982e61602234cedb08d11dd63a58cd08ecb199446f44f98cca13e2392c39d07a61c2607192228bf30fe47e585f88a8b1d2c2a246b588ca2dd229ac59d0a691a960a285388d0b05147b146839f364abc5b3465d957a2aec5628ab915861d94560464389ce43e22f8c0d301aa1a92139c0250072026448e82730e3e3eca094d29b025117be2c790328ba71d1454b45bb96b61d445bb45399abe267a29ac71f0d09))) (q (ReplayFast.packedGroup 6 0xe44190840315920c0485b88f90fde21f430083f9270e3702201cdbf19a231ec20143218e9646547a0830110fe2204657884f0fe60fe41904217897e138c25f8743042e2ea452884e1060223e45304217842e138e1b18a50842f085c85b874b0fde21f430083f91749085e5c98b8707f2180443f8d31109e085c5c444e1876a08c225fc74b170107ae3a181ea84c31c443a594831cd6385209bc74b1a1e27e41308136897b512c1b78ee689533d045b444679d0e119a24ec6df0c85125e208884a859b0964166448189c223ea232c96b00bd087ea18821e88ab0b0c4e6442581fa340a166c4a5059902e644580b8883f1d0c77d8ece881f1d0c77d440d8ada3e2a1ffd05b0e750e06324838087d709fc41943dfa8460c044179195270e38521e4c91718aa0f1c9c28191006a008401b8f051ba90f1e02f9314876f026c91043919b920c741fc860111021fcc1c843b58dc61c7c33381ee87233bec19343878aba4c1a1c0c70f0c6d0d7e3a58070869b05841aa434b81e6207a0c1c18315350c860978320868b109460d43399e924de48a68f1d06a10cbe0ed8350862f11242eb42f195da15f2171c4490b9d0b7e331871f0dc2326216ec74b18b50a1e09786b31e1e1c4a13dca6b06d20dbc54c42778e961d8458642618e9a280212acc99202507de387805f0d7907ae387805f1c162bea0c1c70f030506be7d18a86832b075445e418780be31da0c1c05f18ee055602f896e82874d9c415828501ce28fa095c05f202504a602f8fa081bf29f41b88af08197037c17140a18bda1a4480c40758b32173a02fc943000d01263538689055900b65a684591641001e69880070e7e1c0c19c400780920c2c06580751dee0e6c372802d0b4220e43f5899900be04ac0fd943b1dea001c1ae8d3716c615dc55f812d116a21240d7402d80920c2c065839d00ea061c7ab839b002a3c940aa873f09021b3438188db028615b4175802d079e0f441ae82d10c6e103c05092c2805b0c2c0c1873f005a236c3818f2503ee04a4415863682870054792814303d6468c20687d082ab032c4a380758092032c03a81550e3a3254185839b04fe0a6c1e892f30e82192425e415582aa0c2c1ce839b002a084412a856d11b609840ca8ecd258a0ed20cac6e5123635dc204819484c3034481782c507a106560ca849684ab1c7437286550eca245c12a41558c921c742d4407580920c2c065839b00ea08a411382a105360f4423a86e513b20c2c1cd827704fe0e74792815504c2168c9798edb031a0b744884261a05e1b944ec830b073a005438e940907d61dac22841558e3a07bc9798d3280eb0124065830b073a0e6c108807500b20cbc3e88ce1079e0a1c331940d078d028655f88bb0f923b9c88e825f237e1ff47068751067a2b2203ac0a1258601d4050c04904c20284185839b13be0b12050c53b0196005402489170b7e0c2c1cd82610d123f1c1e582d106ba02f4324839d1eae4f3421883bb058a3eac0688d77032200dc236860b04f62a1454a8b2116862b2c5b58a650a5a1714050824102aa256c851427b957e1d2c45d87c916d22b244848a8284c3012406583d10b6240bc0fe8f251a7a04a43a040cb80920c2c0658ef718ea0124792827b044e032c110813504c20c2c37285ef0c6e0b7638e8e4e84f70984024830b04f6098406588b90e0618da13dc3871969098663a80cb0dca182483a40df85ba35ac16e8878819731d402480cb01be3c942fe863681bf31d406586e50c125242065c04904c2032c02c80df0dca1c74381827b05be3de430e898485bf0c2c79286e5044e04f41a542a99cbe472a130cfb500910956185839d0e1235da06fc339019731d4024830b070e3f1c1cd80590fa2084439286630dca037c670839c8093192406580491f1218da094c6970d2a03a2065c04901960aa417880cb0092165409482df17e20d1400a831705d609841a691c504a90d3609482df05e2032c024859517e20d1400a831705d609841c04317a15e0c5a1a2c2f118e90c5e0a18e45081a0ffc71f42f18092032c83482610c6d0b7e06580490dca199c3094261819601242ca81290dca47ca094c0490196098409485950e3a3172094d38702510986065804902520984834882905bd098609488290af909566db8e111c3a37741c884ee825318dc17882610e3a032c0248595252e095409481eb0cc60aa46aa853d069a0f7c1a68dcb062e41e43a88e31068a37b21a6c3171992385c6db8e1d1bba0d16269867285e30bc431b42fd9b160f42178c0cb04c2095409481eb00921c742ca92970cc60aa429a874b17d21d3465b8ddb198e36d470a8e1b09a6119216fc0cb070e2e4402488d305531c147e8426198ea04a60658947019601241c390670ef20cc2024c04916ea0124094946e8093192406580490e3a4dc431b417780aa0bf2024c649009104a609489470195012602486368257107c00a4049825200543178229009204ac065812911ce07ac34d40498256032c09488e703d60054218822928b614d4154874b1eaa01243a68c3a809335d43a68df5198e285c509824106d213543758abf116a22ec424885f0fce1f241e4931905e217842f1804902ee1d6c12f82610ed20b7c03b42f18cc6179c26a858108a61962154c0cb025204ac4738dcb03d700540a1859f09c615640f5412b8196) (q (ReplayFast.packedGroup 6 0x138424d8d8d1dea0a8c095835d09c20cbc24d83e903be250c37085e506aa052c111822b07c207ac273893b02960d7424d8d8d02560fa433586e107da1cbc2e683ce87db111c3bf43558c16329a197c2a309c20d741878d8d1dea0a8c18781df02560fa4270832f0ade182c1f082750a590cbe09583e90dc219ac295835d0b2e0ed40f7822b0da60cbc305851b234a47e2197c6d50e1608cc0a3811906a90c3e095862d0a790a8e270835d061e18f44a1840306ba0ee41974157960a0d741b58f771942033c1dd835d06660f3414d82a307da255c2ac84ef02ae318c59a866e8ab3447c63191a68a5b14b4587454b8ace4c8227cc827213a10cc25fc967097e4622277c571201d12fe4b3909f21e10c4e413832b086a42720f5c31300761e344af81ea869b17a41a64447881e34ba1a6c70d06260d3401d43e995522d8a1e3c7210b2625421b5c70d078d0c563a88dd683bf250c7fe81df097e1c1c18a854106ba363424d871b1e160dac2b4862d07d2349c1ef83c9084613e422384ee89f312fc0ef8f990a8113be53a84f9153d0dae53c8aa306d62baa25fc315080713bc25f43c994fe2bcc1b58aaa862b250c1e441eb862a07aa1e4cc770792077c1ae849b03ea07f42014541825614f64a1830c89fb1d14609441b825610a20efc41b09fa077a20dc74d03bf077c5ac8751083514b6539836f153913f6553836f14f5106e5ba81df83be106a1f4c4fd14ed0f7e2968a7283bf25ac0ef862d0a79077e1ae83cf04621824302835d12860ee42a083df04921b7c309863306ba0f3486883e90daa4dbc0ef454187724c842ad832e83bf3bb40ef432f865e0f3a271cbaf0a8231c2130cbc504c2307a0efc4e31b72077c63c8e2283bf26cc3a88c3f1a26077c70c44e389c6303a2a3ceed1df515060978dbc8a7b04ac71441458bee18da09ec13d028914e61a8935d079d0ce619c870b1ad10cfe0978c048257250c095833f18ed13ce27993a0867f1c042fb835d09c2126c38d8569067e0c2423885351be6005462b44ef8e8a349a19fc4e106ba1c0438d85690bee18e419f8d270e8a12fc6f990670a690cfe1ae84e10e021c6c2b489430492159424d894718ca14ec19f8aa31a962a7219fc4ef0e8a0cfc5a245358e0238aa296ce7515c911c618484712646088414644fd95420dac57444f986d62b9a279c3090e0200544e58631051913be5a08adf19f6298a124c7230491138e3a88c1e89c3250c25444bf950e34ac55944a98d1e12063a2875116b511c618483b308d30d4c7e6835501c6059a20dcd81082729ec577836b154d0a361aa8353051a238a197c32f0701100e1e683811f564e621efc35d1b2631821e4c35d079d0f1e18a92de87232d3c3e74249862209249bc40dd81ba2d4a1c0cd2d14410d163a88b68830705844c0413b890204ec20981410a3904ae0c1812b0bee12f49df835d06121c3c1a9870b0c6d0cfe6a58cf519f62e72113c81307f5085e77d874500e107ae2748cac82570d141ae812b03d6005411082270e1e017c2fb86371dea085c385835d067d0d8e184802f01ae3c021abc70b067f0c2419f41eb83d60d12095c70f025612f21a2c9431ff90c86544835286171fdc6d282428163106c5dc80b085bb05542be428782aa32aa130cc17068a2f8211bc5a1041319b410441558bee0e040aa42098e7e06be3648ef082ab1c3c8098947000d028601c9008800f05543a180a10e1e001c0d7415584f6028209bcc95196902862be80a10e1e001c4b740a1826e02840aa88a529050556963813782aa04dc2ce86e3014219043a182090cda07bc97a88c90a5608dc0aa86e30b3a19b497a8390846f257c3878b83188e31a40b983851df9082605086410e1e08dc1e4874b0142082420188f8846f082405087430e96229466e4209814204dc5068ed912b21d2c62c878a826f02843878137050e372c1048261046d0a1e09b92c6841317743878209171504de1e38155026e283448b832084c30c0437785dd0d620a1c3f787e910fa13cc3ae4237a8462dea104c12f050e3e3c2a54137814204dc10488f90e9a321a104d2c7026f0f1c09b81550b3202842ee864106162afc16e88b5111e19241ab8bc308a624dc322413781421d0c50688a5159902860aa870f026e19b405086e30b3a4bd4a3580a109f2055209bc0a1041208dc417869902aa1674371866513b21d3409b938704c108de9638209814217dca25820925a63b644ac84710f221d2c45a8de70a8e2afa104c1550b3a1b8c3a1866513b208243a58403063e1fbc9c3887d095108260aa86650b3a1e4411b874b116a348c38986290a760fbc8549077041102861b183df02aa1c3c417874b0e9a2ea48098dcb0cca0a1c13092a1284a4f3405043dfa58e0d8e1b183c782aa16643c8874b116a28ac376871286c705545568a0d08d20c8616e830b8b321bb216ec74b157e317c63388b509aa212403884fa82ab17dc0aa4217949214e20aac70f02aa085a165c30b1da9085e16e821705960d8c65483010e9623e46d142cb842e0c849c382ca86430b7410b832106c70d8c654432199520c048ca874b1b410b7616e82178afa09ec3a182170e1e512c3a6874b0642520c80983df28b50c8638783210dc6165c11883b507224bd415383c688070c0c80543918e961c3c35e8cdd284651aa190c74b0e1e) (ReplayFast.packedGroup 6 0x7c565418389ba060c894424d8a5e14c4274845a82531404126812886a3483491d825920bd0d3e69c8afe869b182c20a433d8d7e1cfa19ccb2316ee130c5ad43118046351a141c08f19fd0936222843d24dd050675088dc807300e4124814103e71b8431b414183e61c7c3978039049222c209ac1411abd00e69bc8cb100720a0c09a85ed0e160c4438f824d1e3a20341ad86dd0e52188c740424d83e60e4ca0e824c85073d2432881f319621c7c94b872f04971b841184135a83a3d24141831119624de438f818d026a1944625858304963d6c9da8230826b0ce418892351e920a0c09a93b50d8a07cc658871f0e5e198c11843398b0a07ce0f989430b1e0936124901283e71cac39682490e3e07cc64c8943202507ce9bc8cb10072064419c83791d5100e69c28e52804b07cc012834d006e00e403e8cd714d107ce012834d07ae00dc01c81f3291e0944313898d049a1e1c9c9860f0fa61e5c07187a1011e4e2c995834f29621cda0f9c7210e3a1c7c391803700721e141a890f30b664c4c39a807d0f0e4cac0f983a30e6e0b241e8838f08b631fc19e878086a31b44364871d0e3e1f4c3158884869b288c040806b81aa01aa197c32f002a2a74a4e801f156d0cbe621801f0b7a2f8a190cc4d14b625ac6bc430f85c20904a32913486134a043eb87ed10f61ae217dc43b05810bde115822300750b0658e8076857b2b3415cc74715810a8e0b3897d02c90a3636e92e9024e37aa134c0f500f508b604782bd038d08a623f814588661ddc40b93d307b2064c1fe860f0289070600f83671ac906f60e081bd02364f0a049c6e10125089654a826915c1081e23f92c10325080e0788bd883d735047bb8d95065a12720f2c4a308f223020efc4330f85055e9c4936d0a4e12c44a681e2827b248497441398e8a2d02095c745181104a682184392089037e04281070ba9036e042808301a6421206ccbcb17da1d4c60f40d781ce265a065c81b14a1025e010850e812719a49534089a75e1cf202fc753150500c68f384b123dd00be0388efb0cf20322014c0811cae39fa00fc0292592150402f802f0c5e00a402f801f019a1504018802f01120c241ae870b06c617943708f5b0582374c47892d70c1609d44a2837113890226187802f861200a406d80d901ae0334017835d13ce27ea02fc031005215041b6862d006200a41b68541290a036c06c80d7019a024c044801f012e02541ae86a113ce4b5c1e482fb1a4e017c24d86330826081c1ef84c512a64a3c908922520c646ac91f90dd23a2019c21082b904b6071414893a280bf00c4014836d019a036c06b80d913ce0d741c0403180521504018862d1052032a018c541005200bc1ae805f006247644df8ccc8063017c2a08029045221341ae803109e6286450f405f8052017c065c8d9125a0dbc470405f819600a406680db01ae03644f380950a820d74319849b1062037c305888700be0664482815680bf00a41ae805e81bf007c018822e819700a406680db01ae03644f3835d13e60d4202fc0cd003e4b5c06b8093005e02540a38201045900a60ef80290e1a0d74184835306ba077c18480290e1a04f4369833100be1c8c1a6872701be089406581290c5e005411482f70f2e0d5c09c8d4926561cdc9c587a100ce1a743c382b1011e0ccc31187d30e6a12cc1de81cf192626a2094c4050aae1a12065c1df0052017c09e870d06ba0c2406f862f0c5a0d34065854f1c69032e0ef802900be04f4386835d06121c7406f862f002a18b4114834d275a080c3c182f703ca1e5c3a180ca81bf0d74014812b0252037c24d865e82530d740ef830900521c3409e86d306620d3438f872300be183c28f80150f4204a411083210f0e308c146907d070e07aa146c01508620eec19981391d5a23b499583d70e6e10ac410948113521cd209ec05f0052077c09e85e5100d04f601481df06121b9402f936306ba0a8c02c832f0256077c146805f00520c24151813d1656016406f835d09361b941d982f708ba1d8c8448dd30c6225dc58383551c9615245a8435597ca1d4c608428d851a077c02f802906120d749da86e526c60cbe11087150076187c1b5428d83be00a4094c70d1d3d017e1ae81df0052017c114870d061204a4391869d051a0d3417b832e869b01a41a9432f8e3e1c7434387870f2e1f4c19783bd0e690cbe38e871f0e462f6c61886791ac10a36184870d06b104a61ae81df00be00a49918059044a0d34403405f80be00a4095835d13aa037a02fc02903be0d7400a89cb0c6d00a6094802903be18b402f828c82530a3409581df0252037c1ae8029061214d44c2428d98ae04a601481df002a18bc4a1812b27ea077c4a1812b0052005431884288053077c1ae802906124c8c09c84690e0e25bc09442558a762bb4175412983be00a4094860906ba0c24991813908d21c0438386c90dca0952094c35d06124c8c09c84690e021c1c20d4029825200a40ef412986ba0a8c1dc8538805304a401481df06ba0a32151c1df06120d74198428d8e020c249918225051900a60ef802902560d7415180df81be2d8a151c70108e100a60ef81eb002a00a431b41eb86ba077c4a181eb044204ac2798a0683d70054184812b06ba32d42a58a0683bf077c0f5812b074e18cc6c641eb89c2077c4a180291ffa31da0efc32f06ba))))) (q (q (q (ReplayFast.packedGroup 6 0x15d4051877b231e00640cc8103235e066c881811d065a52d2051c019033247ac8f784a702ba0344093818f23c60e640eb91d7014642cc08081050206406c8ef91af1a0a171c1e087b915b5028e0ae80190332478c09380d1031e0e648eb91ef03ae47ac25380eb0146477c084901b00c20aa47af40a382ba00640cc812701a2063c1cc91d723c60aec8f781d70522028c80d8107235e068418c9102814747ac8f784a702ba1b6436786db01d63ce479d8061007e35cc1d691e908fe0a348f2401982da0d2c8d78107056a42cc8f780a3018e0e1c8f3801923d1028e07591eb06d647bc25382b521660d2c8d781072036042c8ef80a302ba16dc28f8381228a048c4b640a3807e21b4435886f28064fcc4208c8101460b84267434b8696478a1c0d1ef0a4e479a1bbc47f1bb226e21a5d1ef039647ac2e382b5216603ac0f491ef039647ac2e3808b094e0dac07587b30f7621a442285b909921cc439c847b23e24c4c8f48657057621d403391e6856b47ac8f784a701d6040408281032036477c8d780610b8e072c1a591e307820ad482a87b310d20e342db83a3231d0d2e8f591ef020646bc2e3836b01d6451432787b302ae479a18cc04d06310bd6225897685a7057436c86cf0db6034c79c828f0522087c8eb423d948647b2103c4a323d1080e1e9918e82fb147c4e1415d82ba05b68f380d101a603548f591ef0b8e46bc6d490b30b8247b40b691e902fa11dc23f91e507c6182c224837682fb05b48f480d101a603548f585c7235e36a4859808b020e406c030810b23be129c1b5817d051e0a448eb89cf1d9a47c432082b70d5a006c39985af0d16210a0bec0d101a603548f585c7235e36a48598107203600fc030810b23be17048f684a706d603ac45087770efa4f4ca0188451902132c16c83ad0b56270c21691e50c1e182c224863882db47ac2e391af0216477c06880d301aa36a485981072036129c1b583dd08f605b450887770ee64f4c408936b0b4a117a0b6d1eb08f60dac07580d3051e0a448eb8ecd0c8211844168811280620ec64082e1099505768f591ef094e0dac8f3815d216605f48d781070216406c8ef803f003247a423d838706960b4c4f14019820e406c08591df02da47ac253836b01d60064264883d27e62284147829105e9006608591df0116019c8f584a706d603ac06a80d1019a3ce423b847f040e194c8f291d707c628fc158846f0c8200649f494a9292a28c40e8914500ba463c09082a280330a4415883e300ce09c410580191bd613b411e820303a207548c78121228908f69e984270a3e149c4f0935d228905f6045806723d6129c1b580eb039605f400893d910760aa4264901b08ee11ec23f91e923ca0144226823c82fb05f480d8109071d081e23b847f085e0f8c8f2417d839647ac253836b01d60354154883f10da1324267847708f611fc8f491e5147e15d40be416da3d6129c1b580eb23e205b48ef81092036081c139d1e908f60e042644207a3e205b48ef81092036042c8d7806706d647ac1398207117e0e06154883e840f05b48ef810b235e072c084901b23d6129c1b580eb01aa19f4340820723ca0aa441f886d099216e423b8575147d0aa61b59403190509ce80d91af011647ac1b580110ece320a0b6c08b00ce47ac1b580eb056e0e043d3415da3ce019c8f7836b23d6041408191df235e05b48f4809102ba47c415b86ad084905768f483dd020646bc08291df0202406c03391eb23de0dac338815d04e647920aec04303ca11e441f883d02ba205c9e082b107fa0aa46674273a3d20f7408191af039604148ef81012036019c8f584a706d603ac06a80d304e6475c1588bd913164f4c30784270be21a842908cbf23da1124454427380ae0a7c412416d820646bc0e5810523be019c8f584a706d603ac13987670ee2500c9b6884517b205b426487a723ae0f5c23b842f23e109ce08191af039604148ef806723d6129c1b580eb01aa3ce41c984c90f4e11dc8f8827323ae2f641d993d302d909ce329842f1732188413943b3820646bc080901b06d60e9e004879a82db0dac8f5810523be1e9c8f884a701d6132423b8653020646bc0e58101203603540688f391e76109c451851f0a4e183c8a28b990be2475c3988d0510de16e42ba8eb908da1b7401b870702d90e4e08191af0202406c8f5836b01d60e4c00143a38a3e405a1c9c105071f477c15a91e28007018441f883b280600440018076870f406c030808b23d6129c1b580eb08f613241c0c83b06e305d48f1436d8872479a1b5c43123d608e48f3843322ca479211ec3e304790d9e3e891d685eb273c8eb423fa6d608b629091ee8457072c8f7420d894a03e4264883f27a6500c3ac41cf803e055442a40af8c620052034c7270cd601a4305829f093d01a6393866b0c16127c057899b28ea19ac393860b04560a3c24a8069047e4b5c9e893ed0f0e1e5c3de87a127161e14252820d0e6a0e3c0e782f480d3182c4cd947506ce01a43cf93ed0f0e1e5c39a8a690f7a1e849c5838f039e08b21b3c60b015e266ca3a822b08ee4b5c33886c90da218ac9e8895f052a1c8c9f687970f7a1e843c283670d5a4fdc30a93e4847f08fc03487d2845b346c116436794d2006c3de43638e463d64995435ba66e1fa498887fb1d6a211c76943598bfe0d5e42784fe86ab) (q (ReplayFast.packedGroup 6 0x44c07784a523cd044e80d87670472320a077c1cd271201fc43a898f1ede0ea48f14097823e002403d91e505ea166c0f085d680f701ec07680ef023e406a03dc199001216fc000807b269e47ac8f38431094a0dda03dc199203626948f540638f7208ac0f44053990603b468b4029855e03a2004d1ef00a647b48f5800100f606640319145113a406c00491af012e14848f34009800200a40319145113a046403d805323da47ac2e0800923ca016c79c8f3b036a06ac0db86a326ba42cc8c78151121e05340698f15168e10743978579091247a204bc9c90f72274c8f3406380a647b4291815323d61704031407ba3d6014c8f685c10012479402d802925a2451429180638a622ce2001c1cb01fa20fc420800328061ee4641807b15b642cc16b8047a8ea477a004c05323da47ac0048431000247bc2e084a7008e46bc0319145113a406ca1e84630ee2066442281c31181018e0e580fd094e170429180970432018c8c78113059e276c3ce8199108a070c264406382b2070c264883f00c6478c9d283b102b505660cc81b106ee42ca04bc0fd10de21cc42087bb0992056432740478002025c8f7805323da47ac02391450a4605fc8f340478002076c44e901b008e0802063c04d018d05660cc81c280a747ac000805302b208ba0bfc1e7138505660ac91e5235e03f40048431287a1dc4422817f038647bc2e3897e8387000423b847f077e42ca0bfc15923ca50f43b687b9235e03f40cc89a5216606c48c781c503d2171c8f7415988920022029d1eb0012014c0a4c44923c9014e0298b492035014e014800100c203e4a1e8767271201fc023814b040247bc0e181db03b2129c8a2918f17de478c0ac8113131e0e341d48ad90b4a05fa023c199036a014a004c029000200248f28047269e406c2b5851f23d650f43b38127a6da270c8f34097a31e06ac4fe40318ece4db40188ce280a726948594047a3da00a42a791cd23da00a44594009808e00a400488b323d9011e00480290ad5002602382f50406406c8f591e7087600248d791ef0b8e2c12004d1e70a3e274c97680f908761294029805b005200240a4949f036a1dc464190b2808f147c8f391ed012e406c21e812708ee081497691eb094a089c07c91af00124f4c41f821f0991002623b91e700b600a4000936b084e47a40048a3500ee42cc3b4804727e6463c052815903324b448a24227894a10f4672883f27a6500c1d38426824f479c21e802900024c6c1f191e9024e4dac8598821078a3a943dc91af033227248f7409780b600040404053a3ce00a408c811b25fe45148c7847700a6147c0ac879d25da211404b91ed040a406c9d491af19ca47aa102c9d323d5025e0298029012e15cc79c8f3b0dfe05b63018d4080a700a408c914523ce016c029856b23d9014e0008525064210f40b64047823606ac1028015143500a6023805323da47ac0008227087e11148f2901b0a16144c014422780a647b48f5804723de1704582404780a647b48f3822d23ce011c8f2843100a647b48f584f11386089c4104047808e10c402991ed23d613c4203844d2036479c13490b3078a46bc2e4822d167109a61168c83044e1db2023c43100a647b48f584f10002147c8f380471322395c134404780a6479c673851f086247b48f584f100020efc859804723ca1134134d01b13a6089e42d8551043f17048f740479386011c23f822680a747ac27880010a2247940298477043e08be540901a843f0874021943d0ed220541fd91e6843b10cc8f34053a3d6080c2b387f90a224794000847f21660f1402983bf235e06640d8918f043a4b5c80d421d838a03f4a1e876d0f72172c0f44203819e47aa0ced1b9166d066e5a791ee82db020480d4127887a049a0aec47d23dd049e9dc8c82823f2d248d7411d8296051c08f8514820b231c967941e8207012c06340eb8002395a06ac2c9096e0a22069d01b007e016c28f8f3b07ca0f9c1f18bc923d2479c11c91fb25f103364b69144818f000496b40a988fe1f02053d1ed0033113c0428001800242cc080901b020a477c8f780a7235e47ac1b580eb0152475c14f8018815301840e585c7094e023c1588d0517b210943dc940303da0b941344019800242cc080901b00c204148ef91ef014e46bc0e591eb0b8e129c0ae86d90d9e1b6c07580d31e72087c8c791e3011a2022000d1ef014e46bc8f585c7094e0dac075808b018e132441e883b10824fcc3dc801920aa0294000803f0022406c34491df05aa02a200cc0cd2206029c8d7801901a206640ce8202818f47ac23f80c723c903368f591ef014e46bc2e384a706d603ac02281a106ee47940638dd90149031e00c91eb01aa11dc23d8a3f23d1029e8f7815d01aa03440698da9021642cc8ef80c7220603343d180a7051e0a4416991d7231e074410e8285033e04445e840a7819a1ddc06880d301aa36a48598107203600fc00c91eb01d6390c50880a723ca47a423b8a3e819b034406980d51b5242cc08382a92035031e06880d301aa36a48598107203600fc0ae86cf0db60dac8f580cd1e723cec08e805904260cb450e83d7046a08bc2fb860b051e479423f8e4310320ff2051d4871c8500662ba80190146463c06390b3033e440c02c815d0aea0064051918f018e42cc0cf91030ef6066436c86cf1e723cec7bc40c782ba) (ReplayFast.packedGroup 6 0x1f7c80d823905821d9c01480ef228900a6090896c801f002c22480570002122c05b8bff07c63cec20b867f13dd002e04090b3001e012c8f791ed0012440c00091e70a42002c05b8477091647ac8f289c310263662005d1ef23da479c290800f0012440c005918f022202048598199012e479403991eb06da047a007d1ef08a6018c8f5400ba3de47ac04090b323da114c00491030b82018c0238095035a46bc0e580bb01fa07a43db87bb274a21149c7914503ba048400591e509160db445f807f0132000407480c308dd002e07e85c1039607a43dd88450f6e1e3c3d9809908a600248818001087e2f7445f800b001e01fc0148010812b011c04090b308a647ac03191ed0b82002488188c7091612348f290a909ee173c5d04047810242cc22991eb00c647b42e084a70332231c23b848b23ca10fc02384c9107e4f4c04a4047a3d60204859819901fe011a031d01b01f2018a061c641055e012c951803b051e09e4105827d23ae09c43e680d28177170c004910307ae0f8c8f291e709ee10d429080c28103020406a91ae8103114c04080bb23dd02068f691e723d610e40634051a3da0024881800103b60204010805102ce479478994a2818f479c8f68009220647ac00b8199033e463c075914523de170429284a503aa055c06388570e86154a075c1d925b60484a0485ce81ab002488181a1002d02ee80d80ed00c747b48f480092206406c02091eb088a17042538077295a1d9c9b6807f00c6479404acc2d23cd01fe8f484b70d5247c2031d1ed23d6170480d8445094e0024881804100ee1dc442284c908ee28fc2ba901b23da47ac22280092206010403b876710d2170425394ad23ce14843a285b480a74ee403b401780a6477c03f901b002e01743058239115e0a3c148836680a701fc11c807f2036005c02e80092206018c088918f012a043c8a2800b021a47ac07980450002014c641847b280647a466b821123de475c253815b235e03548f891e303ae0a0a031c01723d60024881804500c647b41b6807f2036014c64188af08ee1da41479351026604c4278831d0c16045203fc0eb002d018e8f580092206011405d901b00c647a423d823900a5018e05d901b002e47ac07980092206011404d808723ce08e417d8053115e1d9c3b48477051e4e2403f9351026613c403191af23de078c8a2896d202e00d43b58125231e03ec0e8817927660e2c0a18fd880c747ac2e580628177290c00bd1eb23ca08748f591e513721ddc3c793d30012440c022801709ea02ec09891e713721ddc40b93d30ee611fc045806707b2270c0c983fd0eae1bd41828f3281770024881810f022245148c7901702fa479a00bc9b90eee1e3c07980450152005c09940738176122c0008ea5001212e4000805709160f8c20e91eb23da02647528bff027e47bc2e084a7029201cc6e2949726cd05268f7851f0012440c79c8575030a06240ca85eb0546451205dc48b00ae0f8c7a784490405021e22491eb0176021c80d40bb81e605248f384a50012440c022851f13a601dc05d87a50ece1da49b693f3084e005c8f78159231e07440cf85ad14660294457817909e215d423b828f07163f649488415028737140a1415b8012440c0d085c700c5056628f91e7029203cc0049103008a01dc252876726da109c00b8159228a07748f7806701160264000815b096e03a4157837082b7479c0049103008a03cc03b876700ce022c8f891e3058605d20acc9d302a74bb40a8c1e323dd021e00080868293479c21c823d0471044e0e891ee81f7076c00480011c4e059c1008021252a250c2ca819a81a70b248ef91e301f625e2063c10f0a4e29140f14097985a4c045ee403fa87a2f9c0f24009a3ce031c8f280d323da00242df8435007e13c404b914527ce215c077c15723dd025e004803f018e034c65384f123ca0f648f6843526ba05748d7403f807e00240008f3b01de025c85991b50226451408c8c952969044e00080d323da031c8f284350a4a044c99383208227034c0a9853081df000401f83bf2166025e8f580d323da031c8f28435007e00242df8001094a070c07980970992406c41f889d27a64e348a240c7a3d6479c06991ed007e000421c80c7107e500c08991e901de42cc641822e81df122c1df40c7a3ce03bc0a480d323da10e4252805b001216fc063901b01f2132423b860b0839052601f8f8c8227034c8f6843927a608fa077c4f123ce034c8f68439007e00242df80010226052480d80ef107e500c42c8c830aaa42cc38783bf0c16101c31f40ef81a647b421c80ef04d242ca0a4d1e701a647b421c822d023f113419041138a16034c453800881df00fc8f58001077e034c8f680090b7e03e4222807a81a700040048a81203616fc79d91e701a647ac11c84a501f2025c8f2851101de11dc10684c90c1e20fca018c832166124c2cc860b184e18ea077c09723ca03e401f80090b7e0004752931b21660f8c13940d3a3ce47ac0008a81203612940a48097807e00242df81c3287a2f9c460407b88ee122c10384c8807f00fc85981b51292002201fc009007e2522031c0ed1906018c3b6403f812e406c01f807b23ca016c0cc80090356463c077914502321a8c9ae935f23d6034c11c805308ee11ec7a791e9013211cc0c18e8f029a35ec80840efa03603b4030808b23d6))) (q (ReplayFast.packedGroup 6 0x1532075c1f7150903a61b0830e81ab1c841b140d38b3e04ea066c6e303dd031e0e78a9a818b017444c40c38ad24b32036c06d0bf5027e26e92fd0aae2fdc57692f90a65027622c817303463454a2081c90fde1fa43f8889326221fec3d792a50afe3b4c0d386b709b2136c135826d013e027432284b526d102fe5119165093d02ee1708dd1063d02de88a8719225502d61fa9397226902ae3f7887d0d0638a2010c64900424d5201bc0ed1ed21bc2010c96b0c6e163c7718021006e1cf447540378dc2163c39084b70c9a12dc39f86cd27661a5c5cc8f9908de00dc41986e1273a18243094021a666163c48b80ab016e4d540fd81f50c9207f46988bc301d225ac39f87410d2e1b349d98e47273a008401b80b508de173c05d86370812240205dc1fb0ade08cc31a40b7a6aa039448b858f03f602dc5e140ab8b1e3b6c2c280ab016f12dc3a040ab8b1e251c05b80ab067a34ea05bc58f041102ae2c7891701563b6c2c2846f006e3f040c740ab8b1e4ecc2c483ff0d8a13ac95584b71a7611ba053c327064a007c1808aca814b007c5f44081810214ec57680a51a6225ac19b40a588163b6c28a40818dc6020438e8c38810314ec040851c81335134a25896b1561025e3078638812b231479b92ae810f102c2cb8f0d0ac6020602c811c80ff0d3c0648423233901ee5818b0b08b22bf2016c02d16e101ce3f0861680cf2c849eb8a6480c705cc1ad40578e5e1b1c1cd40538d8e0e82028c38906a5012e00a85970ac64cb494b4047a762192c0c040458e8a32ba01fc01f0382055456540318e8a2db2014cd2f1f09006630882210d49005e668874519a9004600f827b15622ef4565400f944606f2005c58728fd00263a28c448007379417c400186d6004400591af0332005c85991eb001e000407c80188003000c8f4800123ce4daca4f87710022002c8d78199002e42cc0078009220633c400cc45720350046000800f23ce002c8d7800323d2002488191eb00224b6c80d8239008203e40294011a3d6000400591af001e479c00191e91e723cec2df8011003242cc079847b289210c497d80508033231c0828491075d00468f5800323d2479c255901b047200c2000c00b235e003c0ed80010022080400c80110a3e002c8d7800f03b605ac6cd80288063002c8d7800323d20024881804101f200fc03b91e50ee22114264847708f628f485940298012283c8f6800b235e076c0019103000207fc0b5901726f24c849d0918f0b1634bc52a8c6b02e62b4a00cc0110a3e002c8d7800f03b6000c8f48009220600044b68029004204940918201231e0cc48f7858d25b215e411c8b0314b2158c55240118a3e002c8d7800f000647a400491030332004480d804100c600a48c791ef23d608e40e8857901f24972008c51f001646bc3c9800fa3ce451400c8011001e00248819145021e000c8f491e707ba12ac033800b235e0244018936b008e1e549e093f319be11842ba864123de15e48c7804b033206b48598045014a03c4055875b23be0a3c10582671e0a475a025c00b235e0764218889b0321011e8f391450012440c087815080630024881810f02a62082008d14523ce000c8f480092206406c0208031047200449b540318702451200cc52723dd003e8a2800f23d50046410949f25da1dc405f8f7e801f11dc00191e9001646bc23d84792166479402b8a3d097606648c781cd0012440c087800323d2011c3ca937302f615e48f7400b800247bc0e591eb01aa03f42e390b30062479400584771d4a06640f480190f6d002e06a90b3001e0044030800a802347bc8f585c701fa000c8f484ad039602440258011099a1ecc3af404b8096006600780d52166479c00c8a230471006600191e907ba500c9e991eb01fa002488186bb003233c480d404b81aa42cc01891e500ae47bc8f585c701fa072c00191e900021edc41f81e903da4b740cc82db016a0a948ef40478012440c08791ef03c6479a018c00f01aa42cc8f791eb0b8e000c8f4803f0015003e8f3843101aa42cc8f791eb0b8e03f40e5800323d200041ee803123ca11248f685210d7620849e987b9107e003c6454031800647a41ee91ef23d6171c07e84ad08f200fc264901b107e00649e986ba803347bc29080a6801f066403d8ea48017288c80d4003806246bc00180d52165000e001848f091a3ce479d872e800700c48d791eb01fa003c8f291ef0396171c00581e903da0664463901b0882000c1ba400b801e47943db9403287a406c00c800a806347ac8f3800f23ca011c80d943d0ee221143b3936d280603e4030804b006242cc0c98073228a25b401481db0042463c0468113094a003c8f2809900024f6415780e9096e47c4141867d056e475c0ef91df08ee3ee2039c04b00c6003c8f28047203650f43b3938902a1018e0049103021a043c066404b801e47940258767287a011c80d404b8a3e003c09391e4808f00c408190b28063003c8f280092206011c28f803123ce47ac00b80f308fe270c25284330332067c9e9918f107e03141774031808e026c80d80ed2036147c00791e50012479c4aa80310581011e0049103008e463c0cf8016808f00a48a291ef0012440c087800f23ca47ac8f38433094a078c293879d293e338a007c00b0012440c00790b3010e479c8f5801701e606840cf91af231e) (q (ReplayFast.packedGroup 6 0x4cc004837f264205c401883d1270a04ec0b280d30046017c140814d0aee02b457680030901017e37f8fcf0c6218b402f80b081a74e1436f85a1027618b40698f050366050c698813e82873fa4272868c827f0c6c67c830c827713a47f44127882a045208cc62d0c6228e420a83e1022b09d407e403195da18b4318800906ba1b7c018899902320a041f7811516c104664cc8b0d16c2100408ac629021900c63188b0d0c5a28e420a8b57163e330c5984025804a020c5b48d31006103a6a118b548107020c01286311679020e004837f06ba4c8404188ab022a03a436f85a120da184c613871d0721045604185a1261d03a63348099157a2cec4528b3e81070c84012800906fe4c8459e862d01322af458a80b51675009699086df0c1e03a404181150c72266c335802507c23264111813e822b020c00c93210275020e074808315da1b7c990860f0dfe045410d85070231020e07481272642183c04181fb0a0e30ac08c413f84a20462041c60f00121bfc31c86d30dae28e41bf86df141207ac990860f05fa04fc04184e509d22bb40dc86a7023104fe9c28fc28107183c31c932104de0b7c09f8083023104fe0278118824f183c31c9321044609441f08aed02310456369811482330464120846a8233050407e40e98032046431980e9024e2a4a074c00906ba4c8409f80e902860c7ca1a82ff1586043418482650735050e07487ef10fa3d04561413f959244d43f7887d1e822d8209dcb41157a03a45464137a212001488383c32209046600c800906ba4c8438b8633023203740938b6102662b2430789eb0c52025456f86711dae1cf49de4127801218cc218801906ba049c009874512d62d92099d2b70a5d049e5769321024d0466319843102722d0400c800906ba4c8436f81190266004c6ef94910629004e12083010dee176c2fd887711021fd444187cb06820d0c30c861b04be074c161867b05ce004a099c6df197a52440934119a642046457681278ea22b0208cc66702322bb418a41198bb617ec43b8883267a2cfa012d3210e3e1c84393802508e641b40ce87a8822b1b24297411382324b846a040e78e4e41b43df40dd8dfe203a061cd87095d01b60278b9680bf1374299401980120dfc04c4009824e1c6c37386cb19364b348e69321001204ec00a86330032017c06e904d1942030c5668b651e8221dc441806d267a23140898b730ce20dea06ec019259a2d6c3a8800880bf006400492cd2642037433a813b0e361b3c19880150c66006464d9321024e1b9c96691cd01ce401c5a4935d16ca3d0443b888300da017a073c13b0e361b3c1988059002a18cc3e88eb10032326c00481270d964b3436f8fab0a6e039c3448cb516ca3d0443b8883111a0454091d4b708a104567b28cf904c24cf45b940e782760054319871b01ba006409386cd259a1fdc61a8ca116ca3d04228887f07de2a5c5338b23067220dc24340dd82760054319871b0d9a2bb43678cb50b2e0b8c797406d9856090472580e70c362d14292811480331d14004c1230012026400a863316c1002609d932119360dcc00a8137024e176c004871b0d9a2d5c5768a6301ba2cc42cb80190fee17445498b1f03c201b206ec13716ae04ec09385db0266002427884d30bf2037458f413b8246026209bd2cd26ed04ce8e68b408247048c0999321159104ce09192cd26421bca091d3211936048c093413186c24c22093cc9b259a2db464d874516d1037600a86330e361b3c3648aed026d002609380090e361b3c096833119364b340648aed01b9049e096871b0d9a002464d92cd130e049c70c87511c65049e096871b0d9a002464d89870e8a1d1c70a412591aa36ba004c71b0d9e04b419880990012326c990812381d609041b0800101ef362c1e64045825e295a004c1232642049c0048045025e03da022c12502464c84022412795da048c99082b8824b1c6c366812d2642261c15c812280134c8438d86cf025a0cc40048123a59a4c845664121829627d48974055a25e4a0c09783f707e629743ea8b1880771efc14786df08ee0f1c5a7813d20ca00ec918805521bd021e4b7854504ee021c0908394810f4054232853b05e2021a090c74b0e862ddc4a182dc823f173414e411d95920d9457b4115822a095c12d8ffa822b3fe412e914282273ebca158bb082232d7452e8f45158503c674a80ff01e23f82087c30115ad043656f810d15c21d144b58ae2821b1d2c56f40e79856000204bc11d0a3901f604b86df0b3226ec2cc866d017e17dc18e8c570cda309c36886390142043403e8f0701ce12dc4a79026821b007c1be8798820b1bfc2af92ab0a5d025e04b8a91152619242e940978bee025a081c327068e0d5c3f840fd95ea01ee9ee8b0f161a1d143a98b1115ca18b400a8b09013203ac03d8a8b01d2250c55b407b961a1d4c572807b16161d4458282df14a6005404c874516220084581832f07d60ed4567806315fd01ee07e8ab701d62c3403d8a8b27be1d143a98b1115ca22a400a809901d218b458440fd81fa2c3203dcb0d00f603f64a18c4e80f72adc57a866b27be2c3407586df0c821d143a88b11160a008446f807b0c5a1ad458440fb8ea22ca2077c9f50862119a076c05b234a051c0b6918a81d73b9c5428f2912d62a1a02fca830a062a0c075805f14e2030e00a837f0186) (ReplayFast.packedGroup 6 0x84c10a8631005e1b742848d3b006a0064004837f06ba026439f810d015650d201ac21326fd00c622881148033308400c4027882a052c04c80fd004e00d40188aba806b14fc8908e870ea900c658980b51655009e04c89f528da352c05a8b1280330064009834d003203f406f82748033006401a85ce803300241bf85cf0b2e004c31980a10245004e004837f013201d4004837f0062004c3198230802700c400c8027002600241bf823100da000c28f800906fe08c4316932118560f8407580c500a900c60268027006200d400c8013264200ec316860b1856017c036c07301f9017e001851f001203ac1bf8055916603f47388ff500fe415a01dc96b0026009c00c8031006a0134001851f00120dfc05091230e4e0f1c36f87171b0e5234459828f00762d3c02a812100be2cc2026c031006a1c9c1e380130006147c004837f0dbe1c5c319813d291a361c19d8450806b00241bf86a707c21a24319806c806319b4001800906fe4c844a880690a3e361c0b4802f0d4e533424f402f8f9e1efc29187808033009c009800906fe1b7c2d08999003200bc1e380b31b0e06fa017c013003200241bf8230804f004c004837f004d0066001851f003218cc459402782963ddc754899b1b0d004e004837f0026009c188802f00b2125a017c009002622b4013c0090b3a0dfc28b851d0da6104400bc9510461004e36f899900261a7c5578e1309264ad2009c003002622ac00b80eb005e009c07e854301d22d42013c00900260dfc0138230805f04b400988ab00120d7499083270fde21f456191cb158d005e075800300120d7499086330c62090c3fb812d09a2005c455802f0df20c0409887ef0fd221f43ae803116ba472c5b340318602191c2ef8b5e802f00241bf8243080e005c228402f9586227c56240279f3e1b4c3df897312ed00669b8863301cd004e9b886d31c05000e0758019005e004c001862d16c21d146988b6480074c8400480130dfa00bc316863100060dfc1ae80270062203c01a834f28da0c0405d804d01de0fdc02fc07d01f501360018013005e00d437e932100120dfc407835d28da0c046034035802618c41f08003002600bc018800906ba1bf401393410f8e098c16c82e706fe4c84318862d101e052c7e78ff522463fbc2d38ff11fce065c7fb40318dfa18b4318880f00120d74586837f0099009e37e862d0c6200241bf835d26421b7c0138031161a2b24492830111f202d45b78b1f006a01360388b310802040a01ac5ed1f9e137499f865b0b3a35fc1888d411b5a0c6a018c63101fa1bf4407800906fe0d7499080310c0222043f98327216e519a018c62d07ee3a1c118810501f500be009863100120d749908321003200bc0188abd06020c7c05a87ef162a21f430083ef07ee42a45924031802618b459d402f8012000c009862d1159005e0a5804d0615004e01886330012005c018837f06ba4c842188099157a2cf459d80131681005e06e8016804b01949f54017806218cc004837f046200c400b8009299a1a9c990853112c2017c1bf8003029600bc319835d004a1b4c784401780120dfc0188633046214c4017800300be00d401883d128ea0434004837f013200241bf814b264218cc1e886df0dfe1dfc9e3896106ba01bc6c3873f02ca039429b94410fde0c0c47c887d05e60b147a08017010238cc8538bb28103458c3a285d906f638ba037c9610296044202dc2d107a10096002828f185604dc02d802504822df444f8b8c80bf1bfc990824c806b000c01a402580de2e8c5d68b8f16fe4d0418087c7004a098c5cf82d100da254202dd09d104e0f0c25f40358dfe14bc36d84e501620e72017c0310c6610c4001800906fe0d74990812d005e3c4c064946d00e227d40098018805f00c4319800300120dfc99083ef14720324a3689f5012a19c456e802e8063000c004837f2642016c018812d006a0f8402f860b0c71017e78980c9069e51b41208692806b4c84615403180b64c8402f825104a600d4071803080bf016c37f80030102017c297947509d24c84194405fa642002437f837f00be02243bf8083015902c678e853081074c84004817107960dfc37f805f1f9e1b7c31c860b0c0a02c429782f709ca4e144068082816313a465c40ad815a14c2041c0fd0106032a056c6ff264214bc274845b07a102268b28a23010a0344083852f09ca203407e83130195020e41384430655020602d86ff000600241bf86df010245943c2808302264402041d1651fd6442c884844501f902061f0869301f9017e407814a80b74c84004835d157a2cf437b837f01320904041810f01020c8402d869312ee017a040cabd01121f644ce8b45073602b202dc00906ba0dfc04c800326422af404193090fde222443e8b3d0dee090408783ef255e2cec02d808904de2d147e98b3e80b700248b29321157a0c841bf87850162016c7f5843d220d016e8d2814b0a26016c0408147168a046c1d5839f021902c636f910b02961c5c20880ec81072cf49908009157a09040018a5706fe0264190812d025e2c94041932100122af4190814101121f644ce8b45073604a4056c3ab0219020e8b28a23010a14640688107176e13e202fd109221610fc882402587f20c8c3f787f110fa0d62001c08300320094990800303e204ec018c1650a61000e37f81191156)))) (q (q (ReplayFast.packedGroup 6 0x9c0178093152a183401683b7005100b65908a95025a00740c38a6500ce34bc49788cf0d5e00b4241403b96ea1b840c3803b0cd61d145bc80e1292234ba01dc18701320e2c00e8b711aae2be454a8225052650bc14b82d1033e50ec5324035830e026401a8039821a0044a1a403580421b84304802f8e46061c4ec8c990b2e34ba010c187013200843f680a68043061c010866b0022009c086802f00d2024a017c00f030e0264370852b169a00745b88b75124e2c8404e874514ca52445bc40278dc219ac2958b4d10c200745ba8723012603340168b3309aa1d1490f8b7880432184370801d16e2355c57c8187152a0084086872301262c840138c990b3607ec3068029013650548e1816f0316329c5a68dcf168500a66ab8af903f61f5c02d8298804f2c8454a87d70f5a355c57c8a6500ce24bc0d482d103c20f42010ca950fae00745b88b7505260b84542401da38a2d640108027003a2d8c33186e10e3e061c049872f00ce02f42cb80288043009c5328021021a00745b186630dc2061c04c8011076a14ac59980631699009e00e8b63004e2dd2010c01d16c62dd4010802785be51ba010cc77003a2d8c5ba818707d61b8433189d90042019c05e80290b2e51ba010cb750e3e00745b1809328dd00764d18b79270e061c04c801d15960c045b58011232900764d18b791aae2be40c38099003e507401c8b6b021a0c0c8ca400f801e1d3c01a800f005e007451281550e86291c2328971003e023404789c71ada28dc01c8992803b1b8401a802113fe00742328971001e1d340d28a1701c252444f2802712790086007801d004200d43a68a16806b1d2c007402f801e1d2c4d0400f801e00bc477403188ca315a017c7531245009e046809101161eaa00ec9310e8a248a007c01d004e000c2b48565002a00d40fd859b001e00bc048808f190a00c43918721052a1e1c3d4900d01a900d600e8027000615a400a80350132000c2b480150a761b7c0d2852b11a23cf44834035803a009c001856511f900be0178031834a350a017c08f052a50c43c34027806228a4370802f003a0234048852b1406009c43280350b0227a426b8597009627dc0d7809e804f29040138a3b0122023c44a8eff03f231bc525867112c500c60178027147600747638897112a20140188969007600d44ca89e90e460332018cec7112e1f74018402f805e0692018c08b011e0a5a013c031063a06940238969009a1c7c0138941003a0234048808b0e5e14ac2cb8a030f5627a2026c08b011e1ca437189e9006a1f6c14b4047804e250400e808b011e0ed433389e9006a200c01d899504fe011c29586e500a63a244ba818d296a04bc759404792820234048808b14063ad443387b11dc20b2c4ba403b804e0074046808b011e0e2c242839712ea0c1c37289830a560de49d08d7d079a51d414d9094806b009c4a0801d011a024404587af10ca3b8475a897514061b94295403192ea00be2328a4b0e8a2902013c947003b0074486892b004e11940174027800614ec0468907034a009c73788fd0ab6159c48180fd09ae1694a3c886110ce214c4028529090a28b447487230492235c6fe88e511ee18b405a8912804f0264048808d1d6a219c4028863106a000c29d8eef0dbe022c097848511d223444cc88f71d82248a00ec01d004d00be3a38930804f24343a88a470e8e285a00ec08d01161194486896b12ea00744ca848510061ebc01389411dc206944f486e30b224bd2013c46512ea00744ca8485100220d433b808b011e0a5c4b4823713ae3b24520401d88ca3b6c69889f7003a3bcc4a0401d92ea023404581a5281a27a4097885d1dc1006604c94410219004e75d8ebd0e5d00361148e4280074c8400e86310006036c00e80130c6218b400681268013083c73d4003803a004c00c86310006147c00688b301d60f840048177019e0d42004c009003a18c41f080130032000c28f800d116618b4075837f2642033c01383510796000c28f801d0c5a18c4009800d003222a401788b319da0a2c07e402f8012003400e862d06fe030a00ec00d0032004c001851f003a18cc459803100f6033c0178b528063000c0098019001a0074319851f11661d4458680cf16d200be211928a803b00241bf80992642000c075801300320034018801d264200241bf800301d6004c00c800d1d1600ba018d32100120dfc00180eb002600640068345005f02645a98b51003b147c7a088810fe644d432e400d8062167c006801d0c16145200ec00d00621b4c3048df8801b00c4004859f06fe1b7c11880a1291a00745e68aaf0da604d4a088df9156a0844153800d08ea0f42006c0130062167c36f8d3b1e5a11cc3da8bcd0d9a0a3c0178275001a380425184ab251900be39f80190006147c5a7400d80622abc99080030a3e167c02384f101d600d401d800d20c2483c12c923c801b066401780f31c8606ac05487731d3600341ed887524720acc905403ba1723f9412c90c8806b41449018259246500be079837701520f6c7dd401d80120dfca4680a10462361c01893210006147c2cf80470dbe017411a82110426085438b94cd09be00bc00e8ab5073606fa018c00906fe00c435383e1009e1a243198b97299a025a018c00906fe004c001851f26421b7c01883ef00ba1c5c3058d870462028411a841902d2) (q (ReplayFast.packedGroup 6 0x3d4c79a8f6728ae18fc21880131ed63db4a2194b71ee202cca2a814f293e3adc00dc77119e1004e307800b0dbe1b947b6819310464d2c1c28333144d001e00586e10dca08c41089497051e3a0c02e80071eea3954746801b1ed5001e00382111d06017437086e504620a3ca4b8009002609647a58e851e7e006e23f84412461004e372949704223a0c02e803d0dc208c414786df0025001e372949704223a0c02e8059007a1b84118828f008e002400586df003603c400380139cda38f47308e4308fe051473240078e521cac24f860f0dc21b7c37186e5004a3d2c74e8fa91d960acc24c843100f2004c01b876f0666066400e87e50022001c174874909c5009630780251e7e0b347d240258c1e057c3b3876926da4fcc0c98e431d2d006e0058f751caa3a347b580a302bd003e73293e3032639a2004c6e10dbe18dc37086e5001208c2006c6e10dbe493a004c28f001a183c00486231cee009c73686ad056e399407f8e610326208c3f2887105da1d241274009801a1b8436f86e500c2003c7db86230c7e3ef421886ad150600ac7c18027001200947d28e971f2e3ba423f81d30035003e311828f0c1e1b8436f86e50c7e10c4013802d001e3ec40c9881d27e6390c0048ea2801f12940059457001a183c3568a830056003c73c8f80801f1b7c3728385094a0d240078e791dc9003e252800f0d5a0adc03081d3006a00e47d6402d8016515c7e483f11f5100360058f751eda002c37086df0dca009ca5e800904623dac01e8e8d051e0032013c05d2979009600586e10e521b941078349279a39f4118401384b20acc1238a6e8017002ca2f400f9cba39e47c9400b8e561b7c37187290dca0094016800f0296002c1e580310025003e016800f0dbe23aa007c025001e1b7c37183cb004d00b6016872b0dc61b9444591c2805b00b437186e502961b7c017803186be34ba017c00f0e561b7c3718e410212381c69b8ece805b1b8c372814b004a10c439586df0e52008401685bf062e00bc75580131d8603d4021807707121db41dd87b903da072475f402f8dc60044372840e805b1b8c36f802100221b940a5800f0ada0bac20f402783f60954206400f801e009637286e10dbe031c010400f8096011c307851f0dc21afc36386df005e01341a983cb0062014c31f84310892003c0308f111e423c6c7958f271e3e0afc0eb84b101f22ed4a4f802c801f014c370804b005e1b1c02686bf06a61b7c028863f089210c401883cb02c2058c28f82d10e561b0437187290dca1b14a4680b9014208c498b802700aa470c14784a11cce461402b800f0049015e7ce8f931f2e0f0c749400f81ea003c3b382c080ab1b84372948d1b9a08c2018c03100a7011c3628fe88063012c01786c7009a1afc1a983cb008e183c28f86e10dbe045c7398e4d1c92399472e84b100ca0afc31f8431085a39b4a4f803080a3013401780470d8e50ca026c02f04760b4436f8025804203aca298024805f012c370833d005e1b7c010404b808e192437286df1b1a012c1c18f7d009a035c39480470e561b8436186c700a2466476a947f19220e9414386ab28bd014637286df1b1a0e0c7be872b0d861b04394857d1922015c9e6940f20310136372824a80971afc36386df0dca012c1638050809751fc02386e10dbe1b941188d4f119a0a3c31f801f0c1e147c36f86e30dca10c41c494ab1d223c647c38f83094a0f0c330842d1f023b7c40e816127e635bc4d594ae808f1b7c0f9403f802225ac01040118afa1cfc38387050e1e004201dc02b01d500963a5801f0e86009437480870e2500963a58d3116ed003e00780248073003c0e34035801e115200dc00f003500c600790f4805b003c3c4402b805602640168369004200c4019c015000615a423284a8806300c401a402f82aa4fd2016c02d06aa1d2c052402d806a119400f802d005e337408e80030ad20302017c039006900b600f803508ca00cc00f802b005a0cbc00185690e8a1d4401740338ea61d14652402b86de00aa016c03b00661cc4016944c807710c401cc0150066007c3a2811c8067007c0198035897a00ac04c403388ca2b32017c09908ca332a015c02b12d600b61b0801f159a0d8400f803280570d841aa40298aca000a013c4af0dc62872008c465070a004200ec33f178d004638186fb0c6e009c37d801d004e1c741e687030e0e0f3c71380f70df60044232802b023e00a404383348057042c17c82c90e8100a60fd811f053a165c015814b28da445a013c6fb00421d3400887030e0e03dc013945b00020904a3d40278e061bec5b5874d0af50046232896b00210086961801d9aae2be40c38027005204b4016866d004234bc00e86e3005e0432010c0b3244100760c380990606009c01692ab0cda1664014812d003a2dc40108b630bba299469784c701c250348b683ef16f22d343ff8df102e6509c01f402d830e026401688810fe600e401688810fe600a46ab8af9004e061c04c8723006a34bc06682a1054e3d245658c61216d00d6391802d10ee4c445908029025a009c6ab8af9003a2dc42cd81fb244206ec8a382ab02de2d346fc9293166500b60108b63003a472c5b84029803a2dc40108b63030e026451780a6804f00840c382308043355c57c86e116ea008409680350fde1fa43f68677106a1fec01d810d0e46) (ReplayFast.packedGroup 5 0x345fa802f00222ca2017c00f003a18b4118402d801e00a4316803f09f900a60078009005618b43188021003a001c0a58c8d004f0f8401440098042007400380150011008e00a8021002e001ca1b8b288043003c4b583cf03f63bb41e781fb0b7500462cc8010802f007404c4011801e0074003814b12a2004400b401f9fda00b4889401d8066003a004c7510011005e00380390efd001e00780030e32003c0018567007600748b28799002e14343038006803b003c001801d022e1c641e6401d801e000c2b387190076008a00bc6310042000c38c803b0046000c286862d015e007c00b80030a1a18c431680af0a0a30bc00e4023804e00ba010c0030e32274408b83d4803f18c400f800300761c640108798803f18c4018801f0043008c042401f8e3a1c8c3cc8021003e036439a40318e4e1b4c31887190a2e25dc38c87bf0c621e8401a87bc804f009c81a802d2495009e01b8027206d00a60149110805f493481c802f24a500a67f6802f2225005600a801b001d00560148015128e00c44b58216807300540188a4f00061c6401040298052003a01bc43301f900d621c80fc805f10dc07e402d887603f2013c44101f9009621180fc80470404035402180561e62007c00f004100768aa8234803715a400140138ac2000a008c66d017d001e003872e801f00444b7400d898203f2005c3f701f9001e00386e10e521b9402782311d06084402440099652327404c40078012002c37086df008e183c0038013001a39547a98f3528ae4e449ba8767249e002c37086e30dca01e401e80411b0e053475b400d8dbe004c00380470c1e002400586e10e521b941188d87051e39f4011820b001e515c0068f4b05660914a0593750fc61d9c17483bb249e006a006c00b28ae1b9439486e1046239f41058023051e361c30786e3001a00741dd802500f201040a68eaf059a3b12012c7670ede4dd43f2824505d20ac4798401d801a1b7c372872900161b841188e7d0416008c6c3860f1b1a006c3b39375048a0e24000401b8dc61b9403c8041029a52ba007c6e5000e1ca400586e1046239f410582ad0dbe004c023860f001239b472682450f8a18fca4f8431001d004e00380470012002c37086df0e521b940158231055a004c00d8e6d1c9a3964728863f08621b9430786df070a0ccc51387c5293e003a00dc6e50e52002c37082311cfa008c15680a11b0e1b7ca2b82591e9618fc218860f00363cfca1e876726da064c7a1401b8dc21b8c3729443296e3d0c7a380b328aa053ca4f801b1d5d004e37280070e52002c3708009046239f401182ad0142361c01580470c1e1b7c3718f751caa))) (q (ReplayFast.packedGroup 3 0x4c022800f004e18cc0078027001a007401d80070042052c0018029051e113c22491151fda444c88883c3000a007401d8021000e052c00583b928ea000412c910c805300741184027807e009c09c8b44804f003c00e8007007e0084001855f0a8e003c011c003003a00ec0108007029614ec05b8021003a001c0a5803b003e00468b28026801b2a0c007803f000600342af91b2801b00fc095400b801e00343168b61001e004400e800700420034038814b150600ac3168631001632348884011800e2cc4006c751001e005c0148631004600b401d800d00164e6a006c00f0c6200a40118021003a001c0a5803b222a) (q (ReplayFast.packedGroup 2 0x5c001853b002213ec42887f30032092407b800101961ac415e4011801e007401d8021000e052c001853b0036004400f80b6801b003c002801d00760084003814b00162cb4006801b004a444a006c007007e36e2002c007007e0014092800f0026008c00e8007007e008400a8546800b003c0108017004e) (ReplayFast.packedGroup 1 0x3f18ae003c0018719004200740038001001201c2000c0eb001e001400684d3003a00ec005803f0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39717 : (runProg 6 (evenMask 217) (s39717,get4 s39717 0) p39717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h82 h84 h94 h95 h99 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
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
  have good : Claims4 f s39717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z6756,(R u1 Z3 1)⟩,⟨(R Z806 u76 76),(R Z4640 u120 120),Z7608,(R Z806 u76 76)⟩,⟨Z1741,(R Z5153 u84 84),Z1741,Z1741⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),Z5831,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z190 u84 84),Z3783,(R Z6898 u111 111),(R Z190 u84 84)⟩,⟨Z1060,(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R Z7809 u104 104) u111 111),Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),Z5420,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2834,Z6040,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4014 u12 12) u76 76),Z7078,(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z4840 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5556 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z6264,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z626,(R Z4360 u120 120),Z7297,Z626⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4949 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5690 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z6538,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3647,(R Z6813 u104 104),(R u65 Z21 65)⟩,⟨(R u82 Z895 82),Z4679,(R Z7662 u104 104),(R u82 Z895 82)⟩,⟨Z1771,Z5208,Z1771,Z1771⟩,⟨(R u116 Z2644 116),(R Z5850 u120 120),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z267,Z3825,Z6928,Z267⟩,⟨(R u82 Z1109 82),(R (R Z4789 u12 12) u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1977,(R Z5440 u120 120),Z1977,Z1977⟩,⟨(R Z2874 u120 120),(R Z6092 u111 111),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4038 u12 12) u76 76) u120 120),Z7148,(R u65 Z424 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4857 u12 12) u76 76),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2194,(R Z5584 u120 120),Z2194,Z2194⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6322 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z663,(R Z4459 u120 120),(R Z7359 u111 111),Z663⟩,⟨(R Z1498 u94 94),Z5014,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),(R Z5744 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,(R (R Z6592 u95 95) u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R Z6848 u95 95),(R u1 Z37 1)⟩,⟨Z926,(R Z4723 u120 120),(R Z7727 u111 111),Z926⟩,⟨Z1831,(R Z5310 u120 120),Z1831,Z1831⟩,⟨Z2719,Z5958,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),Z3868,(R Z6977 u104 104),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z4806 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R Z5485 u120 120),Z2042,Z2042⟩,⟨(R u121 Z2950 121),(R Z6136 u95 95),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z484,Z4115,Z7198,Z484⟩,⟨Z1363,(R (R (R Z4873 u12 12) u76 76) u120 120),Z1363,Z1363⟩,⟨Z2245,Z5616,Z2245,Z2245⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),Z6420,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),Z4500,(R Z7457 u95 95),(R Z704 u94 94)⟩,⟨Z1614,(R (R Z5070 u84 84) u120 120),Z1614,Z1614⟩,⟨Z2459,(R Z5783 u120 120),Z2459,Z2459⟩,⟨Z3503,(R Z6656 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R (R Z6875 u104 104) u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u18 18) u52 52),(R (R Z4747 u12 12) u76 76),(R (R Z7760 u104 104) u111 111),(R (R Z994 u18 18) u52 52)⟩,⟨Z1894,Z5382,Z1894,Z1894⟩,⟨Z2771,Z5998,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3988 u12 12) u76 76),Z7033,(R u71 Z329 71)⟩,⟨Z1195,(R (R Z4824 u12 12) u76 76),Z1195,Z1195⟩,⟨(R u121 Z2117 121),Z5509,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6196,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z535,Z4231,(R Z7261 u95 95),Z535⟩,⟨Z1396,(R (R (R Z4891 u12 12) u76 76) u120 120),Z1396,Z1396⟩,⟨Z2276,(R Z5644 u120 120),Z2276,Z2276⟩,⟨Z3326,(R Z6476 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z758,Z4563,Z7584,Z758⟩,⟨(R u1 Z1675 1),(R Z5114 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2521 57),(R Z5808 u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,(R Z6726 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R Z6761 u111 111),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z4646,(R Z7617 u99 99),(R Z810 u76 76)⟩,⟨Z1750,(R Z5164 u84 84),Z1750,Z1750⟩,⟨(R u116 (R u82 Z2599 82) 116),(R Z5835 u120 120),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩⟩,⟨⟨Z194,Z3789,(R Z6910 u99 99),Z194⟩,⟨Z1073,(R (R Z4769 u12 12) u76 76),(R Z7822 u99 99),Z1073⟩,⟨Z1956,Z5425,Z1956,Z1956⟩,⟨Z2842,Z6054,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4020 u12 12) u76 76),(R Z7102 u104 104),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R (R Z4844 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2167,Z5562,Z2167,Z2167⟩,⟨(R u121 Z3058 121),(R Z6276 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z632,Z4376,(R Z7302 u104 104),Z632⟩,⟨(R (R Z1446 u76 76) u84 84),Z4957,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2345 u111 111),(R Z5699 u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3390,(R Z6552 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R Z6824 u104 104),(R u65 Z25 65)⟩,⟨(R u82 Z908 82),Z4687,(R Z7692 u104 104),(R u82 Z908 82)⟩,⟨Z1788,Z5222,Z1788,Z1788⟩,⟨Z2657,(R Z5861 u120 120),Z2657,Z2657⟩⟩,⟨⟨Z271,Z3837,Z6938,Z271⟩,⟨Z1118,(R (R Z4793 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5461 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z2886 64),Z6108,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4042 u12 12) u76 76),(R Z7158 u104 104),(R u65 Z431 65)⟩,⟨(R u82 Z1316 82),(R (R Z4861 u12 12) u76 76),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2210,Z5590,Z2210,Z2210⟩,⟨(R u126 Z3204 126),(R Z6332 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4467,(R (R Z7378 u99 99) u104 104),(R (R Z678 u30 30) u46 46)⟩,⟨Z1564,(R Z5039 u120 120),Z1564,Z1564⟩,⟨Z2407,(R Z5751 u120 120),Z2407,Z2407⟩,⟨Z3449,(R Z6610 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z6856 u99 99),(R u1 Z44 1)⟩,⟨Z943,(R Z4728 u120 120),(R (R Z7738 u95 95) u111 111),Z943⟩,⟨(R u116 Z1858 116),Z5340,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5970,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),(R Z6989 u111 111),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z5492,Z2052,Z2052⟩,⟨(R u121 Z2954 121),Z6148,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4148 u84 84),(R Z7220 u99 99),(R Z488 u76 76)⟩,⟨Z1375,(R (R Z4879 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2253,Z5628,Z2253,Z2253⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6428,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4523,(R (R Z7469 u99 99) u104 104),(R u7 Z713 7)⟩,⟨(R u64 Z1626 64),(R Z5088 u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2472,(R Z5787 u120 120),Z2472,Z2472⟩,⟨Z3512,(R Z6686 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,Z6885,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7767 u111 111),Z1032⟩,⟨Z1905,Z5396,Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z6006,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3995 u12 12) u76 76),Z7058,(R u71 Z333 71)⟩,⟨Z1203,(R (R Z4828 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u121 Z2125 121),Z5515,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3019 57),(R Z6206 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4247,(R Z7267 u104 104),(R Z543 u76 76)⟩,⟨Z1403,(R (R (R Z4895 u12 12) u76 76) u120 120),Z1403,Z1403⟩,⟨Z2285,Z5649,Z2285,Z2285⟩,⟨Z3352,(R Z6500 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R Z780 u12 12),Z4583,Z7591,(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5124 u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z5812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z6733,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z6783,(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4659,(R Z7626 u104 104),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1755,(R (R Z5180 u84 84) u120 120),Z1755,Z1755⟩,⟨Z2625,Z5841,Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R Z6914 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z4779 u12 12) u76 76),(R (R Z7827 u99 99) u111 111),Z1079⟩,⟨Z1968,Z5429,Z1968,Z1968⟩,⟨Z2862,Z6062,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4026 u12 12) u76 76),Z7129,(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R Z4848 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2177,Z5570,Z2177,Z2177⟩,⟨(R u64 Z3090 64),Z6298,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z647,Z4408,(R Z7327 u104 104),Z647⟩,⟨Z1464,(R Z4963 u120 120),Z1464,Z1464⟩,⟨(R u126 Z2380 126),(R Z5705 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3417,Z6568,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,Z6835,(R u65 Z29 65)⟩,⟨(R (R u82 Z912 82) u84 84),Z4703,Z7708,(R (R u82 Z912 82) u84 84)⟩,⟨Z1818,Z5242,Z1818,Z1818⟩,⟨(R u116 Z2700 116),(R Z5866 u120 120),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z291,Z3854,Z6959,Z291⟩,⟨(R u7 Z1132 7),(R (R Z4797 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5471,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6120,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4047 u12 12) u76 76),Z7169,(R Z461 u12 12)⟩,⟨(R Z1337 u94 94),(R (R (R Z4865 u12 12) u76 76) u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2237 u99 99) u111 111),Z5601,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3211,Z6402,Z3211,Z3211⟩⟩,⟨⟨Z683,Z4476,(R Z7416 u99 99),Z683⟩,⟨Z1571,Z5047,Z1571,Z1571⟩,⟨Z2413,(R Z5765 u120 120),Z2413,Z2413⟩,⟨Z3458,Z6626,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R Z6860 u111 111),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z4736 u12 12) u76 76),(R Z7745 u111 111),(R Z967 u84 84)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5349 u120 120),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2755,Z5982,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3975 u12 12) u76 76),(R (R Z7002 u95 95) u99 99),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z4815 u12 12) u76 76),Z1182,Z1182⟩,⟨Z2083,(R Z5500 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R Z6160 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4178 u84 84) u120 120),Z7232,(R Z492 u76 76)⟩,⟨(R Z1388 u95 95),(R (R Z4883 u12 12) u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2264 u12 12),Z5632,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6448,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4539,(R Z7482 u104 104),(R u7 Z720 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5094 u84 84),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5793 u120 120),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3521,(R Z6708 u111 111),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z157,Z3756,Z6890,Z157⟩,⟨Z1046,(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z7778 u95 95) u99 99),Z1046⟩,⟨Z1921,Z5407,Z1921,Z1921⟩,⟨Z2825,Z6016,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4000 u12 12) u76 76),(R Z7063 u104 104),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z4832 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2136,Z5520,Z2136,Z2136⟩,⟨(R u57 Z3029 57),(R Z6224 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z606,(R Z4303 u120 120),(R Z7274 u99 99),Z606⟩,⟨Z1412,(R (R Z4899 u12 12) u76 76),Z1412,Z1412⟩,⟨(R Z2293 u76 76),Z5661,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3359,Z6510,Z3359,Z3359⟩⟩,⟨⟨Z787,Z4603,Z7596,Z787⟩,⟨Z1713,(R Z5128 u84 84),Z1713,Z1713⟩,⟨(R u121 Z2548 121),Z5816,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z6741 u99 99),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,Z6789,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4664 u120 120),(R Z7647 u104 104),(R u65 Z851 65)⟩,⟨Z1761,(R (R Z5187 u84 84) u120 120),Z1761,Z1761⟩,⟨(R Z2635 u52 52),Z5846,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,(R Z6923 u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z4784 u12 12) u76 76),(R (R Z7843 u104 104) u111 111),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R Z1973 u104 104),Z5433,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,(R Z6076 u99 99),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4032 u12 12) u76 76),(R Z7134 u111 111),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z4853 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R Z5578 u120 120),Z2186,Z2186⟩,⟨(R u116 Z3117 116),Z6310,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z652,Z4420,(R Z7334 u95 95),Z652⟩,⟨Z1490,Z4983,Z1490,Z1490⟩,⟨(R u126 Z2388 126),Z5723,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R (R Z6576 u95 95) u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3679,(R Z6843 u104 104),(R u65 Z33 65)⟩,⟨(R (R u82 Z916 82) u84 84),(R Z4712 u120 120),(R Z7720 u111 111),(R (R u82 Z916 82) u84 84)⟩,⟨Z1823,Z5284,Z1823,Z1823⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z5870 u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨Z296,Z3861,(R Z6968 u111 111),Z296⟩,⟨(R u7 Z1141 7),(R (R Z4802 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),(R Z5478 u120 120),(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨(R u57 Z2946 57),Z6128,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z472,Z4083,Z7177,Z472⟩,⟨Z1349,(R (R Z4869 u12 12) u76 76),Z1349,Z1349⟩,⟨(R (R Z2241 u99 99) u111 111),Z5609,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3231,Z6410,Z3231,Z3231⟩⟩,⟨⟨(R Z699 u94 94),Z4487,(R Z7446 u99 99),(R Z699 u94 94)⟩,⟨Z1579,Z5053,Z1579,Z1579⟩,⟨Z2425,Z5773,Z2425,Z2425⟩,⟨Z3472,(R (R Z6636 u99 99) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3727,(R (R Z6866 u99 99) u111 111),(R u82 (R u65 Z69 65) 82)⟩,⟨Z976,(R (R Z4743 u12 12) u76 76),(R Z7753 u99 99),Z976⟩,⟨Z1879,(R Z5360 u120 120),Z1879,Z1879⟩,⟨Z2766,Z5990,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7018 u99 99),(R u71 Z325 71)⟩,⟨Z1189,(R (R Z4819 u12 12) u76 76),Z1189,Z1189⟩,⟨(R u57 Z2100 57),Z5504,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),Z6184,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4207,(R Z7252 u104 104),(R Z515 u12 12)⟩,⟨(R Z1392 u95 95),(R (R Z4887 u12 12) u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2270,(R Z5640 u120 120),Z2270,Z2270⟩,⟨Z3318,(R Z6460 u95 95),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),Z4548,Z7572,(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5100 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z5798,Z2507,Z2507⟩,⟨Z3531,Z6721,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z164,Z3776,(R Z6894 u99 99),Z164⟩,⟨Z1053,(R (R (R Z4759 u12 12) u76 76) u84 84),(R (R Z7798 u99 99) u104 104),Z1053⟩,⟨Z1925,(R Z5416 u120 120),Z1925,Z1925⟩,⟨Z2830,Z6028,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4008 u12 12) u76 76),(R Z7073 u95 95),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4836 u12 12) u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5539 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6248,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,Z4319,(R (R Z7284 u104 104) u111 111),Z620⟩,⟨Z1421,(R (R Z4903 u12 12) u76 76),Z1421,Z1421⟩,⟨Z2310,Z5678,Z2310,Z2310⟩,⟨Z3376,(R Z6524 u111 111),Z3376,Z3376⟩⟩,⟨⟨Z799,Z4620,(R (R Z7602 u95 95) u111 111),Z799⟩,⟨Z1729,(R (R Z5145 u84 84) u120 120),Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5822,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3585,Z6751,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R Z6757 u99 99),(R u1 Z4 1)⟩,⟨(R Z807 u76 76),Z4643,(R Z7609 u111 111),(R Z807 u76 76)⟩,⟨Z1743,(R (R Z5154 u84 84) u120 120),Z1743,Z1743⟩,⟨(R u116 Z2589 116),(R Z5832 u120 120),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3784,Z6900,(R (R Z191 u76 76) u84 84)⟩,⟨Z1067,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R Z7812 u111 111),Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),Z5422,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2836,Z6044,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4015 u12 12) u76 76),Z7097,(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R (R Z4841 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2163,Z5558,Z2163,Z2163⟩,⟨(R u121 Z3055 121),(R Z6266 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z628,Z4363,(R Z7298 u95 95),Z628⟩,⟨(R Z1442 u84 84),Z4951,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2339,Z5691,Z2339,Z2339⟩,⟨Z3385,(R Z6542 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3649,Z6814,(R u65 Z22 65)⟩,⟨(R u82 Z897 82),Z4680,(R (R Z7668 u99 99) u104 104),(R u82 Z897 82)⟩,⟨Z1773,Z5209,Z1773,Z1773⟩,⟨(R u116 Z2646 116),(R Z5851 u120 120),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z268,Z3830,Z6933,Z268⟩,⟨Z1112,(R (R Z4790 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z5441,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2875 u120 120),Z6098,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4039 u12 12) u76 76) u120 120),(R (R Z7153 u99 99) u104 104),(R u65 Z427 65)⟩,⟨(R (R Z1312 u18 18) u58 58),(R (R Z4858 u12 12) u76 76),(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨Z2196,(R Z5585 u120 120),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6324 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4462,(R (R Z7367 u95 95) u111 111),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,Z5016,Z1554,Z1554⟩,⟨Z2396,(R Z5747 u120 120),Z2396,Z2396⟩,⟨Z3445,(R Z6600 u95 95),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R (R Z6849 u95 95) u99 99),(R u1 Z39 1)⟩,⟨Z938,(R Z4724 u120 120),(R (R Z7734 u95 95) u99 99),Z938⟩,⟨Z1833,Z5319,Z1833,Z1833⟩,⟨Z2735,Z5960,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R Z6985 u99 99),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z4807 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z5486,Z2044,Z2044⟩,⟨(R u121 Z2951 121),Z6138,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z485,Z4116,Z7216,Z485⟩,⟨Z1365,(R (R Z4874 u12 12) u76 76),Z1365,Z1365⟩,⟨Z2247,Z5617,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6422 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z705,Z4507,(R (R Z7458 u95 95) u111 111),Z705⟩,⟨(R u64 Z1615 64),(R Z5071 u84 84),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2461,Z5784,Z2461,Z2461⟩,⟨Z3505,(R Z6664 u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R Z6877 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u18 18) u52 52),(R (R (R Z4748 u12 12) u76 76) u120 120),(R Z7762 u104 104),(R (R Z996 u18 18) u52 52)⟩,⟨Z1897,Z5383,Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z6000,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3990 u12 12) u76 76),Z7037,(R u71 Z330 71)⟩,⟨Z1197,(R (R Z4825 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5512,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6200 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z538,Z4239,(R (R Z7262 u95 95) u111 111),Z538⟩,⟨Z1398,(R (R Z4892 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2279,Z5645,Z2279,Z2279⟩,⟨Z3328,(R Z6484 u111 111),Z3328,Z3328⟩⟩,⟨⟨Z761,Z4575,(R Z7588 u95 95),Z761⟩,⟨(R u65 Z1692 65),(R Z5115 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z5809,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,Z6727,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3610,Z6764,(R u1 Z9 1)⟩,⟨Z811,Z4648,(R Z7620 u111 111),Z811⟩,⟨Z1752,(R (R Z5169 u84 84) u120 120),Z1752,Z1752⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z5836 u120 120),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3792,Z6911,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,(R (R Z4772 u12 12) u76 76),(R (R Z7823 u99 99) u104 104),Z1074⟩,⟨Z1957,Z5426,Z1957,Z1957⟩,⟨Z2849,Z6056,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4022 u12 12) u76 76),Z7103,(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),(R (R Z4845 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,(R Z5563 u120 120),Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z6280,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z635,Z4390,Z7303,Z635⟩,⟨Z1447,Z4959,Z1447,Z1447⟩,⟨Z2346,Z5701,Z2346,Z2346⟩,⟨Z3412,Z6554,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,Z6825,(R u65 Z26 65)⟩,⟨(R u82 Z909 82),Z4691,Z7693,(R u82 Z909 82)⟩,⟨Z1789,Z5224,Z1789,Z1789⟩,⟨(R Z2665 u99 99),Z5862,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z272,Z3839,(R Z6939 u99 99),Z272⟩,⟨(R u82 Z1121 82),(R (R Z4794 u12 12) u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1990 7),Z5462,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2887 64),Z6110,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z436,(R (R Z4043 u12 12) u76 76),(R Z7163 u104 104),Z436⟩,⟨Z1317,(R (R Z4862 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2219,Z5594,Z2219,Z2219⟩,⟨(R u126 Z3205 126),(R Z6338 u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z679,Z4471,(R Z7391 u104 104),Z679⟩,⟨Z1566,Z5040,Z1566,Z1566⟩,⟨Z2408,(R Z5758 u120 120),Z2408,Z2408⟩,⟨Z3451,(R Z6612 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z6857,(R u65 Z62 65)⟩,⟨Z958,Z4731,(R Z7741 u99 99),Z958⟩,⟨Z1859,Z5342,Z1859,Z1859⟩,⟨(R (R Z2744 u54 54) u61 61),Z5972,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z3915,(R Z6994 u99 99),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z4811 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z5493,Z2053,Z2053⟩,⟨(R u121 Z2955 121),(R Z6150 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4154 u84 84),(R Z7222 u104 104),(R Z489 u76 76)⟩,⟨Z1376,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1376,Z1376⟩,⟨Z2254,(R Z5629 u120 120),Z2254,Z2254⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6430 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4524,Z7475,(R u7 Z714 7)⟩,⟨Z1649,(R Z5089 u84 84),Z1649,Z1649⟩,⟨(R u64 Z2474 64),Z5788,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3515,(R Z6688 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,Z6886,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R (R (R Z4752 u12 12) u76 76) u84 84),(R (R Z7769 u95 95) u99 99),Z1038⟩,⟨Z1914,(R Z5400 u120 120),Z1914,Z1914⟩,⟨(R u126 Z2816 126),Z6008,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R (R Z3996 u12 12) u76 76),(R Z7059 u95 95),Z334⟩,⟨Z1205,(R (R Z4829 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u121 Z2126 121),Z5516,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),(R Z6208 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4248,Z7268,(R Z544 u76 76)⟩,⟨Z1405,(R (R Z4896 u12 12) u76 76),Z1405,Z1405⟩,⟨(R Z2290 u76 76),(R Z5650 u120 120),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3353,Z6502,Z3353,Z3353⟩⟩,⟨⟨Z782,Z4590,(R Z7592 u104 104),Z782⟩,⟨(R u65 Z1704 65),(R Z5125 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z5813,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z6735,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z6785,(R u1 Z14 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4661 u120 120),(R Z7627 u111 111),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1756,(R Z5182 u84 84),Z1756,Z1756⟩,⟨Z2630,Z5842,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,Z6919,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z4781 u12 12) u76 76) u120 120),(R (R Z7831 u99 99) u111 111),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1969,Z5430,Z1969,Z1969⟩,⟨Z2863,(R Z6066 u95 95),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4027 u12 12) u76 76),(R Z7130 u99 99),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z4849 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z5571,Z2180,Z2180⟩,⟨(R (R Z3095 u52 52) u58 58),Z6300,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z649,(R Z4411 u120 120),Z7328,Z649⟩,⟨(R (R Z1469 u30 30) u61 61),Z4965,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z5706 u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,(R Z6570 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,(R Z6839 u95 95),(R u65 Z30 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z4704,(R Z7709 u111 111),(R (R u82 Z913 82) u84 84)⟩,⟨Z1819,Z5245,Z1819,Z1819⟩,⟨(R u116 Z2706 116),(R Z5867 u120 120),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z293,Z3858,Z6961,Z293⟩,⟨(R u7 Z1135 7),(R (R Z4798 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5473,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6122,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4052 u84 84),Z7173,(R Z462 u12 12)⟩,⟨Z1341,(R (R Z4866 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2238 u111 111),(R Z5605 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u64 Z3219 64),Z6404,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z685,Z4478,(R Z7427 u99 99),Z685⟩,⟨Z1574,(R Z5048 u120 120),Z1574,Z1574⟩,⟨Z2415,Z5766,Z2415,Z2415⟩,⟨Z3469,Z6628,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z6862,(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R (R Z4739 u12 12) u76 76),(R (R Z7749 u99 99) u104 104),(R Z968 u84 84)⟩,⟨Z1871,Z5350,Z1871,Z1871⟩,⟨Z2757,Z5984,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3976 u12 12) u76 76),(R Z7009 u99 99),(R u71 Z321 71)⟩,⟨Z1183,(R (R Z4816 u12 12) u76 76),Z1183,Z1183⟩,⟨(R u57 Z2086 57),Z5501,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z6168,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,(R (R Z4180 u84 84) u120 120),(R Z7241 u99 99),Z493⟩,⟨(R Z1389 u95 95),(R (R Z4884 u12 12) u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2267 u12 12),(R Z5635 u120 120),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6450,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4543 u120 120),(R Z7483 u111 111),(R u7 Z722 7)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5095 u84 84),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z5794,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3524,Z6713,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3757,Z6891,Z160⟩,⟨Z1047,(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z7787 u95 95) u104 104),Z1047⟩,⟨Z1922,(R Z5412 u120 120),Z1922,Z1922⟩,⟨Z2826,(R Z6018 u111 111),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4002 u12 12) u76 76),Z7064,(R u7 Z338 7)⟩,⟨Z1222,(R (R Z4833 u12 12) u76 76),Z1222,Z1222⟩,⟨Z2138,Z5524,Z2138,Z2138⟩,⟨(R u57 Z3030 57),Z6232,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z609,(R Z4304 u120 120),(R Z7278 u104 104),Z609⟩,⟨(R Z1415 u12 12),(R (R Z4900 u12 12) u76 76),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2294 u76 76),Z5672,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3372,Z6512,Z3372,Z3372⟩⟩,⟨⟨Z788,Z4608,(R (R Z7598 u95 95) u99 99),Z788⟩,⟨Z1723,(R Z5132 u84 84),Z1723,Z1723⟩,⟨(R u121 Z2550 121),Z5819,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,(R Z6743 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z6808,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z4666,(R Z7649 u111 111),(R u65 Z853 65)⟩,⟨Z1762,(R Z5189 u84 84),Z1762,Z1762⟩,⟨(R Z2637 u52 52),(R Z5847 u120 120),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z247,Z3821,Z6924,Z247⟩,⟨(R u82 Z1103 82),(R (R Z4786 u12 12) u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1974 u104 104),Z5435,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2869,Z6080,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4034 u12 12) u76 76),(R Z7141 u95 95),(R u65 Z418 65)⟩,⟨Z1282,(R (R Z4854 u12 12) u76 76),Z1282,Z1282⟩,⟨Z2187,Z5580,Z2187,Z2187⟩,⟨(R Z3120 u128 128),(R Z6314 u95 95),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z653,Z4423,(R Z7346 u99 99),Z653⟩,⟨(R (R Z1495 u94 94) u95 95),Z4990,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u126 Z2390 126),Z5730,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,(R Z6580 u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z6844,(R u65 Z34 65)⟩,⟨Z917,Z4715,(R Z7723 u104 104),Z917⟩,⟨Z1825,(R Z5295 u120 120),Z1825,Z1825⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z5872 u120 120),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z297,Z3862,Z6972,Z297⟩,⟨(R u7 Z1143 7),(R (R Z4803 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,Z5479,Z2035,Z2035⟩,⟨(R u57 Z2947 57),Z6130,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,Z4092,(R Z7179 u95 95),Z473⟩,⟨Z1352,(R (R Z4870 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2242,Z5613,Z2242,Z2242⟩,⟨(R (R Z3258 u111 111) u128 128),Z6412,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),Z4491,(R Z7448 u104 104),(R Z701 u94 94)⟩,⟨Z1606,(R Z5054 u120 120),Z1606,Z1606⟩,⟨Z2426,(R Z5776 u120 120),Z2426,Z2426⟩,⟨Z3475,(R (R Z6644 u99 99) u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R Z6868 u99 99),(R u65 Z70 65)⟩,⟨Z978,(R (R Z4744 u12 12) u76 76),(R Z7754 u104 104),Z978⟩,⟨Z1885,(R Z5370 u120 120),Z1885,Z1885⟩,⟨Z2767,Z5992,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3984 u12 12) u76 76),(R Z7027 u104 104),(R u71 Z326 71)⟩,⟨Z1191,(R (R Z4821 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u57 Z2102 57),(R Z5506 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),Z6188,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4208,Z7253,(R Z518 u12 12)⟩,⟨(R Z1393 u95 95),(R (R Z4888 u12 12) u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2271,Z5641,Z2271,Z2271⟩,⟨Z3319,Z6464,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z736 71),Z4551,(R Z7573 u104 104),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5102 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z5799 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3533,Z6723,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3778,Z6895,(R Z166 u12 12)⟩,⟨Z1054,(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z7799 u99 99),Z1054⟩,⟨Z1928,Z5417,Z1928,Z1928⟩,⟨Z2831,Z6030,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4010 u12 12) u76 76),Z7074,(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4837 u12 12) u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5541,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z6252,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z621,Z4328,(R Z7287 u111 111),Z621⟩,⟨Z1424,(R Z4914 u84 84),Z1424,Z1424⟩,⟨(R (R Z2316 u46 46) u61 61),Z5679,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z6532,Z3378,Z3378⟩⟩,⟨⟨Z800,Z4631,(R Z7604 u95 95),Z800⟩,⟨Z1734,(R Z5148 u84 84),Z1734,Z1734⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R Z5825 u120 120),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3589,Z6753,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z6759 u104 104),(R u1 Z5 1)⟩,⟨Z808,Z4644,(R (R Z7613 u99 99) u104 104),Z808⟩,⟨Z1746,(R Z5155 u84 84),Z1746,Z1746⟩,⟨(R u116 (R u82 Z2590 82) 116),Z5833,(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3786,Z6901,(R (R Z192 u76 76) u84 84)⟩,⟨Z1070,(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z7818 u99 99) u104 104),Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z5423,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2837,Z6050,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4016 u12 12) u76 76),Z7099,(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R (R Z4842 u12 12) u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2164,Z5559,Z2164,Z2164⟩,⟨(R u121 Z3056 121),(R Z6268 u99 99),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z629,Z4364,Z7299,Z629⟩,⟨(R (R Z1444 u76 76) u84 84),Z4953,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2342 u111 111),Z5692,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3386,Z6548,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3651,(R Z6815 u111 111),(R u65 Z23 65)⟩,⟨(R u82 Z899 82),(R Z4683 u120 120),(R Z7681 u104 104),(R u82 Z899 82)⟩,⟨Z1779,(R Z5219 u120 120),Z1779,Z1779⟩,⟨(R u116 Z2648 116),Z5852,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z269,Z3833,Z6936,Z269⟩,⟨(R u82 Z1114 82),(R (R Z4791 u12 12) u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1984 7),Z5442,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u120 120),Z6100,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4040 u12 12) u76 76) u120 120),(R Z7154 u99 99),(R u65 Z428 65)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R Z4859 u12 12) u76 76),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2198,Z5586,Z2198,Z2198⟩,⟨(R u126 Z3197 126),Z6328,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4463,(R Z7370 u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨Z1557,(R Z5018 u120 120),Z1557,Z1557⟩,⟨Z2402,Z5748,Z2402,Z2402⟩,⟨Z3446,(R Z6602 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R (R Z6851 u95 95) u104 104),(R u1 Z40 1)⟩,⟨Z940,(R Z4726 u120 120),(R (R Z7736 u95 95) u104 104),Z940⟩,⟨Z1836,(R Z5324 u120 120),Z1836,Z1836⟩,⟨(R (R Z2740 u54 54) u61 61),Z5964,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R Z6987 u104 104),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R (R Z4808 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,Z5487,Z2047,Z2047⟩,⟨(R u121 Z2952 121),(R Z6142 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z486,(R Z4144 u84 84),Z7217,Z486⟩,⟨Z1369,(R (R Z4875 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2248,Z5623,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6424 u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4508,(R Z7461 u99 99),(R u7 Z707 7)⟩,⟨(R u64 Z1616 64),(R Z5072 u84 84),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u64 Z2462 64),Z5785,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3506,Z6672,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R Z6878 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z4749 u12 12) u76 76),(R Z7763 u111 111),Z1023⟩,⟨Z1902,(R Z5387 u120 120),Z1902,Z1902⟩,⟨(R u126 Z2806 126),(R Z6002 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3991 u12 12) u76 76),(R Z7050 u111 111),(R u71 Z331 71)⟩,⟨Z1200,(R (R Z4826 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u121 Z2121 121),Z5513,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6202,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4243 u120 120),(R Z7265 u99 99),(R Z540 u76 76)⟩,⟨Z1399,(R (R Z4893 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2280,(R Z5647 u120 120),Z2280,Z2280⟩,⟨Z3339,Z6492,Z3339,Z3339⟩⟩,⟨⟨Z774,(R Z4579 u120 120),Z7589,Z774⟩,⟨(R u65 Z1694 65),(R Z5121 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z5810,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z6728 u111 111),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3611,(R Z6772 u99 99),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4651,(R Z7623 u104 104),(R u1 Z823 1)⟩,⟨Z1753,(R Z5176 u84 84),Z1753,Z1753⟩,⟨(R u82 Z2605 82),Z5837,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R Z6912 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R (R Z4775 u12 12) u76 76),(R (R (R Z7824 u99 99) u104 104) u111 111),Z1075⟩,⟨Z1959,Z5427,Z1959,Z1959⟩,⟨Z2850,Z6058,Z2850,Z2850⟩⟩,⟨⟨Z387,(R (R Z4023 u12 12) u76 76),Z7118,Z387⟩,⟨(R u121 Z1270 121),(R (R (R Z4846 u12 12) u76 76) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z5565,Z2173,Z2173⟩,⟨(R u121 Z3060 121),(R Z6284 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z644,Z4392,Z7320,Z644⟩,⟨Z1459,Z4960,Z1459,Z1459⟩,⟨(R Z2347 u111 111),(R Z5702 u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3413,Z6556,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z6829,(R u65 Z27 65)⟩,⟨(R u82 Z910 82),(R Z4699 u120 120),(R (R Z7698 u95 95) u99 99),(R u82 Z910 82)⟩,⟨Z1790,Z5227,Z1790,Z1790⟩,⟨(R u116 Z2694 116),(R Z5863 u120 120),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z288,Z3840,(R Z6941 u104 104),Z288⟩,⟨(R Z1126 u94 94),(R (R Z4795 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z5463,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6112,Z2888,Z2888⟩⟩,⟨⟨Z440,(R (R Z4044 u12 12) u76 76),(R (R Z7164 u104 104) u111 111),Z440⟩,⟨(R u82 Z1322 82),(R (R Z4863 u12 12) u76 76),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2225,(R Z5595 u120 120),Z2225,Z2225⟩,⟨(R u126 Z3207 126),(R Z6340 u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z680,Z4472,(R Z7392 u111 111),Z680⟩,⟨Z1568,Z5042,Z1568,Z1568⟩,⟨Z2409,Z5759,Z2409,Z2409⟩,⟨Z3454,(R Z6618 u111 111),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R Z6858 u104 104),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z4732,(R Z7743 u104 104),(R Z964 u84 84)⟩,⟨(R u116 Z1860 116),Z5344,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2748,Z5978,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z318 71),Z3939,(R Z6996 u104 104),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z4812 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,Z5498,Z2054,Z2054⟩,⟨(R u121 Z2956 121),(R Z6152 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4160 u84 84),Z7223,(R Z490 u76 76)⟩,⟨Z1381,(R (R Z4881 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2256,Z5630,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6432 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4527,(R Z7476 u111 111),(R u7 Z716 7)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5091 u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2493,Z5789,Z2493,Z2493⟩,⟨Z3517,(R Z6692 u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,Z6888,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7771 u95 95) u104 104),Z1041⟩,⟨Z1919,Z5401,Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z6010 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3998 u12 12) u76 76),Z7060,(R u7 Z335 7)⟩,⟨Z1206,(R (R Z4830 u12 12) u76 76),Z1206,Z1206⟩,⟨(R u121 Z2128 121),(R Z5518 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z6212,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z545,Z4251,(R Z7272 u99 99),Z545⟩,⟨Z1407,(R (R Z4897 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2291 u76 76),(R Z5651 u120 120),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3355,(R Z6506 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R Z783 u12 12),Z4594,Z7593,(R Z783 u12 12)⟩,⟨(R Z1706 u99 99),(R Z5126 u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2544 121),(R Z5814 u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,Z6738,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z6786 u99 99),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4662 u120 120),Z7633,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1759,(R (R Z5184 u84 84) u120 120),Z1759,Z1759⟩,⟨Z2632,(R Z5844 u120 120),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3808,Z6920,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4782 u12 12) u76 76),(R (R Z7834 u104 104) u111 111),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1971 u104 104),Z5431,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2865,(R Z6068 u95 95),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4028 u12 12) u76 76),(R Z7132 u104 104),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R (R Z4850 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z5576,Z2183,Z2183⟩,⟨(R u116 Z3105 116),Z6304,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z650,Z4415,(R Z7329 u111 111),Z650⟩,⟨(R (R Z1470 u30 30) u61 61),Z4968,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z5707,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,(R Z6572 u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z6840,(R u65 Z31 65)⟩,⟨(R (R u82 Z914 82) u84 84),Z4707,(R (R Z7713 u99 99) u104 104),(R (R u82 Z914 82) u84 84)⟩,⟨Z1820,Z5246,Z1820,Z1820⟩,⟨(R (R u116 Z2713 116) u120 120),Z5868,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨Z294,Z3859,Z6963,Z294⟩,⟨(R u7 Z1137 7),(R (R Z4799 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5474,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6124,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4076,Z7175,(R Z464 u12 12)⟩,⟨Z1346,(R (R Z4867 u12 12) u76 76),Z1346,Z1346⟩,⟨(R Z2239 u99 99),Z5606,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u64 Z3220 64),Z6406,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z689,Z4484,(R Z7437 u99 99),Z689⟩,⟨Z1577,Z5050,Z1577,Z1577⟩,⟨Z2422,(R Z5771 u120 120),Z2422,Z2422⟩,⟨Z3470,(R Z6632 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3722,(R (R Z6864 u99 99) u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨Z969,(R (R Z4741 u12 12) u76 76),(R Z7750 u99 99),Z969⟩,⟨Z1876,Z5351,Z1876,Z1876⟩,⟨Z2758,Z5986,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7011 u104 104),(R u71 Z322 71)⟩,⟨Z1184,(R (R Z4817 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u57 Z2089 57),Z5502,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),Z6172,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z512,(R Z4184 u84 84),Z7249,Z512⟩,⟨(R Z1390 u95 95),(R (R Z4885 u12 12) u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2268 u12 12),Z5636,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6452,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4544 u120 120),Z7485,(R u7 Z723 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5096 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z5795,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3527,Z6715,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3763,(R Z6892 u95 95),(R Z162 u12 12)⟩,⟨Z1049,(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R (R Z7788 u95 95) u104 104) u111 111),Z1049⟩,⟨Z1923,Z5413,Z1923,Z1923⟩,⟨Z2827,(R Z6020 u111 111),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4004 u12 12) u76 76),Z7069,(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),(R (R Z4834 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2145,Z5531,Z2145,Z2145⟩,⟨(R u57 Z3032 57),Z6236,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,Z4307,Z7279,Z615⟩,⟨(R Z1419 u12 12),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2295,Z5673,Z2295,Z2295⟩,⟨Z3373,(R Z6514 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z794,(R Z4612 u120 120),(R (R Z7600 u95 95) u104 104),Z794⟩,⟨Z1724,(R Z5138 u84 84),Z1724,Z1724⟩,⟨(R u121 Z2551 121),(R Z5820 u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z6744,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z6810,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4667,(R Z7654 u95 95),(R u65 Z854 65)⟩,⟨Z1763,(R (R Z5190 u84 84) u120 120),Z1763,Z1763⟩,⟨(R u116 Z2640 116),Z5848,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z262,Z3823,(R Z6925 u99 99),Z262⟩,⟨Z1105,(R (R Z4787 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1975,Z5436,Z1975,Z1975⟩,⟨(R Z2872 u120 120),(R Z6082 u104 104),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4035 u12 12) u76 76),(R Z7145 u99 99),(R u65 Z421 65)⟩,⟨Z1288,(R (R Z4855 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2188,(R Z5581 u120 120),Z2188,Z2188⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6316 u95 95),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z654,Z4431,(R Z7350 u111 111),Z654⟩,⟨(R (R Z1496 u94 94) u95 95),Z5001,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u126 Z2391 126),(R Z5735 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,(R (R Z6582 u95 95) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R Z6845 u111 111),Z35⟩,⟨Z919,Z4716,(R (R Z7724 u104 104) u111 111),Z919⟩,⟨Z1827,Z5296,Z1827,Z1827⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z5954,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨Z298,Z3863,Z6974,Z298⟩,⟨(R u7 Z1145 7),(R (R Z4804 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2036,Z5480,Z2036,Z2036⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6132,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z476,(R Z4111 u120 120),(R Z7185 u111 111),Z476⟩,⟨Z1358,(R (R Z4871 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2243,(R Z5614 u120 120),Z2243,Z2243⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6416 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4492,(R (R Z7454 u95 95) u99 99),(R Z702 u94 94)⟩,⟨Z1611,(R Z5055 u120 120),Z1611,Z1611⟩,⟨Z2427,Z5778,Z2427,Z2427⟩,⟨Z3498,(R Z6650 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3733,(R Z6869 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨Z987,(R (R Z4745 u12 12) u76 76),(R Z7756 u111 111),Z987⟩,⟨Z1888,Z5371,Z1888,Z1888⟩,⟨Z2769,(R Z5994 u95 95),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3986 u12 12) u76 76),(R Z7030 u104 104),(R u71 Z327 71)⟩,⟨Z1193,(R (R Z4822 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u121 Z2112 121),(R Z5507 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2964 121),Z6192,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z519,Z4211,Z7256,Z519⟩,⟨Z1394,(R (R Z4889 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2273,Z5642,Z2273,Z2273⟩,⟨Z3321,(R Z6468 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z4552,Z7577,(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5107 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z5800,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z6724 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3780,(R Z6896 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1056,(R (R (R Z4762 u12 12) u76 76) u84 84),(R (R Z7800 u99 99) u111 111),Z1056⟩,⟨Z1931,Z5418,Z1931,Z1931⟩,⟨Z2832,Z6032,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4011 u12 12) u76 76),(R Z7075 u99 99),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4838 u12 12) u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2160 u58 58),(R Z5548 u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3046 121),Z6256,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z623,Z4356,Z7289,Z623⟩,⟨Z1427,Z4937,Z1427,Z1427⟩,⟨(R (R Z2318 u46 46) u61 61),Z5680,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,(R Z6534 u95 95),Z3380,Z3380⟩⟩,⟨⟨Z804,Z4635,(R Z7605 u99 99),Z804⟩,⟨Z1735,(R Z5149 u84 84),Z1735,Z1735⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),Z5828,(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3591,Z6754,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,Z6760,(R u1 Z6 1)⟩,⟨(R Z809 u76 76),Z4645,(R Z7614 u99 99),(R Z809 u76 76)⟩,⟨Z1749,(R Z5157 u84 84),Z1749,Z1749⟩,⟨(R u116 Z2598 116),Z5834,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3787,Z6909,(R (R Z193 u76 76) u84 84)⟩,⟨Z1072,(R (R (R Z4767 u12 12) u76 76) u84 84),(R (R Z7820 u99 99) u111 111),Z1072⟩,⟨(R (R Z1950 u46 46) u54 54),Z5424,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2839,Z6052,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4019 u12 12) u76 76),(R Z7100 u99 99),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z4843 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z5561,Z2166,Z2166⟩,⟨(R u121 Z3057 121),Z6272,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z631,Z4371,(R Z7300 u99 99),Z631⟩,⟨(R (R Z1445 u76 76) u84 84),Z4956,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2344 u111 111),Z5698,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3388,(R Z6550 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3653,(R Z6822 u99 99),(R u65 Z24 65)⟩,⟨(R u82 Z907 82),(R Z4684 u120 120),(R Z7682 u111 111),(R u82 Z907 82)⟩,⟨Z1787,Z5221,Z1787,Z1787⟩,⟨Z2652,(R Z5860 u120 120),Z2652,Z2652⟩⟩,⟨⟨Z270,Z3835,(R Z6937 u95 95),Z270⟩,⟨(R u82 Z1115 82),(R (R Z4792 u12 12) u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1986 7),Z5453,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2877,Z6104,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4041 u12 12) u76 76),(R (R Z7155 u99 99) u111 111),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R Z4860 u12 12) u76 76),(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨Z2207,Z5589,Z2207,Z2207⟩,⟨(R u126 Z3198 126),(R Z6330 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4464,(R Z7372 u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨Z1560,Z5035,Z1560,Z1560⟩,⟨Z2404,(R Z5750 u120 120),Z2404,Z2404⟩,⟨Z3447,(R Z6604 u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z6852 u95 95),(R u1 Z42 1)⟩,⟨Z942,(R Z4727 u120 120),(R Z7737 u95 95),Z942⟩,⟨(R Z1839 u52 52),Z5339,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5968,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3895 u12 12) u76 76),Z6988,(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z4809 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2048,(R Z5491 u120 120),Z2048,Z2048⟩,⟨(R u121 Z2953 121),(R Z6144 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4147 u84 84),(R Z7218 u95 95),(R Z487 u76 76)⟩,⟨Z1370,(R (R Z4876 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2250,Z5625,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6426,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4515,(R Z7463 u104 104),(R u7 Z710 7)⟩,⟨Z1623,(R Z5086 u84 84),Z1623,Z1623⟩,⟨Z2463,(R Z5786 u120 120),Z2463,Z2463⟩,⟨Z3509,(R (R Z6680 u104 104) u111 111),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,Z6884,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R (R Z4750 u12 12) u76 76),Z7765,Z1030⟩,⟨Z1903,(R Z5394 u120 120),Z1903,Z1903⟩,⟨(R u126 Z2807 126),(R Z6004 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3992 u12 12) u76 76),Z7055,(R u71 Z332 71)⟩,⟨Z1201,(R (R Z4827 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u121 Z2123 121),Z5514,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z6204,Z3018,Z3018⟩⟩,⟨⟨(R Z541 u76 76),(R Z4244 u120 120),Z7266,(R Z541 u76 76)⟩,⟨Z1401,(R (R Z4894 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2282,Z5648,Z2282,Z2282⟩,⟨Z3351,Z6494,Z3351,Z3351⟩⟩,⟨⟨(R Z779 u12 12),(R Z4580 u120 120),(R Z7590 u99 99),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5123 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z5811 u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3551,Z6732,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z6774 u104 104),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4654,(R (R Z7624 u104 104) u111 111),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1754,(R Z5177 u84 84),Z1754,Z1754⟩,⟨Z2613,(R Z5840 u120 120),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,Z6913,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z4777 u12 12) u76 76),(R (R Z7826 u99 99) u104 104),Z1076⟩,⟨Z1960,(R Z5428 u120 120),Z1960,Z1960⟩,⟨Z2851,Z6060,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4024 u12 12) u76 76),Z7124,(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z4847 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,(R Z5569 u120 120),Z2175,Z2175⟩,⟨Z3071,Z6292,Z3071,Z3071⟩⟩,⟨⟨Z646,Z4402,Z7322,Z646⟩,⟨Z1461,Z4961,Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z5704,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,(R Z6560 u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z6832 u99 99),(R u65 Z28 65)⟩,⟨(R (R u82 Z911 82) u84 84),(R Z4700 u120 120),(R Z7705 u99 99),(R (R u82 Z911 82) u84 84)⟩,⟨Z1791,Z5234,Z1791,Z1791⟩,⟨(R u116 Z2695 116),Z5865,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z289,Z3841,Z6942,Z289⟩,⟨Z1129,(R (R (R Z4796 u12 12) u76 76) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z5470 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2898 64),Z6118,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z459,(R (R Z4046 u12 12) u76 76),(R Z7167 u111 111),Z459⟩,⟨(R u82 Z1328 82),(R (R Z4864 u12 12) u76 76),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z2236 u99 99) u111 111),Z5597,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6348,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z682,Z4475,Z7413,Z682⟩,⟨Z1569,Z5046,Z1569,Z1569⟩,⟨Z2411,Z5760,Z2411,Z2411⟩,⟨Z3456,(R Z6620 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3713,Z6859,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z966 u84 84),(R (R (R Z4733 u12 12) u76 76) u84 84),Z7744,(R Z966 u84 84)⟩,⟨(R u116 Z1864 116),Z5348,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2749,Z5980,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3974 u12 12) u76 76),(R Z6998 u111 111),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z4814 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z5499,Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z6154,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,(R Z4167 u84 84),(R Z7224 u111 111),Z491⟩,⟨Z1387,(R (R Z4882 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2259,Z5631,Z2259,Z2259⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6440 u111 111),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4531,(R Z7479 u104 104),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5092 u84 84),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z5791,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3519,Z6700,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3754,Z6889,Z141⟩,⟨Z1044,(R (R (R Z4754 u12 12) u76 76) u84 84),(R (R (R Z7777 u95 95) u99 99) u104 104),Z1044⟩,⟨Z1920,Z5402,Z1920,Z1920⟩,⟨(R Z2821 u120 120),(R Z6012 u104 104),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3999 u12 12) u76 76),(R Z7061 u99 99),(R u7 Z336 7)⟩,⟨Z1207,(R (R Z4831 u12 12) u76 76),Z1207,Z1207⟩,⟨Z2131,Z5519,Z2131,Z2131⟩,⟨(R u57 Z3022 57),(R Z6216 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z4300,(R (R Z7273 u99 99) u104 104),Z599⟩,⟨Z1409,(R (R (R Z4898 u12 12) u76 76) u120 120),Z1409,Z1409⟩,⟨(R Z2292 u76 76),Z5652,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3357,(R Z6508 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R Z784 u12 12),Z4595,(R Z7594 u111 111),(R Z784 u12 12)⟩,⟨Z1712,(R Z5127 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z5815 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6740,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R Z6788 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4663 u120 120),Z7646,(R u65 Z849 65)⟩,⟨Z1760,(R Z5186 u84 84),Z1760,Z1760⟩,⟨(R Z2634 u52 52),Z5845,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3809,Z6922,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z4783 u12 12) u76 76),(R Z7837 u111 111),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R Z1972 u104 104),Z5432,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2866,(R Z6074 u99 99),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4030 u12 12) u76 76),Z7133,(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R (R Z4852 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z5577,Z2185,Z2185⟩,⟨(R u116 Z3106 116),Z6308,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z651,Z4418,Z7333,Z651⟩,⟨(R (R Z1472 u30 30) u61 61),Z4971,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z5714 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R (R Z6574 u95 95) u99 99),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z6841 u99 99),(R u65 Z32 65)⟩,⟨(R u82 Z915 82),(R Z4711 u120 120),(R Z7714 u99 99),(R u82 Z915 82)⟩,⟨Z1822,(R Z5274 u120 120),Z1822,Z1822⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z5869 u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨Z295,Z3860,(R Z6964 u99 99),Z295⟩,⟨(R u7 Z1139 7),(R (R Z4801 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5476,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6126,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z466 u12 12),Z4080,Z7176,(R Z466 u12 12)⟩,⟨Z1347,(R (R Z4868 u12 12) u76 76),Z1347,Z1347⟩,⟨(R (R Z2240 u99 99) u111 111),Z5608,(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨(R u64 Z3221 64),Z6408,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z691,Z4486,Z7440,Z691⟩,⟨Z1578,(R Z5051 u120 120),Z1578,Z1578⟩,⟨Z2423,Z5772,Z2423,Z2423⟩,⟨Z3471,(R (R Z6634 u99 99) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R Z6865 u99 99),(R u65 Z68 65)⟩,⟨Z975,(R (R Z4742 u12 12) u76 76),(R (R Z7751 u99 99) u111 111),Z975⟩,⟨Z1877,Z5355,Z1877,Z1877⟩,⟨Z2761,Z5988,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7017 u99 99) u104 104),(R u71 Z324 71)⟩,⟨Z1187,(R (R Z4818 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u57 Z2095 57),(R Z5503 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6176,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4203,(R Z7250 u99 99),(R Z514 u12 12)⟩,⟨Z1391,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1391,Z1391⟩,⟨Z2269,Z5637,Z2269,Z2269⟩,⟨Z3317,Z6456,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),Z4547,Z7568,(R u7 Z725 7)⟩,⟨Z1659,(R (R Z5099 u84 84) u120 120),Z1659,Z1659⟩,⟨(R (R Z2506 u104 104) u128 128),Z5796,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3530,Z6716,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3775,Z6893,(R Z163 u12 12)⟩,⟨Z1051,(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z7791 u95 95) u111 111),Z1051⟩,⟨Z1924,(R Z5415 u120 120),Z1924,Z1924⟩,⟨Z2828,Z6026,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4007 u12 12) u76 76),Z7072,(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4835 u12 12) u76 76) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2151,Z5534,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z6244,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z618,Z4308,(R Z7283 u104 104),Z618⟩,⟨(R Z1420 u12 12),(R (R (R Z4902 u12 12) u76 76) u120 120),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2308,(R Z5677 u120 120),Z2308,Z2308⟩,⟨Z3375,(R Z6516 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z798,Z4615,(R Z7601 u95 95),Z798⟩,⟨Z1726,(R Z5142 u84 84),Z1726,Z1726⟩,⟨Z2560,Z5821,Z2560,Z2560⟩,⟨Z3579,(R Z6745 u111 111),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z6811 u99 99),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4668,(R Z7660 u99 99),(R u65 Z856 65)⟩,⟨Z1764,(R (R Z5191 u84 84) u120 120),Z1764,Z1764⟩,⟨(R u116 Z2643 116),Z5849,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z265,Z3824,(R Z6927 u104 104),Z265⟩,⟨(R u82 Z1108 82),(R (R Z4788 u12 12) u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1976 u104 104),Z5437,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2873 u120 120),(R Z6084 u104 104),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4036 u12 12) u76 76),(R Z7147 u104 104),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z4856 u12 12) u76 76) u120 120),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨Z2189,Z5583,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6318,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z657,Z4443,(R Z7357 u104 104),Z657⟩,⟨(R (R Z1497 u94 94) u95 95),Z5007,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u126 Z2393 126),Z5736,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,(R (R Z6584 u95 95) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z6847,(R u1 Z36 1)⟩,⟨Z922,Z4720,(R Z7726 u104 104),Z922⟩,⟨Z1829,Z5297,Z1829,Z1829⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z5956,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3866,Z6976,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R (R Z4805 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5481,Z2041,Z2041⟩,⟨(R u121 Z2949 121),(R Z6134 u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,(R Z4112 u120 120),(R Z7195 u99 99),Z483⟩,⟨Z1359,(R (R Z4872 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2244,Z5615,Z2244,Z2244⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),Z6418,(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4499,(R (R Z7456 u95 95) u104 104),(R Z703 u94 94)⟩,⟨Z1612,(R Z5063 u84 84),Z1612,Z1612⟩,⟨Z2454,(R Z5780 u120 120),Z2454,Z2454⟩,⟨Z3501,(R Z6652 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z6874 u104 104),Z88⟩,⟨(R (R Z992 u18 18) u52 52),(R (R Z4746 u12 12) u76 76),(R Z7759 u104 104),(R (R Z992 u18 18) u52 52)⟩,⟨Z1893,(R Z5379 u120 120),Z1893,Z1893⟩,⟨Z2770,(R Z5996 u95 95),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3987 u12 12) u76 76),(R Z7031 u111 111),(R u71 Z328 71)⟩,⟨Z1194,(R (R (R Z4823 u12 12) u76 76) u120 120),Z1194,Z1194⟩,⟨(R u121 Z2115 121),Z5508,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6194,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z531,Z4215,(R Z7257 u95 95),Z531⟩,⟨Z1395,(R (R Z4890 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2274,Z5643,Z2274,Z2274⟩,⟨Z3322,Z6472,Z3322,Z3322⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),Z4554,Z7578,(R (R Z754 u95 95) u111 111)⟩,⟨(R u1 Z1674 1),(R (R Z5112 u84 84) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z5806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z6725,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3782,Z6897,(R Z189 u76 76)⟩,⟨Z1058,(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z7808 u104 104),Z1058⟩,⟨Z1937,Z5419,Z1937,Z1937⟩,⟨Z2833,Z6036,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4012 u12 12) u76 76),(R Z7077 u104 104),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z4839 u12 12) u76 76),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z5551,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6260 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z625,(R Z4358 u120 120),Z7294,Z625⟩,⟨Z1433,Z4947,Z1433,Z1433⟩,⟨(R (R Z2319 u46 46) u61 61),Z5686,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,(R Z6536 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R Z805 u76 76),(R Z4639 u120 120),(R Z7607 u104 104),(R Z805 u76 76)⟩,⟨Z1740,(R Z5151 u84 84),Z1740,Z1740⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),(R Z5829 u120 120),(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3593,(R Z6755 u95 95),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39717 ok39717)
