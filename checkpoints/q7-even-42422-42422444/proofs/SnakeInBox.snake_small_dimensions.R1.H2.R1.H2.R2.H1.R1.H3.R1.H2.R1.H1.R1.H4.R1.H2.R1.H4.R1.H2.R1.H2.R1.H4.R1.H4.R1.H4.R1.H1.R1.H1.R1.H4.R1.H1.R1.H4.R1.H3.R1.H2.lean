import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s41013 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 206716307161176) (lf 90117) (lf 90117)) (node (lf 88521223348365) (lf 1053936877918584843) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416639129) (lf 8855256905078282829868) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 1103489671583268896) (lf 14832853149) (lf 14832853149))) (node (node (lf 684626317392527492) (lf 3211543) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15235063971) (lf 17046790270) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 6051198665889813790732) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940557) (lf 3260753) (lf 14026940557) (lf 14026940557)) (node (lf 1044931881714614408) (lf 8264952076524132401176) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6376005711) (lf 139652204838996) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 7453250302382673575962) (lf 1925227) (lf 1925227))) (node (node (lf 12282175639) (lf 3187075) (lf 12282175639) (lf 12282175639)) (node (lf 1369155862660481040) (lf 100066027552796) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834291348) (lf 9150639022727563657306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 62129856913489))) (node (node (node (lf 1597573) (lf 1720444884563509310) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 981883683873701940) (lf 6375596059) (lf 6375596059)) (node (lf 12752076954) (lf 8634031084182186917932) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862875) (lf 1103492970520854566) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 95118293082253) (lf 3195173) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056227) (lf 1026940568519524363) (lf 12148056227) (lf 12148056227)) (node (lf 1468216364241534982) (lf 8634085131775761973300) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 9003074083391570215076) (lf 6493947545257412608012) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403111059) (lf 3490139) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 136354743648356) (lf 16040714439) (lf 16040714439)) (node (lf 1071986469458690218) (lf 891813892429758502) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 84122774184073) (lf 810731505138958360) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 8265096193911231774748) (lf 1466419) (lf 1466419)) (node (lf 16577519767) (lf 9371999957110039068772) (lf 16577519767) (lf 16577519767)) (lf 132506789224625))) (node (node (node (lf 1409392645) (lf 3293443) (lf 1409392645) (lf 1409392645)) (node (lf 53328528793625) (lf 1144013269854748683) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819292335) (lf 8634103141776224976940) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 1103490773108179006) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647199) (lf 3244337) (lf 647199) (lf 647199)) (node (lf 56628540203047) (lf 1144039658134208523) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772278987) (lf 9372062981116543303732) (lf 15772278987) (lf 15772278987)) (node (lf 135805324288199) (lf 936849886958714892) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 99516071190675) (lf 3506533) (lf 99516071190675) (lf 99516071190675)) (node (lf 130303739076749) (lf 8634103130781108699160) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 9371927890719907987540) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826572574827) (lf 1071965575314260038) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 119309428007049) (lf 810733698323546123) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716973625493) (lf 8855446047466539712540) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885013) (lf 1103496267042521096) (lf 16711885013) (lf 16711885013)) (lf 2007219))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 10805813401) (lf 15033171979) (lf 10805813401) (lf 10805813401)) (node (lf 12752126112) (lf 8412535051706494795828) (lf 12752126112) (lf 12752126112)) (node (lf 1013431976714764448) (lf 7969669054559328321544) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1695919) (lf 3260741) (lf 1695919) (lf 1695919)) (node (lf 15637815463) (lf 8855139800492854706200) (lf 15637815463) (lf 15637815463)) (node (lf 14832771269) (lf 8855419040162426601526) (lf 14832771269) (lf 14832771269)) (node (lf 62129454243941) (lf 999900282278887444) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7822122132367603810436) (lf 3408241) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 8486276978811053899804) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (lf 132507192058031)) (node (node (lf 14698111123) (lf 1144000075715018763) (lf 14698111123) (lf 14698111123)) (node (lf 101717107859607) (lf 98967589650476) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 1103472078591655956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 8523800679)))) (node (node (node (node (lf 155655) (lf 1121531563521933496) (lf 155655) (lf 155655)) (node (lf 720662262378037388) (lf 1080958477897957420) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416622745) (lf 119858310889516) (lf 12416622745) (lf 12416622745)) (node (lf 1810645) (lf 1103512761327796256) (lf 1810645) (lf 1810645))) (node (node (lf 352267) (lf 3326231) (lf 352267) (lf 352267)) (node (lf 12013887651) (lf 1008922871206674443) (lf 12013887651) (lf 12013887651)) (node (lf 1459221259480481796) (lf 8855392017465150701620) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731139018789) (lf 828743704692031500) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879587985) (lf 3391829) (lf 11879587985) (lf 11879587985)) (node (lf 1400875) (lf 8855247886883911794712) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 131956025983066) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098570) (lf 7674593220167616217120) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686383) (lf 8855256896282189807644) (lf 16174686383) (lf 16174686383)) (node (lf 14967054535) (lf 8634103170363527299168) (lf 14967054535) (lf 14967054535)) (lf 1657386792662138960))) (node (node (node (lf 1204363) (lf 140203773386943) (lf 1204363) (lf 1204363)) (node (lf 10805829787) (lf 1008905281906409524) (lf 10805829787) (lf 10805829787)) (node (lf 434205) (lf 8265123224305089069100) (lf 434205) (lf 434205)) (node (lf 140202833862863) (lf 1103490772168654896) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 10537246853) (lf 3211559) (lf 10537246853) (lf 10537246853)) (node (lf 12148121765) (lf 1080983764853276683) (lf 12148121765) (lf 12148121765)) (node (lf 12027736546106338197510) (lf 8634103146174271488052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 7305604284502109274124) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161240211) (lf 3277151) (lf 14161240211) (lf 14161240211)) (node (lf 3020251173) (lf 8486457120597125791768) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 136354877866086) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177963) (lf 999900283486847014) (lf 16175177963) (lf 16175177963))) (node (node (lf 101715631349911) (lf 954846693215076376) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482931) (lf 8855392004271011168284) (lf 1482931) (lf 1482931)) (node (lf 1108004269683425430) (lf 9372026979807314968678) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1085498367650955440))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 10625473221738958618640) (lf 981884780365135883) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 17114325151) (lf 8855473077860397006892) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315872) (lf 1103512763743715396) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1187975) (lf 3473717) (lf 1187975) (lf 1187975)) (node (lf 10847144912193109417990) (lf 1117021358502264843) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314800843) (lf 126456051843126) (lf 129207314800843) (lf 129207314800843)) (node (lf 127008828350631) (lf 6493929535256949604372) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136283283) (lf 3309929) (lf 117110136283283) (lf 117110136283283)) (node (lf 1062944631225090188) (lf 9150638986443679940632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 8855446078252865290324) (lf 5704933395) (lf 5704933395)) (node (lf 69826438324303) (lf 999917876880851032) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969822186296669536392) (lf 954848888546885643) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1098979476296204436) (lf 8855464061865049227292) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711884953) (lf 1103463281961631756) (lf 16711884953) (lf 16711884953)) (lf 1859795))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 15100813469) (lf 15301640203) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 9150404814656219037748) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 828753600028393480) (lf 1859683) (lf 1859683))) (node (node (lf 2214731789) (lf 3211591) (lf 2214731789) (lf 2214731789)) (node (lf 12416589989) (lf 6715389545532692463640) (lf 12416589989) (lf 12416589989)) (node (lf 15906513037) (lf 9150611981338590085174) (lf 15906513037) (lf 15906513037)) (node (lf 1621357445551800420) (lf 828750302432985110) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7822230220957885309060) (lf 3359091) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 9371720694350722990108) (lf 16040468655) (lf 16040468655)) (node (lf 12544182333624451366932) (lf 8634085152666482901082) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 131407411994831)) (node (node (lf 18143888236557) (lf 11543085067) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 8412526040109193527340) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1103486372243030036) (lf 122610245066955) (lf 122610245066955)) (lf 16712130791)))) (node (node (node (node (lf 286739) (lf 2007277) (lf 286739) (lf 286739)) (node (lf 990879889489035404) (lf 1144008872412823596) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 2039993) (lf 128654404042796) (lf 2039993) (lf 2039993)) (node (lf 69825498701915) (lf 1103492970386636836) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1400971) (lf 3244315) (lf 1400971) (lf 1400971)) (node (lf 55528357404707) (lf 1053958868151468039) (lf 55528357404707) (lf 55528357404707)) (node (lf 14295802051) (lf 8412697181293080428596) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727093284) (lf 7453151215494289850380) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1204243) (lf 3178841) (lf 1204243) (lf 1204243)) (node (lf 11745468587) (lf 7822239225953552613400) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 126458870415456) (lf 14027448523) (lf 14027448523)) (node (lf 13355938164155175485482) (lf 999900283084193824) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 48930482233367) (lf 3506559) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686381) (lf 123155772080156) (lf 16174686381) (lf 16174686381)) (node (lf 14564253847) (lf 9150621011627589025888) (lf 14564253847) (lf 14564253847)) (lf 132507192107241))) (node (node (node (lf 1597587) (lf 140203706269886) (lf 1597587) (lf 1597587)) (node (lf 10671579287) (lf 1080962874132037639) (lf 10671579287) (lf 10671579287)) (node (lf 69823216672799) (lf 9150566939844758159404) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612367) (lf 1103512762401538096) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 139275) (lf 3326247) (lf 139275) (lf 139275)) (node (lf 15369412773) (lf 1053965467167572064) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 8855473082258443518004) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 8781343810401557757964) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46731190542357) (lf 3408225) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288702989) (lf 9371900836136794882072) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473473078771728) (lf 139653681234026) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177957) (lf 8560199070791429079082) (lf 16175177957) (lf 16175177957))) (node (node (lf 119309428007063) (lf 1035911486239457304) (lf 119309428007063) (lf 119309428007063)) (node (lf 12282388643) (lf 8412697168098940895260) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1103469878763061256) (lf 66526963769429) (lf 66526963769429)) (lf 974899))) (node (node (node (lf 13221568645) (lf 3211529) (lf 13221568645) (lf 13221568645)) (node (lf 10625756950164750401552) (lf 1080963973643681803) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325151) (lf 9371999926323713490988) (lf 17114325151) (lf 17114325151)) (node (lf 123710025179345) (lf 1103509466550960216) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1302667) (lf 3244351) (lf 1302667) (lf 1302667)) (node (lf 15503646887) (lf 1144046255204073483) (lf 15503646887) (lf 15503646887)) (node (lf 14832771275) (lf 139650191573046) (lf 14832771275) (lf 14832771275)) (node (lf 135805189808295) (lf 828750302298767380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 99516071190661) (lf 3441003) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719399) (lf 9372062965723380514840) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 8855464092651374805076) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567638062) (lf 8781587038866296668234) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10404098780955983101962) (lf 1026906486007955484) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638307581975) (lf 8855473069064303984668) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554264) (lf 1103486371706159116) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 2040053))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 8264866511433774596240) (lf 15436177510) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14161584323) (lf 123157382692916) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 936849886690279432) (lf 7181459491) (lf 7181459491))) (node (node (lf 3288473609) (lf 3342663) (lf 3288473609) (lf 3288473609)) (node (lf 15637880997) (lf 8412490000317058220056) (lf 15637880997) (lf 15637880997)) (node (lf 990906280788394124) (lf 9371999931821271629878) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15638257893) (lf 882806692101259286) (lf 15638257893) (lf 15638257893))) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 8043591149838238384156) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 8486529214475047567450) (lf 117112149942421) (lf 117112149942421)) (lf 140203773452463)) (node (node (lf 18143888187405) (lf 954857684640038923) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 9150395803058917769260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 1103496267847827476) (lf 999920078253867210) (lf 999920078253867210)) (lf 2089207)))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 12080734260) (lf 4228128799) (lf 4228128799)) (node (lf 12819194011) (lf 8043735273822407524396) (lf 12819194011) (lf 12819194011)) (node (lf 12913153249393756454942) (lf 134702523793446) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 9887580933094851559428) (lf 3211553) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 55528894275589) (lf 1117009264881107028) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295801989) (lf 9150566944242804670516) (lf 14295801989) (lf 14295801989)) (node (lf 128108474179749) (lf 8559955859918876213260) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 11745452195) (lf 125354526933016) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 139653010145376) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962027) (lf 828755801064947750) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 48929945329673) (lf 702645106632753163) (lf 48929945329673) (lf 48929945329673)) (node (lf 1450129) (lf 131951865233436) (lf 1450129) (lf 1450129)) (node (lf 14161600663) (lf 9372026976508780085344) (lf 14161600663) (lf 14161600663)) (lf 132507191877809))) (node (node (node (lf 872488965) (lf 3195139) (lf 872488965) (lf 872488965)) (node (lf 14966579351) (lf 1116991672695062580) (lf 14966579351) (lf 14966579351)) (node (lf 1564855) (lf 8634085127377715462188) (lf 1564855) (lf 1564855)) (node (lf 9371954918371161129118) (lf 134705074077790) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 385035) (lf 3309867) (lf 385035) (lf 385035)) (node (lf 125906229436549) (lf 1117015860944044043) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519691862294538) (lf 9150639001836842729524) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 128108608643271) (lf 7453250294686092181516) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 95119232770189) (lf 8486511163792654336024) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 8412697198885266473044) (lf 16175079633) (lf 16175079633)) (node (lf 15906676909) (lf 1044939579503476798) (lf 15906676909) (lf 15906676909))) (node (node (lf 119309428007061) (lf 1143997877296545816) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 1549291054346960920) (lf 1103486371437723656) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 1666396739890462770))) (node (node (node (lf 11074183301) (lf 3326217) (lf 11074183301) (lf 11074183301)) (node (lf 10805829785) (lf 14228217940) (lf 10805829785) (lf 10805829785)) (node (lf 12416589985) (lf 100067638165556) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 828743704423596040) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 11208532105) (lf 8043483061248158040088) (lf 11208532105) (lf 11208532105)) (node (lf 15906463941) (lf 9150539923744552026166) (lf 15906463941) (lf 15906463941)) (node (lf 9076843046387410583718) (lf 7969741118750436147220) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670533) (lf 3285391) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243499) (lf 7822194192156302082076) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 8855473099850629562452) (lf 1728707) (lf 1728707)) (lf 132507192090831)) (node (node (lf 10537361555) (lf 1080949679992307723) (lf 10537361555) (lf 10537361555)) (node (lf 101717107957927) (lf 9150666010240467468316) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 1103503963892465676) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2023543))) (node (node (node (lf 1188963496369373188) (lf 3277077) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2886000675) (lf 16643981319) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 131953475846196) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1071957875511640072) (lf 15369789603) (lf 15369789603))) (node (node (lf 5436219409) (lf 3342667) (lf 5436219409) (lf 5436219409)) (node (lf 15637815433) (lf 9150359763266782461976) (lf 15637815433) (lf 15637815433)) (node (lf 1062970472298741900) (lf 126458065109076) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16175145189) (lf 999900282413105174) (lf 16175145189) (lf 16175145189))) (node (node (lf 10256632915856606773254) (lf 3449251) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1450033) (lf 8633886960198017777692) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 9371972930014716657754) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372026984762365821102)) (node (node (lf 121506840682651) (lf 1008900883591462956) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416639157) (lf 8043600165833586163756) (lf 12416639157) (lf 12416639157)) (node (lf 999919527894007962) (lf 134702523695130) (lf 999919527894007962) (lf 999919527894007962)) (lf 2023607))))) (node (node (node (node (node (lf 155653) (lf 206716307046488) (lf 155653) (lf 155653)) (node (lf 121506840682645) (lf 1080958476085460999) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622839) (lf 9150404810258172526636) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 1103490771094913056) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3227927) (lf 1138699) (lf 1138699)) (node (lf 11476983971) (lf 981901273039798283) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 8412670159695316156468) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 6124985642184786214924) (lf 15772442787) (lf 15772442787))) (node (node (lf 10805715081) (lf 3293521) (lf 10805715081) (lf 10805715081)) (node (lf 1044936279761125512) (lf 8412526029114077249560) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449747535) (lf 125358956118106) (lf 7449747535) (lf 7449747535)) (node (lf 61030076801099) (lf 909828290133966874) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12282159251) (lf 3219847) (lf 12282159251) (lf 12282159251)) (node (lf 11879702701) (lf 7822239228152575868956) (lf 11879702701) (lf 11879702701)) (node (lf 14967054547) (lf 9371999951612480929882) (lf 14967054547) (lf 14967054547)) (lf 62129856913457))) (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 4228112407) (lf 981883680853491723) (lf 4228112407) (lf 4228112407)) (node (lf 11946770586) (lf 8855392013067104190508) (lf 11946770586) (lf 11946770586)) (node (lf 15101321423) (lf 1103500667102363686) (lf 15101321423) (lf 15101321423))) (node (node (lf 10537279629) (lf 3227941) (lf 10537279629) (lf 10537279629)) (node (lf 15369281699) (lf 1053962168632688730) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106338197510) (lf 8855446060660679245876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041038983332) (lf 828747003226963980) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3162463) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131685) (lf 139648178307096) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 139653278580836) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458493610) (lf 909828290939273254) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101715094462613) (lf 10201653272) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691421747) (lf 8412670146501176623132) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621060294) (lf 9150666049822886068324) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 1085498367919587536))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 12214255623) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292319) (lf 8855464070661142249516) (lf 12819292319) (lf 12819292319)) (node (lf 53332287299617) (lf 1103492972131467326) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647215) (lf 3309873) (lf 647215) (lf 647215)) (node (lf 10846928735012479320070) (lf 1144040758250029158) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 116560447045686) (lf 14698504387) (lf 14698504387)) (node (lf 128108608413863) (lf 7453376395475658784780) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108257235091) (lf 3359079) (lf 117108257235091) (lf 117108257235091)) (node (lf 792728653582860428) (lf 9150611964845915668504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 69826572574823) (lf 972891881070067792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6789122479188201341064) (lf 810733704162213916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296319140) (lf 9150593952646429409308) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564368537) (lf 1103500665089097736) (lf 14564368537) (lf 14564368537)) (lf 2023651))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 123705863938201) (lf 15033524320) (lf 123705863938201) (lf 123705863938201)) (node (lf 12349472928) (lf 8486322028001467220020) (lf 12349472928) (lf 12349472928)) (node (lf 1013431976714698912) (lf 8559964864919107715080) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7600842271574581133446) (lf 3293509) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416508041) (lf 9150287705672744402968) (lf 12416508041) (lf 12416508041)) (node (lf 15906513093) (lf 9371927874227233570870) (lf 15906513093) (lf 15906513093)) (node (lf 66527500755045) (lf 7969849205141493235732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7822230220957885309074) (lf 3441009) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702699) (lf 8633850931400998748188) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 9372026969911710318676) (lf 48933972254741) (lf 48933972254741)) (lf 140203907735759)) (node (node (lf 8043492070650799079562) (lf 810742499986800684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669479) (lf 7822230229749414133804) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350219) (lf 1103473178103300116) (lf 122610379350219) (lf 122610379350219)) (lf 8523800631)))) (node (node (node (node (lf 155659) (lf 1121531563521802424) (lf 155659) (lf 155659)) (node (lf 990879889489084564) (lf 1116987274648551468) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711622837) (lf 123156845821996) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 1103473179177041956) (lf 14832803997) (lf 14832803997))) (node (node (lf 614411) (lf 3490073) (lf 614411) (lf 614411)) (node (lf 15235113123) (lf 1008922874092453972) (lf 15235113123) (lf 15235113123)) (node (lf 11953940565910645915652) (lf 9150539922645040398388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603338648727339076) (lf 7010429357724455305228) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 14027071633) (lf 3424597) (lf 14027071633) (lf 14027071633)) (node (lf 10994466657705893576714) (lf 9150395792063801491480) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 136354072559706) (lf 6375989319) (lf 6375989319)) (node (lf 1630363545429098538) (lf 891813892027105312) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686383) (lf 9371765730346996776988) (lf 16174686383) (lf 16174686383)) (node (lf 16577716441) (lf 8855464099248444571744) (lf 16577716441) (lf 16577716441)) (lf 1657386792662138928))) (node (node (node (lf 1335435) (lf 140204243271902) (lf 1335435) (lf 1335435)) (node (lf 10805829783) (lf 1026919677798285323) (lf 10805829783) (lf 10805829783)) (node (lf 368669) (lf 8412697176895033917484) (lf 368669) (lf 368669)) (node (lf 14967070927) (lf 1103492971191943216) (lf 14967070927) (lf 14967070927))) (node (node (lf 11610988677) (lf 3227943) (lf 11610988677) (lf 11610988677)) (node (lf 11611185285) (lf 1117012563415990362) (lf 11611185285) (lf 11611185285)) (node (lf 15503777987) (lf 8855464075059188760628) (lf 15503777987) (lf 15503777987)) (node (lf 57731273252903) (lf 7674539165976971395084) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741897609229) (lf 8634031073187070640152) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791076880) (lf 139653412798566) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906726117) (lf 1044936279760633894) (lf 15906726117) (lf 15906726117))) (node (node (lf 119307817394327) (lf 981868287690473483) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170915) (lf 9150539909450900865052) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568620961942) (lf 9150666053121420951658) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1085497268139327664))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 87046200935750735069642768) (lf 1026920777309929483) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819292335) (lf 9150620983040286703660) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401054597152) (lf 1103492972668338246) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1302673) (lf 3359031) (lf 1302673) (lf 1302673)) (node (lf 88859811120685952352403462) (lf 1144042957273284714) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 128655075131446) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726941383) (lf 828744804740546580) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 86321931657349) (lf 3342697) (lf 86321931657349) (lf 86321931657349)) (node (lf 1062946280693858444) (lf 9371999915328597213208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586627) (lf 9150593983432754987092) (lf 6107586627) (lf 6107586627)) (node (lf 69826438324271) (lf 1044953873154637912) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7969822190145161576584) (lf 954848892238331932) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1499191) (lf 9150611967044938924060) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 1103466580496564236) (lf 136904298930389) (lf 136904298930389)) (lf 1859763))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 10805780625) (lf 15301959780) (lf 10805780625) (lf 10805780625)) (node (lf 5033746499) (lf 9371765743541136310324) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473613) (lf 3227975) (lf 3288473613) (lf 3288473613)) (node (lf 11879620745) (lf 94568200896536) (lf 11879620745) (lf 11879620745)) (node (lf 14832672909) (lf 9371972910223507357750) (lf 14832672909) (lf 14832672909)) (node (lf 1621361843598311524) (lf 7969714098252183502870) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 6715425576528734748700) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 8855446081551400173658) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 131407411994799)) (node (node (lf 2214830107) (lf 11543863340) (lf 2214830107) (lf 2214830107)) (node (lf 135802505322647) (lf 8486313016404165951532) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1103489670777962516) (lf 122610245066907) (lf 122610245066907)) (lf 2040055)))) (node (node (node (node (lf 548883) (lf 2007261) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 819754097288069172) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 131952938975276) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701903) (lf 1103500666968145956) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1663115) (lf 3277083) (lf 1663115) (lf 1663115)) (node (lf 55528894275619) (lf 1053958868151468043) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 8486484157588052852788) (lf 15369543875) (lf 15369543875)) (node (lf 128108474425541) (lf 7674512144379207122956) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1543675923) (lf 3227993) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 9150404799263056248856) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 128657893703776) (lf 14027448519) (lf 14027448519)) (node (lf 131407546245347) (lf 1044936279357980704) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 48929945346057) (lf 85771235328007) (lf 48929945346057) (lf 48929945346057)) (node (lf 11879686289) (lf 125354795368476) (lf 11879686289) (lf 11879686289)) (node (lf 16577667223) (lf 8855491120846208843872) (lf 16577667223) (lf 16577667223)) (lf 132507192107185))) (node (node (node (lf 1597603) (lf 1148553160883421374) (lf 1597603) (lf 1597603)) (node (lf 12819095707) (lf 1080962875676033076) (lf 12819095707) (lf 12819095707)) (node (lf 1432179319744348190) (lf 9371927868729675431980) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 140202699612319) (lf 134702926594110) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 253969) (lf 3162411) (lf 253969) (lf 253969)) (node (lf 15369281669) (lf 1053965465221333003) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 9150620987438333214772) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214782563847118798886) (lf 828750301761896460) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390292645) (lf 8412697165899917639704) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 136355548954736) (lf 15101206735) (lf 15101206735)) (node (lf 1974509) (lf 936849889374634032) (lf 1974509) (lf 1974509))) (node (node (lf 88520954912905) (lf 1080947482513244184) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 8486484144393913319452) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 1103472077786349576) (lf 53332287332377) (lf 53332287332377)) (lf 811091))) (node (node (node (lf 10000375941) (lf 3227913) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 1116992771199516683) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819308721) (lf 9150666019036560490540) (lf 12819308721) (lf 12819308721)) (node (lf 123710025179297) (lf 5460866824533992112136) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1433739) (lf 3277119) (lf 1433739) (lf 1433739)) (node (lf 8486322024707295297670) (lf 1144050653250650123) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906513099) (lf 8412670160794827784246) (lf 15906513099) (lf 15906513099)) (node (lf 9076870068535266394310) (lf 7969714097152671875092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117108257235077) (lf 3457387) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228259887) (lf 6641602571436743295004) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 110621361578709332299202606) (lf 8781695132953935151192) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590831888008332066826) (lf 1026906483658555403) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503578662) (lf 8855491083462813499420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1103490769752735756) (lf 1794139) (lf 1794139)) (lf 2007269))) (node (node (node (lf 9739988966106397196292) (lf 3178773) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 125356405981236) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 972878683709308936) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957257) (lf 3162443) (lf 5435957257) (lf 5435957257)) (node (lf 15637717129) (lf 8486276976612030644248) (lf 15637717129) (lf 15637717129)) (node (lf 1062963874826322060) (lf 9372026953419035902006) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 136905372803303) (lf 891813891356016662) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10256524826167014998022) (lf 3375481) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452263) (lf 8264952078723155656732) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 8634103167064992415834) (lf 121510599237781) (lf 121510599237781)) (lf 9372026984762366017742)) (node (node (lf 1946329101) (lf 981879282806915079) (lf 1946329101) (lf 1946329101)) (node (lf 9076626847213796245654) (lf 9371756731943835041836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 1103500665894404116) (lf 999920078253867162) (lf 999920078253867162)) (lf 17114783927)))) (node (node (node (node (lf 1138821) (lf 69826438225983) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 954862086109429812) (lf 6375612447) (lf 6375612447)) (node (lf 12013887643) (lf 8265096202707324796972) (lf 12013887643) (lf 12013887643)) (node (lf 12913288357932668928030) (lf 1103486373450989606) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 9887652990688889487364) (lf 3244321) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10773348923200854310916) (lf 1117009263874179083) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543813) (lf 9371927873127721943092) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041039229124) (lf 8781316788803793485836) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 15772016811) (lf 126454038577176) (lf 15772016811) (lf 15772016811)) (node (lf 14966972619) (lf 126459138850916) (lf 14966972619) (lf 14966972619)) (node (lf 131407411765419) (lf 828759099599880230) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 48930482233353) (lf 702645114081869848) (lf 48930482233353) (lf 48930482233353)) (node (lf 1974449) (lf 136349911810076) (lf 1974449) (lf 1974449)) (node (lf 16577716423) (lf 9372063005305799114848) (lf 16577716423) (lf 16577716423)) (lf 132507057856721))) (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (node (lf 14966841503) (lf 1116991671687872523) (lf 14966841503) (lf 14966841503)) (node (lf 1564847) (lf 8855446056262632734764) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 134705745166440) (lf 1843297) (lf 1843297))) (node (node (lf 647179) (lf 3326251) (lf 647179) (lf 647179)) (node (lf 8412526040113556504708) (lf 1053967664244621323) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 9371999930721760002100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726957799) (lf 8560054939110678544396) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 83418980840614172431630340) (lf 3391845) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 130303739125901) (lf 8634085116382599184408) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206673) (lf 8634058127770183745620) (lf 15101206673) (lf 15101206673)) (node (lf 1941677) (lf 1071964475802632260) (lf 1941677) (lf 1941677))) (node (node (lf 101715631349897) (lf 774704906874748956) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557072917) (lf 9371927859933582409756) (lf 3557072917) (lf 3557072917)) (node (lf 1549304248486494232) (lf 1103489669972656136) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 2023669))) (node (node (node (lf 13221666949) (lf 3178765) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954585) (lf 14630838362) (lf 123705863954585) (lf 123705863954585)) (node (lf 104465954111648) (lf 7822239241346715402292) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890896033) (lf 7969660047360073564168) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (node (lf 15637733541) (lf 8412417942723020161048) (lf 15637733541) (lf 15637733541)) (node (lf 13624713357) (lf 9371900852629469298742) (lf 13624713357) (lf 13624713357)) (node (lf 9076870068535266164902) (lf 7453250299084138692628) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 8043555121041219354652) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 8855491114249139077204) (lf 1728659) (lf 1728659)) (lf 132507192090799)) (node (node (lf 120407060603027) (lf 1116978478555529244) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957911) (lf 9372026939125384740892) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 1103509461450686476) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 8523817079))) (node (node (node (lf 1188963496839159814) (lf 3293461) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 136351522422836) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 5534689831825006821388) (lf 15772475619) (lf 15772475619))) (node (node (lf 9731940489) (lf 3178833) (lf 9731940489) (lf 9731940489)) (node (lf 15637880969) (lf 98966247473176) (lf 15637880969) (lf 15637880969)) (node (lf 1695823) (lf 128657088397396) (lf 1695823) (lf 1695823)) (node (lf 16712016101) (lf 1044936278686892054) (lf 16712016101) (lf 16712016101))) (node (node (lf 100615582834835) (lf 3473785) (lf 100615582834835) (lf 100615582834835)) (node (lf 1369121227842879504) (lf 8855247889082935050268) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406036) (lf 8855473103149164445786) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9372026984762097385646)) (node (node (lf 86322065875085) (lf 1026915279751708683) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639157) (lf 8264961094718503436332) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 1103492969715548186) (lf 15101305051) (lf 15101305051)) (lf 2039929))))) (node (node (node (node (node (lf 286725) (lf 136904835801273) (lf 286725) (lf 286725)) (node (lf 121506840682637) (lf 1080958477629521964) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416639129) (lf 9371765739143089799212) (lf 12416639129) (lf 12416639129)) (node (lf 1843421) (lf 1103492970118201376) (lf 1843421) (lf 1843421))) (node (node (lf 106507) (lf 3277079) (lf 106507) (lf 106507)) (node (lf 12013854883) (lf 1008922871206674439) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021381) (lf 8486457135990288580660) (lf 55531042021381) (lf 55531042021381)) (node (lf 8634112179769926238370) (lf 6272559594774731063308) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879456905) (lf 3342673) (lf 11879456905) (lf 11879456905)) (node (lf 1044936280432230536) (lf 8486313005409049673752) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302214727) (lf 126458467762266) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 936849887898239002) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 8264961085922410414108) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564352199) (lf 9150666044325327929434) (lf 14564352199) (lf 14564352199)) (lf 62129856716849))) (node (node (node (lf 1335431) (lf 140204310388959) (lf 1335431) (lf 1335431)) (node (lf 6375596055) (lf 1008905281637974068) (lf 6375596055) (lf 6375596055)) (node (lf 104465551409306) (lf 9150539918246993887276) (lf 104465551409306) (lf 104465551409306)) (node (lf 17114603743) (lf 1103500667370799146) (lf 17114603743) (lf 17114603743))) (node (node (lf 11611021453) (lf 3309861) (lf 11611021453) (lf 11611021453)) (node (lf 99517413499043) (lf 1053962166686400523) (lf 99517413499043) (lf 99517413499043)) (node (lf 1468229558381068294) (lf 9150593965840568942644) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1892455) (lf 7010456379322219577356) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3211615) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 8043735262827291246616) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 128658296356966) (lf 1712209) (lf 1712209)) (node (lf 1062978719843958954) (lf 936849888703545382) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 119307280507029) (lf 10201686040) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405331) (lf 8486457122796149047324) (lf 3691405331) (lf 3691405331)) (node (lf 999917878626533526) (lf 9372026978707803340900) (lf 999917878626533526) (lf 999917878626533526)) (lf 1085498367919587504))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777233) (lf 12214919222) (lf 53328528777233) (lf 53328528777233)) (node (lf 17114325175) (lf 9150611975841031946284) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 1103509464806129726) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81605370723245044590002182) (lf 3326257) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144907794593103878) (lf 1080992560946429963) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772246211) (lf 123157516910646) (lf 15772246211) (lf 15772246211)) (node (lf 131407143526599) (lf 8560199054298754662412) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626131) (lf 3424615) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062946280693907620) (lf 9371972893730832941080) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 62129856897071) (lf 999913478834339920) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7969714099905612644488) (lf 10470088732) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098979476296319124) (lf 9371954881531346681884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950553) (lf 1103509461182251016) (lf 16711950553) (lf 16711950553)) (lf 2023635))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 10805813393) (lf 15301640199) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 8633895980591412068404) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 828750301493461000) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187857) (lf 3342661) (lf 1187857) (lf 1187857)) (node (lf 15637880999) (lf 9371648634557661675544) (lf 15637880999) (lf 15637880999)) (node (lf 14027366541) (lf 8412724203990356328502) (lf 14027366541) (lf 14027366541)) (node (lf 66528037642343) (lf 7969930269934786052116) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 8855211860285916020764) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 9372062998708729348180) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140203907735727)) (node (node (lf 1286173) (lf 810742494416699403) (lf 1286173) (lf 1286173)) (node (lf 135802102669463) (lf 8043591158634331406380) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350171) (lf 1103478675661520916) (lf 122610379350171) (lf 122610379350171)) (lf 7986798647)))) (node (node (node (node (lf 286731) (lf 9187586568371679461560) (lf 286731) (lf 286731)) (node (lf 990879889489084556) (lf 1116987273641295883) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622745) (lf 125355869110316) (lf 12416622745) (lf 12416622745)) (node (lf 1810589) (lf 1103478676735262756) (lf 1810589) (lf 1810589))) (node (node (lf 1155211) (lf 3162395) (lf 1155211) (lf 1155211)) (node (lf 8338730055520019054755) (lf 1026937269984591883) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565910645915652) (lf 9371900851529957670964) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603338648727339044) (lf 7231790286609372577804) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 14027202705) (lf 3473749) (lf 14027202705) (lf 14027202705)) (node (lf 90068884478223274941366282) (lf 9371756720948718764056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 139652607492186) (lf 7449731143) (lf 7449731143)) (node (lf 1630363545428901930) (lf 936849888300892192) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 48929945346069) (lf 3441023) (lf 48929945346069) (lf 48929945346069)) (node (lf 1450157) (lf 116558702215196) (lf 1450157) (lf 1450157)) (node (lf 14967054487) (lf 9150612004428334268512) (lf 14967054487) (lf 14967054487)) (lf 1657386792661942320))) (node (node (node (lf 1597579) (lf 140204243271870) (lf 1597579) (lf 1597579)) (node (lf 12819112095) (lf 1053941275965161479) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 8634058105779951190060) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 1103500667773452336) (lf 17114587355) (lf 17114587355))) (node (node (lf 11611119757) (lf 3260711) (lf 11611119757) (lf 11611119757)) (node (lf 15369347237) (lf 1117012562409111563) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 9150611980239078457396) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 8191048000041778364428) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 8855392002071987912728) (lf 3288703013) (lf 3288703013)) (node (lf 1513271052884099088) (lf 131957099724906) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1941739) (lf 1071957877524906022) (lf 1941739) (lf 1941739))) (node (node (lf 101715094462601) (lf 1008889888475185176) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170899) (lf 9371900838335818137628) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568218308758) (lf 9372026982006338224234) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 974947))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 10625756950164884652048) (lf 1053942375476805643) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 17114325175) (lf 8855491092258906521644) (lf 17114325175) (lf 17114325175)) (node (lf 123710025212113) (lf 1103512763877933126) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 12282355879) (lf 1144042956669141003) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 131953610063926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 135805726941351) (lf 7969669061156398088212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 99516339658901) (lf 3359083) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 9150666008041444212760) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 9371954912317672259668) (lf 6107586579) (lf 6107586579)) (node (lf 69826438291503) (lf 1071975470918910040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7969822190145161560200) (lf 981870486713761803) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307680295) (lf 9371972895929856196636) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622493337) (lf 1103473177566429196) (lf 123709622493337) (lf 123709622493337)) (lf 1728691))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 15100813465) (lf 15436144742) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 116560312827956) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 882806691161735176) (lf 7181475939) (lf 7181475939))) (node (node (lf 5435957261) (lf 3260743) (lf 5435957261) (lf 5435957261)) (node (lf 15637815461) (lf 7822194189957278826520) (lf 15637815461) (lf 15637815461)) (node (lf 15906414733) (lf 9371981917422762115126) (lf 15906414733) (lf 15906414733)) (node (lf 132506789404901) (lf 828753600967917590) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 30238247673875) (lf 3424627) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 98966515908636) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 9150593986731289870426) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 140203773485263)) (node (node (lf 15944730714125) (lf 954857684640038919) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 8633886968994110799916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1103490770289606676) (lf 122610245001371) (lf 122610245001371)) (lf 16712130743)))) (node (node (node (node (lf 548899) (lf 1941725) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 12080701492) (lf 2214846491) (lf 2214846491)) (node (lf 12819259563) (lf 136350985551916) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701855) (lf 1103512761596231716) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155085) (lf 3326235) (lf 1155085) (lf 1155085)) (node (lf 55528894341157) (lf 1080980467862077524) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8634058110177997701172) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 7969660049559096819724) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812111379) (lf 3277145) (lf 1812111379) (lf 1812111379)) (node (lf 11611234467) (lf 116558433779736) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 131956428636256) (lf 14966989007) (lf 14966989007)) (node (lf 130307900137643) (lf 828753601907441700) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 18143619751945) (lf 1105931) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686381) (lf 126454307012636) (lf 16174686381) (lf 16174686381)) (node (lf 14967005383) (lf 9150639026026098540640) (lf 14967005383) (lf 14967005383)) (lf 132507192074449))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966579355) (lf 1080962874132037643) (lf 14966579355) (lf 14966579355)) (node (lf 11732696719070564040734) (lf 8412724198492798189612) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114587343) (lf 134704134553680) (lf 17114587343) (lf 17114587343))) (node (node (lf 385041) (lf 3195179) (lf 385041) (lf 385041)) (node (lf 99517413499013) (lf 1080987063388209163) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175256455500754599946) (lf 9371981916323250487348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214755541699262988326) (lf 828753600296828940) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292621) (lf 8634058094784834912280) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948559) (lf 139654083887216) (lf 16174948559) (lf 16174948559)) (node (lf 16175177901) (lf 972878686393663536) (lf 16175177901) (lf 16175177901))) (node (node (lf 119307817394325) (lf 1116976279532273688) (lf 119307817394325) (lf 119307817394325)) (node (lf 1466531) (lf 8634058096983858167836) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 1103478674856214536) (lf 66526426865689) (lf 66526426865689)) (lf 811059))) (node (node (node (lf 11074117765) (lf 3260681) (lf 11074117765) (lf 11074117765)) (node (lf 10805829789) (lf 1144014369366392843) (lf 10805829789) (lf 10805829789)) (node (lf 12819308705) (lf 9372026947921477763116) (lf 12819308705) (lf 12819308705)) (node (lf 123710025113761) (lf 5682227753418909384712) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695883) (lf 3309887) (lf 1695883) (lf 1695883)) (node (lf 11879637157) (lf 85772107743256) (lf 11879637157) (lf 11879637157)) (node (lf 14027415693) (lf 8634031089679745056822) (lf 14027415693) (lf 14027415693)) (node (lf 9076870068535266394278) (lf 7969732111551181389844) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136316053) (lf 3506539) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 6715389547731715719196) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 9371972926716181774420) (lf 14295916691) (lf 14295916691)) (lf 132507192090855)) (node (node (lf 10404368998033136959498) (lf 1053928083772227612) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512784544503578646) (lf 9150638988642703196188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 1103492968776024076) (lf 52232909905995) (lf 52232909905995)) (lf 2007253))) (node (node (node (lf 9739988966106397196292) (lf 3195157) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2617548835) (lf 16107233392) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 126455917625396) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 999900281473581064) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288604689) (lf 3195211) (lf 3288604689) (lf 3288604689)) (node (lf 12416589961) (lf 8633850929201975492632) (lf 12416589961) (lf 12416589961)) (node (lf 1062970472298791052) (lf 123159530176596) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175145191) (lf 936849887629803542) (lf 16175145191) (lf 16175145191))) (node (node (lf 10256632912558071889926) (lf 3408249) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16040583343) (lf 8412526031313100505116) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 8855464095949909688410) (lf 119311307415701) (lf 119311307415701)) (lf 9372026984762366017710)) (node (node (lf 88521223397525) (lf 981879285827190828) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 1103512760522489876) (lf 999920078253801626) (lf 999920078253801626)) (lf 2023655)))) (node (node (node (node (lf 1204357) (lf 1720444884563640414) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 954862082686615563) (lf 2080595991) (lf 2080595991)) (node (lf 12752142506) (lf 8412670155297269645356) (lf 12752142506) (lf 12752142506)) (node (lf 12913288357382577569822) (lf 1103489671985922086) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 9887652997286160605194) (lf 3277089) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 10773348927598900822020) (lf 1144030862041055243) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276495052932) (lf 8412724202890844700724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041039229092) (lf 6125012663782550487052) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12013707411) (lf 3440987) (lf 12013707411) (lf 12013707411)) (node (lf 15771984035) (lf 128653061865496) (lf 15771984035) (lf 15771984035)) (node (lf 16040714443) (lf 128658162139236) (lf 16040714443) (lf 16040714443)) (node (lf 129207851638955) (lf 855785095410728998) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10330573015638421454868) (lf 774702707851493400) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16174686353) (lf 139648446742556) (lf 16174686353) (lf 16174686353)) (node (lf 14966907031) (lf 8855473108646722584676) (lf 14966907031) (lf 14966907031)) (lf 132507057856689))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 1144013269854748679) (lf 1318945) (lf 1318945)) (node (lf 1564831) (lf 9150593961442522431532) (lf 1564831) (lf 1564831)) (node (lf 53332690018385) (lf 134706147819630) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385031) (lf 3178801) (lf 385031) (lf 385031)) (node (lf 1368103) (lf 1080989262411497483) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 9150666023434607001652) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 828759097855049740) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83418980840616371454885892) (lf 3424613) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318390243469) (lf 8855446045267516456984) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948497) (lf 8855419056655101018196) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 936857586492899398) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394313) (lf 774704900767711243) (lf 119307817394313) (lf 119307817394313)) (node (lf 1387137825643986964) (lf 8412724189696705167388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1549304248956297240) (lf 1103490769484300296) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 2007267))) (node (node (node (lf 13221798021) (lf 3195149) (lf 13221798021) (lf 13221798021)) (node (lf 15100813471) (lf 15033171975) (lf 15100813471) (lf 15100813471)) (node (lf 12752191664) (lf 8043600170231632674868) (lf 12752191664) (lf 12752191664)) (node (lf 123709622460577) (lf 6493929528659879837704) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (node (lf 12416589991) (lf 8486204919017992585240) (lf 12416589991) (lf 12416589991)) (node (lf 14832722061) (lf 8412697182392592056374) (lf 14832722061) (lf 14832722061)) (node (lf 9076870067985174806694) (lf 936849887495585812) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283269) (lf 3342703) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243495) (lf 8264916049926136627228) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 9150639019429028773972) (lf 14698569923) (lf 14698569923)) (lf 140203907735783)) (node (node (lf 14698127515) (lf 1116978477548142603) (lf 14698127515) (lf 14698127515)) (node (lf 105015777091751) (lf 9372062967922403770396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 1103512759985618956) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 8121147495))) (node (node (node (lf 9731907717) (lf 3326229) (lf 9731907717) (lf 9731907717)) (node (lf 11476967587) (lf 16644137080) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 139650057355316) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 5682263784414951669772) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715085) (lf 3211601) (lf 10805715085) (lf 10805715085)) (node (lf 828759099600830600) (lf 7822230218754297856024) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 131955623329876) (lf 5436465227) (lf 5436465227)) (node (lf 16712081641) (lf 828750302701420570) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268893331) (lf 3506553) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126800) (lf 9150395794262824747036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 9150621008329054142554) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9372022478413690945710)) (node (node (lf 121506572230805) (lf 1035922481624170540) (lf 121506572230805) (lf 121506572230805)) (node (lf 101717107974297) (lf 8412535047308448284716) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853205) (lf 1103472079396962336) (lf 14832853205) (lf 14832853205)) (lf 1693419988264484952))))) (node (node (node (node (node (lf 548869) (lf 1121531563521933528) (lf 548869) (lf 548869)) (node (lf 121506572181645) (lf 1080958476085461003) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515701) (lf 116559775957036) (lf 1515701) (lf 1515701)) (node (lf 15101304989) (lf 1103496268653133856) (lf 15101304989) (lf 15101304989))) (node (node (lf 221195) (lf 3293463) (lf 221195) (lf 221195)) (node (lf 15235080355) (lf 1008922873824018516) (lf 15235080355) (lf 15235080355)) (node (lf 1459212463387459588) (lf 8634031088580233429044) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069))) (node (node (lf 14026940553) (lf 3375445) (lf 14026940553) (lf 14026940553)) (node (lf 1044936280432214152) (lf 8633886957998994522136) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6375989323) (lf 128657491050586) (lf 6375989323) (lf 6375989323)) (node (lf 58830516477995) (lf 828753601639006240) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 1450159) (lf 8633895967397272535068) (lf 1450159) (lf 1450159)) (node (lf 14564352151) (lf 9372026973210245202010) (lf 14564352151) (lf 14564352151)) (lf 62129454063665))) (node (node (node (lf 1597575) (lf 140204310388927) (lf 1597575) (lf 1597575)) (node (lf 6375858207) (lf 1008905279020367883) (lf 6375858207) (lf 6375858207)) (node (lf 434221) (lf 9371900847131911159852) (lf 434221) (lf 434221)) (node (lf 15101321375) (lf 134702523875376) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049477) (lf 3162407) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436579) (lf 1080983766396960858) (lf 125906229436579) (lf 125906229436579)) (node (lf 1468229558850871302) (lf 9371954894725486215220) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 61029942616135) (lf 7231817308207136849932) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013756563) (lf 3244383) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131661) (lf 8412670144302153367576) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 131956831289446) (lf 62128917192783) (lf 62128917192783)) (node (lf 1071985919098699946) (lf 972878685722574886) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 88520954929289) (lf 954846692946640920) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282405043) (lf 8634031075386093895708) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621060246) (lf 9372063007504822370404) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1085498367919390896))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 53328528744465) (lf 12214255627) (lf 53328528744465) (lf 53328528744465)) (node (lf 17114325167) (lf 9371972904725949218860) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738332016672) (lf 1103492972534120516) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187979) (lf 3391797) (lf 1187979) (lf 1187979)) (node (lf 10847144912192639614982) (lf 1117021359509012586) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772377291) (lf 125356540198966) (lf 15772377291) (lf 15772377291)) (node (lf 131407143526567) (lf 8781650055176219508748) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108525670547) (lf 3457383) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062946280693907596) (lf 8855473066865280729112) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933443) (lf 8634085149367948017748) (lf 5704933443) (lf 5704933443)) (node (lf 69826438324327) (lf 1071971072872398928) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7969822190145161576596) (lf 10470121500) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1098977826827436180) (lf 8634103132980131954716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272217) (lf 1103512759717183496) (lf 15101272217) (lf 15101272217)) (lf 2023603))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 123705863938193) (lf 15301927012) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 8855256909476329340980) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 7969714090555602108424) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1140957193) (lf 3162439) (lf 1140957193) (lf 1140957193)) (node (lf 15637733513) (lf 6641602569237720039448) (lf 15637733513) (lf 15637733513)) (node (lf 14832771213) (lf 8486529194683838267446) (lf 14832771213) (lf 14832771213)) (node (lf 66528037642341) (lf 8560262109091584475156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 9150359765465805717532) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 8412724223781565628506) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 140203773485287)) (node (node (lf 18143888236565) (lf 11543830572) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841239) (lf 8264952087519248678956) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733373595) (lf 134702523645972) (lf 121510733373595) (lf 121510733373595)) (lf 17114800375)))) (node (node (node (node (lf 548875) (lf 1121530463204868280) (lf 548875) (lf 548875)) (node (lf 990878240020267148) (lf 1116987274916986924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1515673) (lf 126455380754476) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 1103490771363348516) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3195163) (lf 1269899) (lf 1269899)) (node (lf 1351717) (lf 1035944471588290644) (lf 1351717) (lf 1351717)) (node (lf 1459221260487139332) (lf 8265123228703135580212) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1603336999258325028) (lf 7305577262904345001996) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7674638256168252833928) (lf 3490133) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10994736874783047434250) (lf 100065759117336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 125359358771296) (lf 7449862223) (lf 7449862223)) (node (lf 1630361895557480490) (lf 972878685319921696) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 18143619768329) (lf 3473791) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879686289) (lf 119857237147676) (lf 11879686289) (lf 11879686289)) (node (lf 16577667271) (lf 9371972933313251541088) (lf 16577667271) (lf 16577667271)) (lf 1657386792259289136))) (node (node (node (lf 1335443) (lf 140204243140798) (lf 1335443) (lf 1335443)) (node (lf 14966595743) (lf 1053941275965161483) (lf 14966595743) (lf 14966595743)) (node (lf 69823216672815) (lf 8855419034664868462636) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070879) (lf 1103509463866605616) (lf 14967070879) (lf 14967070879))) (node (node (lf 6346382602072256233604) (lf 3309863) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148056197) (lf 1144034160575987723) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 9371972909123995729972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 8559982881516640485388) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055082509) (lf 9150539907251877609496) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 136355146301546) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906726061) (lf 7453367404769078444074) (lf 15906726061) (lf 15906726061))) (node (node (lf 119307280507017) (lf 1008889885857349643) (lf 119307280507017) (lf 119307280507017)) (node (lf 1499315) (lf 8265123215508996046876) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 9372063010803357253738) (lf 1777753) (lf 1777753)) (lf 974931))) (node (node (node (lf 11074084997) (lf 3178761) (lf 11074084997) (lf 11074084997)) (node (lf 10625756950164884619280) (lf 1080963975187660854) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17114325167) (lf 9150638997438796218412) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 1103512764146368586) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695889) (lf 3522871) (lf 1695889) (lf 1695889)) (node (lf 15503581351) (lf 1117024657037197323) (lf 15503581351) (lf 15503581351)) (node (lf 14027415749) (lf 136351656640566) (lf 14027415749) (lf 14027415749)) (node (lf 131407143297191) (lf 828747003763834900) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108525703317) (lf 3391851) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 9372026936926361485336) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 8634103163766457532500) (lf 1745107) (lf 1745107)) (node (lf 110620845065368920025317422) (lf 1071984267011932264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 1008892084880637963) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 8634112140179386712092) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930329) (lf 134702523580428) (lf 136904298930329) (lf 136904298930329)) (lf 1108019663920054450))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 15100813457) (lf 15435874315) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 119858847760436) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 891813890416492552) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214731785) (lf 3293511) (lf 2214731785) (lf 2214731785)) (node (lf 12416491657) (lf 8264916047727113371672) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472298791108) (lf 9150639002936354357302) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 136904835916005) (lf 7453250300183650320406) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 30238650343447) (lf 3506547) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 7822230220953321111580) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 9371954915616207143002) (lf 119311307530437) (lf 119311307530437)) (lf 140203773485231)) (node (node (lf 1946378261) (lf 954857688062918700) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925158) (lf 8855247897879028072492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1103492969312894996) (lf 120410684874907) (lf 120410684874907)) (lf 17114783975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16376496348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 12080021515) (lf 2214846487) (lf 2214846487)) (node (lf 12819259547) (lf 139649520484396) (lf 12819259547) (lf 12819259547)) (node (lf 69825364451407) (lf 1103478676869480486) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 80999653353768227677749252) (lf 3178785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528357404677) (lf 1080980466318344203) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369674949) (lf 8855419039062914973748) (lf 15369674949) (lf 15369674949)) (node (lf 130307766132901) (lf 8191020978444014092300) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1812127763) (lf 3342681) (lf 1812127763) (lf 1812127763)) (node (lf 15772000427) (lf 123155503644696) (lf 15772000427) (lf 15772000427)) (node (lf 16040730831) (lf 136354475212896) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962059) (lf 1044936279626416164) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 48930482233365) (lf 702645113813434392) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030833297) (lf 128653330300956) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967005335) (lf 9371999954911015813216) (lf 14967005335) (lf 14967005335)) (lf 132507192074417))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 12819095703) (lf 1080962875944468532) (lf 12819095703) (lf 12819095703)) (node (lf 11732696719070564040734) (lf 8486511174787770613804) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114587295) (lf 134704671424600) (lf 17114587295) (lf 17114587295))) (node (node (lf 647185) (lf 3244331) (lf 647185) (lf 647185)) (node (lf 125905692565637) (lf 1117015861950873696) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 8855491096656953032756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407277777123) (lf 7453232280287582666764) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304007577771) (lf 8412724187497681911832) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353743) (lf 139654620758136) (lf 132506252353743) (lf 132506252353743)) (node (lf 1941733) (lf 972881985465417790) (lf 1941733) (lf 1941733))) (node (node (lf 119307280490633) (lf 1116976278524854283) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466515) (lf 8855419025868775440412) (lf 1466515) (lf 1466515)) (node (lf 66526963769369) (lf 134702523547656) (lf 66526963769369) (lf 66526963769369)) (lf 679987))) (node (node (node (lf 13221601413) (lf 3293449) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 14228185172) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819243169) (lf 9372062976718496792620) (lf 12819243169) (lf 12819243169)) (node (lf 123709890961617) (lf 6493920521460625080328) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1302663) (lf 3326271) (lf 1302663) (lf 1302663)) (node (lf 12416508069) (lf 7822122132363240767512) (lf 12416508069) (lf 12416508069)) (node (lf 14832722117) (lf 8855392018564662329398) (lf 14832722117) (lf 14832722117)) (node (lf 8781695141208057757862) (lf 828753600833699860) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 99516339626117) (lf 3260783) (lf 99516339626117) (lf 99516339626117)) (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 8634112170965712289876) (lf 1794259) (lf 1794259)) (lf 140203907735787)) (node (node (lf 10671595675) (lf 1053928081825431563) (lf 10671595675) (lf 10671595675)) (node (lf 11437512780695877238806) (lf 9371999917527620468764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1103500665357533196) (lf 52232909840411) (lf 52232909840411)) (lf 2007221))) (node (node (node (lf 1188959098322862084) (lf 3227925) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2885984291) (lf 16107266160) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 128654940913716) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1044936277747367944) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436088337) (lf 3244363) (lf 5436088337) (lf 5436088337)) (node (lf 15637881009) (lf 8855211858086892765208) (lf 15637881009) (lf 15637881009)) (node (lf 1062970471896088716) (lf 125358553464916) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16712016103) (lf 972878684648833046) (lf 16712016103) (lf 16712016103))) (node (node (lf 10256632915856673923078) (lf 3424633) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8781505959783715651750) (lf 8486313007608072929308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 9150612001129799385178) (lf 121510330671253) (lf 121510330671253)) (lf 8855513644349823500462)) (node (node (lf 88521223397517) (lf 981879282806915083) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 134702523662358) (lf 990912328639266970) (lf 990912328639266970)) (lf 16577781943)))) (node (node (node (node (lf 1335429) (lf 1720444884563640382) (lf 1335429) (lf 1335429)) (node (lf 4228112411) (lf 954862086377865268) (lf 4228112411) (lf 4228112411)) (node (lf 12752142490) (lf 8486457131592242069548) (lf 12752142490) (lf 12752142490)) (node (lf 15101321435) (lf 1103490771497566246) (lf 15101321435) (lf 15101321435))) (node (node (lf 9731940485) (lf 3326241) (lf 9731940485) (lf 9731940485)) (node (lf 11611185315) (lf 1008926169741606923) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 8486511179185817124916) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 6272586616372495335436) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161191059) (lf 3473755) (lf 14161191059) (lf 14161191059)) (node (lf 8633859947400709554314) (lf 131951596797976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 131956697071716) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458690250) (lf 882806693175001126) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 88520954929301) (lf 810731504870522904) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686353) (lf 8043735265026314502172) (lf 16174686353) (lf 16174686353)) (node (lf 16577716375) (lf 9150639028225121796196) (lf 16577716375) (lf 16577716375)) (lf 132507057660081))) (node (node (node (lf 4630585349) (lf 3260675) (lf 4630585349) (lf 4630585349)) (node (lf 53328528793629) (lf 1144013270459334708) (lf 53328528793629) (lf 53328528793629)) (node (lf 2089151) (lf 9371954890327439704108) (lf 2089151) (lf 2089151)) (node (lf 53332690018337) (lf 1103489673596534846) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 385055) (lf 3211569) (lf 385055) (lf 385055)) (node (lf 56628540137507) (lf 1117018059967332363) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698537163) (lf 9372026952319524274228) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777063) (lf 909828289194442764) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (node (lf 130304007577741) (lf 9371954879332323426328) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 9150566961834990714964) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929895) (lf 972886383511928902) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 119309428072601) (lf 810733698323546119) (lf 119309428072601) (lf 119309428072601)) (node (lf 99517816152213) (lf 8634085118581622439964) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 1103492968507588616) (lf 15101272277) (lf 15101272277)) (lf 2007251))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 88521223381137) (lf 15033491552) (lf 88521223381137) (lf 88521223381137)) (node (lf 12752191648) (lf 8264961099116549947444) (lf 12752191648) (lf 12752191648)) (node (lf 1013431976714764496) (lf 828744803935240200) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1695903) (lf 3227973) (lf 1695903) (lf 1695903)) (node (lf 11879637129) (lf 8633778871607937433624) (lf 11879637129) (lf 11879637129)) (node (lf 15906463885) (lf 8634058111277509328950) (lf 15906463885) (lf 15906463885)) (node (lf 1908841) (lf 972878684514615316) (lf 1908841) (lf 1908841))) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 8412490002516081475612) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 9371999948313946046548) (lf 14698569875) (lf 14698569875)) (lf 132507192058063)) (node (node (lf 14698143899) (lf 1144000075715018759) (lf 14698143899) (lf 14698143899)) (node (lf 105015777091735) (lf 6715425585324827770924) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 1103469879568367636) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 8121147447))) (node (node (node (lf 10268844169) (lf 3162391) (lf 10268844169) (lf 10268844169)) (node (lf 12013838499) (lf 17046757502) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8043735278220454035508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 5903624713299868942348) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456909) (lf 3244369) (lf 11879456909) (lf 11879456909)) (node (lf 1044936280432230564) (lf 8043591147639215128600) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465223) (lf 136353669906516) (lf 5436465223) (lf 5436465223)) (node (lf 1117024664621465828) (lf 828753601236353050) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10671562903) (lf 3539321) (lf 10671562903) (lf 10671562903)) (node (lf 1369155862660497424) (lf 9371756723147742019612) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002017000365523092) (lf 8855491117547673960538) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1974385)) (node (node (lf 121506572230797) (lf 1053936877918584839) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515703) (lf 8486322023603420708908) (lf 1515703) (lf 1515703)) (node (lf 1810651) (lf 1103473178908606496) (lf 1810651) (lf 1810651)) (lf 206716307161192))))))
set_option maxRecDepth 524288 in
private def p41013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a6078850520ed439e27e806120dd4396078850b0d5641da871c8fb0a59438629e80e290e321c406250df903610da86ec0c510ce26044278076a1b701840c78172a1b319047c550d790a623fa83bc06120ed435642184a6a1a7219c0625035873611824c2d035058925ae4c2896b0f71432e03090caa1a3214c46050cf81de4336030807aa19700f403950c9831e03bc1a888aea18f018482c50c580c200fc03a50438c8214c2457c06120da24ac45782c300220014821506d80c2215c443906ca0bf417c16450c380c2063c0bb48d392b2234a860c0c52097412c12750bfa0c22242827c017018a413c41c48b9925622e285ec3690ef9237e4b888de91e32364478507da0fa0312434c86901894146062905103a13e2e06285311f16219a85dc3690f4542e68488248a16f0184073809700ea42d6429885ea167045c0b8430b81120c2a858d061113542be48288d910c9422604680ff067a422241bc83712092b7e56f8b07190e04c45bc4adf95be04bc0998ba695bf2cac09a8adea15b15142da8848a1573f7432450a98fb61ffa853c98b1237261448d497792f225da437c86f018924264c28908a14b1bd43d550a385aa0fba850c26908c1427e3718f70a13b118c814c0fd2051261e4c48987203921d643a898310a1426e28b80e2a133148c31c48a781f6229a84bc06b046e0f7c0c248b3930222ca84ac0c520be40ca849c9711155424644d885392e2214a847c18f0491220e03180c510d620f641e888302f1423645a906706f921764c1885ca05f40bc1be508b9eba24e2844c055015d41c6044806504f241c41869087915242164c188b4a0bf417c455508384d2118a840c06520e141fe10a81e9018a026483ec8671302216a83dc0eb065e0df2453c08d009602ba422c7411891210e4788837818a211443844a3914e22bc41b8843109e23bc251507990d6031283bc0c510ce21ac41b883d109e23ac251c4a300ed41d64b888eaa0e722bc49588eea0e309e4162506f88d612a27e0c04d1f8141b6039800302e141ae04b837b20d32174833c983117d419604990638a22038a82ed05d018941864b88882a0bf25c4435505d90da3ef40b848c39086230a251c007094540a60468201205121fe4c0887ea093018c824505b80c600f4077818f20b301cc816c0c5205a213a449c959112540fe81f88a6a0af08740b850559302229a447c983111d239e4c088e6a0a70314435883d11d61282828c88f209f260c434504d912e092a825d02d112d412608b9047818a21ac41e888302e5411608c8184910b22144ac88aca08705c4039904190fe40fe4c0884ea07b260c43a503b8096069c0404fad81263eb281cc843115d40de4c5894f930a253a81ac8af018a210c437503384f20b0a818c37b205f031445e902d9302219a815c2ed08c540a602980ae92cb263c3c58847908e2592813c0fb010140963ed881f1ebf3d7c3fe502385623f3a7b1c7db1ec5233e3ae882c9097212c46742878faa17044054285850a0a1c3e74fe98c1a3fa2424c567121e2004424897c909b21344c3424384861922810c18107e5407e05184f8a03b1f6c410501b92ea231e4c288c6a0331f5c80c484d909a25cc4005019874e0f1280bc7ed0fa2100c40550158fa21bf44044ff58fa23fd2809c7db100140461408034a01f242c2b3500d8fc62082465c9891195402e4848985126140263ea854f0b86182c0a7857aa00f16c44005005895611fa801c7d5075205541e250018bfe205a4b6c96d0f71242e4bc890a9fff1f9c4164ffd8252049c3e74ffb8c520e7a445c84911153fe64838919931224627fbc919131225ca7fac6f3100d3fce13486669fe3176c3dc891d12f225b27f7c41f08420ed418f439f873e0e2c0714fed8f22205a7f5c28b06de0c7a7f4c265014608327f3c7bd1ee53f961b5831e9fc715142a68487002e236c4c088349fc31cb42ff84c709dd3f7e3228fdd92ee25e44994fdb883e108c048827d06da0c7a7ecc43f083d3f5e2ce859502553f563028271045a11727e9c3bf023a057a7e8c0930a3211d42664fcf8fae101c1e14fcd833e04640af4fcb86fa3f26453898111793f1e06580cf0c721fc42d44fc5819e037c1384fb19f6216a27e1c06f0fea12ba7e0c069020606cc0404fbf91da3ef64ac88849f7701bc28c8fb9895e3ede35c86c10f9d3ed61d483c29f6702442114fb1845e1fc431c4faf81aa036c01a428184fe0a043e74fad8a3613327d5c805037e17427d4c52301c53e9e30284f49f4b1f0c3e485a6901b1fa44064fa389fa14ba7d0c1030456069c1384f9f820601a40de80809f3b06d42e849239302248a7cdc19f1f3304640b04f978c0a13e27cac73b102d203e3e8880e9f2719547c8c5150a813e3e2958f8d91ce3e2e4c088fa8b57050415280348b4b16ac3e285a49f13196c40b4f878c9a205a7c2c5a70b4a1fd47c1c5131f0301bc23684ae9eff144c2a04f7d845e195428a86389ef701a428984ae9ef301a40838080854f0ae415380349eef1f7c2db88009eeb1efc7b9c60d102d3dc63ff868d1edf25d449dc98512753db63df873b1ed7181440b4f698f9a1f14118823307e13d9e3678f549ecb1f6c36c86dd0dbe1cf47b1c7ff1ec3207c7afc9731ebb26244c34f5b8252078a7acc7df10013d5e2a9855500693d56141836b05a5) (ReplayFast.packedGroup 6 0x44528dfc7331ee546f611d8fa8a377041404051b982c205a408e83c2a36f1dec3bc91b58cf61c928d9c6430a5546c623384a0a35f1d64071514b846e01ac8a551ad8d4a12ba8d5c24b013246a642e8898a34f450424e51a5858a005425451978a46465a1f5c3eb07ce1f3a8d1c3510d521e0c3a74fa986ea3ea28d0c6750e49467e241829ca33b21dc42f519b910a0b228ccc7290e494246848824aa32f20a48c24ec39d861aac7625195909e464e43f9168a323190c125518f82e63ef441f50e5a31a03f4872518d8f36205a8aad155109d462e00384a0a3131f4440b50b18c7e092c85881729f970d4435487831f960b128c3c9372099438e49b90e2a30b0dd43bd5183828a0a8401a51818ac604e28bfc92b0ea145f613c88b3061d45ee8b990cc86830d0440b517985020aea8bbc85300ed45d62908f80a22303c48885173909e21fc0b9517189da205a8b7c699060945b60278080a2d704640c25169843a045c0b951678cd63dc28b2c52101c542361a7908d0619458e47d852aa2c33ef40b9515f8e5a205a8aec21d02e5456e34c849ca2b321fc82b515790a643328aac87f12d9454e236849ca2a3042c138514fa08201d28a0c47308e21f3a892c221126d446603a904120ad44463c285030a5943c63f88625105543be0758043065e41aa874c8ad1f7a05e2872d1410a810fd63fc83ee87db0fb43e383f4a1b70b24839d0730951434e08b8178818b03e4062407b80c201ea835c08520d543260429110930b01944c2505f80ca417a83fc0e920fd3f8e2a58fe29f7301bc7dc50b7809a0202838c0f9221941be04590e8a0b70d4487248438a0a210a251c06709453eee10b905a8b5711d47dd415182a216aa21bc065086d410e079852a9fab14048214fb386a60dfa4c4c35d21e1260e283906e9303021485b49798c1a3f524b8c08f1f6525be037911892db085c86d4969842e43224b3c08521dd25761ab907080ef018403b407980c201e203ac06100e9074604381d085870194161409b810a026a186c0890619074e04381d283ab021c0ea44a580ce129204bc085012d12de04584b68943019c25044a980ce12a2253c067094d0b1e03282c68597019416542c980ca0b220bcc06302f105ce031817282eb018c0ba417780c605da0b8c06302e112d604584b48973022c25c4099810a026204ec08501390c3e044830e8977022c25d495b835244924acc97912d925164bc8944919b25e4466493d92f224f241dc9711075244e4b88912914725c4451487792e221da49bc98121a520d64c0883491e726044794935926e24d2490c9371241243e49b890e92a7259c4a9494792ce251a49fc967127d21064c48840929b26244a649439312250a46cc8d912b9252e46c894a925b2364496491791b2245a482c8d91209239646c88e4925724ac4ad494992562522452c92b114924a64ac8928922b256448a489d92b2227241cc983107123764c188dc9143260c45047b992de1ee2420c9690f71005e4208016907f20fc00b483b9076005a41cc839002d20d641a801680e703bc0308072a20301948805057822e018c82b5145842a4512143c7eb050d3fae0488fea9fcb02447f2480d8fa220327e9c0591fa53dfe0838f7e9f27042c7c9469d8fa61a721e3c7d7078d3d9e0368f6685a701b4169431f81220c7a403c7d1100d15ee3ea857a895f01bc257418580d60612057c08d015d1a6e3e9869a8d471f4c351469f8fa61a7a350c7d30d4116063ea85808afb1f542be45798faa15e22bfc7d50afd0f163eb83c487931f5c1e443c38fae0f0a404c7d11011202e3e8880a9eb7023c7ad41e3811e078a7fac7e91fe93ed63eb8fb4a29b01447cf4f5580da3d528a5c3752135452639b8816a07703f4035903aa28f066c12550b980d608ac0d4818480e742e40395045845601ac0cf9044a28b021c08a81e703a101ee321807aa2871a0401a514189d23e2289fc06b0456069c0c2506786a603d41bd48b5a0ce22d241ec087043e045c032835d04f20f4441e513d8e7613ba859c21f00ca0f44859504b830e409e0258069204d03160628641209544ee0118031095d44e63ca91378cba150289ac22f0ca609c241ec30f107a22da899c10b0a8144c683088d0a25f18e4896c5570bed40ce397834691ab24ac46a443786ba087c8198437115722ac4b888d091f3236447c488d93022232895c08501d60cbc0218096a253023c11a9114a24f00c400e849ca24b01b411583e10309448e11580e29ef301447bc512186de1df2162c0650589447e081808180d20202062c0f90a02031288ec069223921b643680c4a23b171c040511b80ca0f4482f5119821a445e28980e2a22b0434889c51501c5444683e809aa21f0e1c071487992b221e2886c7850a59442e32985a8a2130224441510791ce213a421c0610116210c8735105911e23a2881d0b1049d417e82f80c4a2030d5c81950ff821a43ea87ec8e911eb260c47a50fb81220d8c071486780c203144338981109e01dc0028984a1f30e5c07148eb821209c2435c0c510ce21ac4c08971109e23ac03a8007094143d6062886710d626044b8884f11d643d425044cd8126133287bc06d06ca038a03dc07b2122093a878c21f010e43c287ac00700ed43ce1e888aea1e3045c1e88882a1df00e404d50ed8c76186a875c853116d)) (q (ReplayFast.packedGroup 6 0x40529cdc7e910114e662e292c6a72f09b40e353958a9e18943f885a6a72709b423153919eba207a9c3c09301224684046802d00361cb49c3497f8e5225fa9c7c60d09e94e361cd87aaa7171c9439387290ef53b3e7688ecf03d23a229c4c7290e454e1e24e84f6a45f02340488395245d4e16207840702bd287e046808f143d4e0e30185bf25354e06336868c943f181c134820c93971f7c85649c38b6626a62a285669343024c04785fd2701266e4cd89c3134204d44d449c3826204bc50f499b9336270c09989caa70315442fb537f902a08329bec60f0bb54dee35b87cea45f1cd41a351cf8a0a48ba425c091011a212a4bfc0930122473a425c38d068d0f563ef83d51002212c4bf53798c4a19829bbc54109e94dd630885daa25b024c047912ca60b00e4982537384c2117a9b8c95913194dbe144828b0f9d4db63e7828b08454dae4988648a6d302241a7886ea6cf14249b2c46b0d5e12a29b1c6af094d4d8626685ff02d14d7e0458507126d4d761ae822720f14d6e0c98176a6b318f430d53578fc2207a9aac10926a708b4071535182124d3e11780e2a69b1b9c693534b8dca1b8c68f4987930e25ca9a4c5450bb51a463738691268f3dbc3ff533380d64cca93ac55724e948f62a7923ca68b19b43475343a61e038c0478422a683492c385533f8f164cf6423897aa67725d44848566a67311ac2829337a42a128299ace95032639ea999c06f0b494cc608580fd1d254cbe27f932da456129a995c32306154ca6382908ca64f00e404c53258bae12d2991c05902c94c8642e8098a63f1b3c169531d8e0a12da98dc8932633218404c53178a121c141ad80ed0132216c45988f3096e00541875315a1ae14b2989c63b0a554c46382830ea303011c8c0530f81220db4071530d9fa24c2e3968720a613158c2dc48758ac621d403a53078226045c73e487590ea04e2982c07510a221744b35303807601d2823c063208d43ae875830aa603017401a52ff8cfa1fdc3e752fd819e03344148778a5f70e4c39d80a5068d22d61a7837b116a0c2a186c34f04ee0c8c18652f98a1a1a9c25452f78f0a0dfa964c51925914bd638592f3885a0c2420e52f19242264448f89530e821c24977c7ad10394bb622f8203102d4bae21c83af0839185e30b874910394ba630680ad04214b9e23191c10ccd4b9611e8648a5c719ac34652e18d66250c49c52df871a118a96ec411101d4b6e15483c2a5b3053420683c4a5af180c40b52d58c0615e2969c7db215905a62ab85f282c705a400e8162a5a31d0440f52cf8aa215e2966c7d123894b2e3948816a59311d425752c78fd6202a962c739102d4b0e3e88f94a5831a2c95fc93d12a14af639887aaa5771f2c35052b98c124a6a95bc6110c914ad62fe85510af54ace4ba9012a5630ea421152af921224ec34587b30ac94ab63e98816a5570ea41e3526b815a49aa954c73d10394a9e0c092a58ff216b2951c7f907e14a861cd87a4a53f153c2be529d92a61c3a94dc54f0af54a6624b86a0a52f1fe40c083f0a52b1f5c7b552938fae205a948c31708454a3e30785f28e1b1d04386528d8cea1c7a945c7c1102d4a26134845ea50f17fc26385f0a50b16c480952838ff206042e185a6a50319e401a527f8c22177293ec087011648ec2a2900fa01e247293dc39b08c549e64ba8800a29317fc3e99148a4ef180493ac1dd0be549ce3d78800a4e305642bf526f8cf219dc01a526d8b62159c2b2812d090249ae10884f9047a149432552698aa217c287cc08b01121c321c2c38521f1499e3dd881684cf1d94071425784ce095c071526592ee3d62931c15b078d49863f8882ea4bf1b9c3fe525d862e1c8292dc3170839496618b92578752107292ac3950f4d494e13e831ea4a3101c7da524f8116022491f524d8ffa492e4bb8950a4930e3422e5247923a49164bb8800a4871454920c53f01c548fe336870ea47b056c2bd523b8a8a177a91cc06511de41d481c9079001a0b1291bc08d01fa038a91ac5ff0bed48ce266846f1f2d48c642e88e8a45f11ac916c4a92457441c03b5229845e042c889498380c6260c7df8178a44f07c404b522586a610ca911c03f244303c403b521f8cf61c7a90ec353243721bc46a8432a433181c1085217807e12a490ad10700e944fe090913e8c53023c314862101c6008c0f152138e7613da908c5eb1eb5483e06780cd230a19ec3bc520d812e46a412541a38462068c0c2520b843201ca904c22307a205c2903c5570bf6187c2f85205830a16340e6520381da011404d51a18e564682846c32304ee42328cfc877114620ec8cf813ca403195c40b51ff807247f60f480988f331e642a051438d06450a8fdc6c50d961f3a19ec45920520804029833f067a46e48fcc60923ef1f5440b51f58c16205a23bc47908ee1f3a8f9c8f109414146044835920a147c630284eea07f40fc16250b387a242cc44282c2a3df144c25751ed8a9e15e28f5c763105547a613a90cb207e0b0a8f3c3a7078547962808936a3c701ac11b80e2a3c31fc4312882ea3bf00e48eec07523b742d404c51d990b2241429851d7847206128eac72d0e49413643f904ca3a719d434d51d18e52473e3ab8722a39b0e34453512380d6448a8e5c79f102d4726073803900e9471e2e981d4a38b1ccc40b51c3887a038a8e0c3670476) (q (ReplayFast.packedGroup 6 0x2072a2fc04128bd51ae17b946aa90717b40f1548180de01ac3df87bb0b5951de10b9476a8ff1344a165225910e235646a9224a8fb0c2c45c9368a8f70d5449b519d80d601bc2d280db01ae4ad48ce8638a8f31814333547781ea411aa3ac4eb22e1512e32e944aa8e7085ca38c11302e551be1128172a1cb139c872546d86a243baa25c655266506fe06b80c9037e512c32e8f7304e151ae174869ca8d317fc27a546783e203a404c54658bc64712a31c04103da04e2a30c8771121517e0f891aa9deb01040748ef4a8bb1a6ca2dc7c90afd5166355835101ea48e4254800f002a4fbaa2bd4250ba15156037806d0fea1b62a29c0230032059c2e6815ea8a318342bf544f87a225a2848d09100e95136197809aa897197495d544992f6200aa23c619125a2222a22c871288724b430c544184ea0b0a358c7430d6150fe3e687c70b5950f60788351287724dc823884f000601d2a18c279130942061ab90808c9b1934a18543989c250c2a1bc987215150d645088bea8671cd440b543189c6205aa17c02300321f5c3ea8164a85b134c40b542b8fa650a639b8f729de71fe477954278c1247b2a12c6090a9e15faa11d1552195508647690751f7a41e40058172a83f19cc34e541d8f921f0c2d4541b8fae3dca83fc08720fd506647a88a8a82f0d7487954159472276e21489da8db71fd47a246d78db61f0c36b515b804e00648ad5413801e12a277ac1f11de9504643f8170a81f1f6c40e540d898e1c7aa05c73b015a13e2a03c27527dd4ffe235936721fa12d29fdc43f10594dae23584b4a0930874824522d9ee6078a8cec7f11e89413e4be823d126a192277ac099233a04e2778c015000a48b2736c7e7101120d6398869a8a5300fc03a852789122374428416d82da268c242c5c9242d0f3e1ca8462858317fc949416da42e01b403593f9100a05b421c83ec857f01ac0348ef482db485c2e093f927f620d452f9217004e00641e786fb093a2014035806900be1bdc4ca8a4514ae299c53686fd05820afc53a85290a4e397c736816f02da1214241904e906b0f3c07993f927f61bec90b88050dbe16bc0358027003212744ca8a5f148a295c53386f70dfa29b453a87e505820afc33585271de2017c01f848300ee213c49b883504820e942a493ff0c913bc677892af031e4daa9fdd21727f220141e79407281601b4013801927f63c7aa05c0f3030e035c064806f00da01ac01f8eed1e42063c0c584ff08ce3c1c76b84a104e2080447481e526423ad2a04c84f11ce1282a03c06d00d239a2a02d2310131500e3f69401880620229fcc7eb275d15b6099856ca42f104496350e988ce485a7a3d0d106f93c3606d80d700de01ac78686389e8b01bc035854f0b510f3e20883cf258d3c362ab85a89ce339cc0c88e5e879f0f3c7a38e711e893bd67688ef51cb201ac0348f058312397a77ac06b1da201a47324ed19da2063c0ca8eca9da33b440c58ee89dbb43a41654e7181b6035c31c858b1ce210443e880db0192202478685410bfe4632738c0db01ae18e42e981870fa20324035827103ca180440b92bb08224fe476e820103ea39c477a8ec11e0a00e40738117043a4c6e98d81d29ce301a473853f980d601a4738818b1de93c460c78f10a577036c06487330a813d167a381870fa21fac208880925763d1406480db0a821e844bc918ca5773d1c3f584111012036c06493f91e193d1e2e489a2879f0f3c40287e7275d3cf621f84609e17180440b4ef3875e0fda1e7c287079d39be037806b00d23bcc737818f1e150f3e2e485af079d1ab695d83c28c8f01b403583a707e50f3e3f3880901b6032401380190dee1bf437d8541093a268c786823d27ee036c064854100de01b40358ef51e7a3c947a38a5714be29145368a5b0c8e1f941e786ad0a8a4ffe4ac89329e1b01ac0348ef51ce2063c78653fd8ce61b629fdc6fb09393d1e0378f3d01b6036437b8a6d0d5e3f843bb8f46a7f31bf42a053f780da01ac22283eca7eb215447693f38942001c03a5225843248929f8d04102ed4fbe1a889848947128c16253ed875e107a9f5c27527d30d7c16253e782ca057c3058578a7cb14ac8bbd17711fd4f8e27e84b5090e237c47b53e19f5e12ba9efc521095d4f7606780cd10521df29edc11503da074a9ecc7f310594f5e1aa80eb20f14f562eb81d4a1bf089c1b090dea1a7087486953d380c6089443753d181fa07dc05753cf8ab211f43e753cd86ae0b2a9e5c22302f14f263eb8f94a72b09bc29d8662a6f348dc91950f18c4a43c48f085bf27064de49ca865f208a0f9c2a787d50b4615e47c186c50f9d095e12b93b8a78f254c48f53c587fe117a56dd3c5278e2b6c0998ba2a78f04bc09a8b26a78b2c0c5ba813119051a2e4ba893b0d154f0e3ee87fca783153c9dfc7f90f9d4ef637390a88f6b1ed41de53bb8cda1a2a9dcc6070cc523263f98445105d1ec637387b1127e1a343d687b50ffe406c1de47b1919225ec1de87b10ffd4ede116930ea76718449d987b30f5e1c249dad03710394ece30892f127514ec63ed87fca75f104440453ad898e13da9d5c7f90b454b063a0866d25821c229d4c6110bb14e9e39f866f0e114e9639d80ad068d46d6049809123694e8e22e83790f154e8678c8f230e0a3cb281fd03f00ed233e3f788cea73f04b42b3539d8fd6) (ReplayFast.packedGroup 6 0x57064b08788aa6f0e34a9b55bf8fc21d0c40e55bd99124ecc64055bb88522eb2adcc4291739568e336870f08522554ad18bb6ab6f1f4440b8605071a1044231848504e156d62148bd6ab4b52043e8881709ba5692ad9c7e90da556c65e981351ab556961c695a4ab5f1d043a38d26ab5b2dc49d98b7a88270964209845eab4b0d2c9fc84cd004e3f44178845d08c610f4987826b2b4956ae5cf8bad27662ea2ad4c429174d569e3a087471ab12b9609a813315c9569623d80310fa21fac2d693cf075e0612ac6c7d10fce20ac28e84cd08f611f4ac64ff78ffa15147fb55a3924256862a293a8aafb15149d487db2af9567e01a959d876e566e2ad87ceab33147429a92548acb32546508cb9197615142d893a91ff21592acbd26723d556562ad81832549564e9578974ab23017424e558d8fce5632ac7d18d09f156363e78415105d562e228954e9fef3fdc9d4557b8cc6205c9db957aab1303e48715587a90255e2ac2c6fd231213443d555838a7248caac0d23b2afb3fdc3ff529d8cda4a7448f55798622024c1ca9577099a009c018847b08fa11bcabc957d069655fc40984d10f4e1eacac08415087e1f3c35d9120ab030e543d582f108b955fe40b84f90f8214f48e1841eaafb0e54abb8093014a13740718817087a55ee3e0841eaaf310640f1822908c155de29a851d0f4d55d63738f70aae743ec23055719fba200aab7c98710011c4633787470e2155b63a086e71ebd55ae13e86a0a9035204ab15569871a0d2aab3d4c11a595596378869caac717fcab0c5f32abf1efc40b555d8e824092aadc05d09f1556638687412aaf254c4c7881e856f126c15b86a0aaab25dc85455538e864d5aa94c36f0f4d549611480e28bdf17bc2ff84bf0986024c0f08315102e54a4a9280350a76029433184f9021201741a555518df21a72aa7d267105d55362148ba0aa970ab4350524ba4964f0aaa4c2ad0d45551e95f868caa8b19b43878951127a1a34aa1cb9b2a831b9c5cc553f8b622e6aa9ec5b11a4154ee2d88d2eaa7324244a785650f661c3aa9bc2ad069554d6925870caa670dbc3d25531906220bc3f794ccaa3f0e34a8f552f8fce20baa96c11b02cd5206a4085ef0bfe12fc261809303c20c5440b95292a4a00d4a96810d05560d2aa96c4f900ba54ae1c7834aaa531eec035806f0b5952062ff84c301565202a93c429177d549618881df01c5548e1b786f50ef952060f0881701265202a90c36f0ef1547e230845d0452103c1385481862a520401a551d88522712a8dcb7b0e1a2dfaa8cd3b11eb231aa852d0a50ef9545e2d88c7aa7cb03cc9f2520d81d24832902c2392409460e1579182a163086c8585051843e414203dc0f300f541ae075906aa94b1474a5252e18dc24b82345c6e30d15517e074945e8d631f8435853f581e64fd29f1c46927c54f5e04293d6aa2b03e497b535d80ca4d728a3c0ef228d4d662809358a65f03cc9974983844a260a314c2350c5142ce1ae90b2aa27041c85b50718a0641c2421c0f310853ea60468fa8a9371cbca4d5463822a518aa26c04328994ece3a093b2a7ab08849ea53ad8bfe4eb29e0c7d527814d8e2869362a69b1b8c9a6551181da02629aac36726a9489e0209226aa1f03b48ef4fd581ee3f527d9c0f51f6554163009504a95313f4a5454a1846a5282a86c2352905526607f9498a33b4e0c8ce54678082519aa05c60d28154e1e3029386a1e31fc4878550b8dc24b8a98fc373263d49d63009274834704840d1496781ce259a946c72b2519484611a92109fd71c647f555098dea12baa83c6af094554160ee85f4aa0707742f987cd0845540629194ff86de038aa74d4e9142d53f621690a0a9f71f1c20e54f986f21182a7ac42929e953de21489d6a9eb109c4de54f3a9e627ec3958a0093d3109c4f454f38e721cbc55d54f18dca1ffaa77c9770ffd498621f9260a9db09a49dc54eb8f8e3f62503c427140d53a6213873b13d1539e1d783eea9cb104414354e38dce200a9fdc7ef27f54f6622293d890d721ac000800f266d53863f8882ca9bf24dc00784a0a9bb492c4004ef19de20b1aa6dc6750e561a72a6cc18f282d535e07884a2a9ab1f341f954d38752107aa68c4670949533e1919066a99b14741b7871b0eed128e77884a2a99723fc88654c98a4608ec4148638a79b09e49e654c780b2059aa62c13515f5530ea608d2b0e7e34c2a60c7430e823492a5fc6730da552f659086e5163552ee21183331fb552e637086e71a514d2e690934b1a35260601c89809f5301a407d8fa8a96f22140bb54b5835e409aa59c27506ba0b0aa58c04d023206840b054af8aa217caa56c7cf228252ae33f80349ebf1f6c7af881ca95311a425a54a78d7a4f7aa52c71b26c13f961418fe4a94701243448488a943146c2f68638a93f048484b549d8e5a1a04262871ea7cf008423793cf074e4f9a3bac27b05a51dce3b980e10ee9526e18b8344a5c319ac971874325c142fe85f81d49f170d4c07c87871f15526619a949780ae02baa4ac04501da13fc23391b111d241d446e88ff090e16cc295519f808e467aa49c05101011a2e3ee866b0d161ffa4d6c9ad00de01ac2d889b50b4a183c0b653e98d5e4fa2a48c60d0421523e42f88a3053552360fb81e2a91718242bf54898e6e521e3e98f6aa90b15142b2484d909a)))) (q (q (ReplayFast.packedGroup 6 0x2a8c6b98d831afe2ee43ed86e71ad216c43fe89752afe24ec3d98baf8d1a0a3cab44ac78c1a5724ac68ac723123572563c3110a8a02b430684b123122b1c6d78bb91b2a1844ad0891d1236242c498953b175d569e2ac8034ab1b18348c48d80ab0f520411f8bc386222f0aac0d3ed0fea41142d655398a72197aa6ec5452b5152fe09990aca5a716c4660c66d29ba1c3a5e1d5ab072a2f0cabb802709992ebe3248567047a04b4974425fa4d6097a2b2c4cd08fa552a12fc311061212c412f8baf0aca15ac66092d3129e094c4b08c83191232346458bbd8dce2ef2969c70f0cda32bc3868caa9983324464c8c971936323e373870d177a31764a6895e8ad718348c442538a8a02b43068093096225444aa890b124248ec0e7820f025a15ac240940b0a22133401380310042094a5dec74125821e24240852528151596056860d096232a464a8c87196e32ec8c48cb90aca1f6c3738bbd039e56025dec20f041a04b413192d3160d2ee6306809304d24e5410693b903ae418a5d7c25f061212c4ac68bbd191e2ebc62e8bb9297e320c6448c8b1982316aa5fc0ad18f61514a5f8c612b0e3272a5fc60d0cda1c3c4a8895512ee242c49a926d1946317c373929d8fbe1ffa62ecc911932325c62e8cc18cda1b9c3ef94ef0e1d323e18880ad0c1a024c28e84cd004e00c4010846f2816094c20c953084a7083c10681650216094c0714bbd84be56340568ca9192a321c65b8cb90a8a1b9c6478baf18ca1f7c3ff957f1779323e64a8545196e02b43068fd109621cf428e94cd099a1fbc23d846f1782502c29287892b4e258212fc311015a18347e8830904be31dcad58c8f14362f0a647c60d231212c4647853928161e8c32f84810dbe16bca9c8c7d12ea4ec463d4c8f8c1a462405684b1191e15146498cc11eda28945e14cc18c1a32bc653866d0e1e25444aa890b297d324e6568cc1253a3292647c60d231212c46488c99191e326c33685b10e1e25444bb93b11eb21b7c3718c5d19260b4436b55ab815a1834049851d099a009c237940b0a7a038c40b81d70f820834116841e84bf553cacb958b08321334ae3820f041a00c4010825f02c956a640089752b4f242448d8567247604b40e7820eab4b036c2664565992a159464355878b6255fc7ac4baf889a2ebaabfc60d12ea25f448494bf926a49b2935c60d25593db62a2860d2b42247448d890b126249b25e6c4812815159665c8cbb0c1a32842b285b12b42573c240891b025a24c49354bc3815a1834049839524aa55dc267853d2afe075c0714bbd99422ee67b587bb10552ece2928788975f1fcc4194941921e250211fd4811fa20c2425883112b0e56945dc87d32b922f6411f8f6b175e10a45de8ba6975f31fcade8c86847f1f4c11f8bc3179a569c7b584292b721c344a88977175e4ecc5c84baf975e16c47b693b117661b7c3fa94beab4f10a45eb8bb52a4e3dac5df55278fb616c492395a0979b1f4c63b8f6b18fa31bc9d98c7097872f342148bd52a4e3dac5e14bcd9972574c7b58ca4847f1f4c5e6823f2aab10a45cc423f996e2dec7b5823e979b2f3465e55458dca56fca8dd555131949362d895c4a04b16c46894f6d8dca4f0a5eec5b11a291c463e487c30b4509162a2866f0fc21c444a8895512b224841d095a7247508fe65f8ca3192e28c43ed85b10c225684490891b132224c4a0786170c9219143a5823f048a438a5edc7430dca40925e5c3f1179308c409081e28f6f1edc2b34bb9ab4a561ca408fd1096257245dc4bbb8dce1e2a5dcc309176218147b688170f821eec5dd8bc717122edc2148bab175a57445d14bb78f762edc5e095b90e1a1f6ca6e4bb78f7610a45dc8bcb17ba151438689511216168c2d78567077655125c4cbcd171210a45d44b89861210a45ed8bc9176e1f6c33685450e1e25444aa895912420e8c91d8b89039e3fde21c93ec97b314743bc4bcd88522f625e3c429172d2eee5d88f6d178e2eec6468c89191657446414bbb9eda3fdc5e68b7d16ea2dfc5dd951a979b3db45e6924d18fa1c343a087db12aa254c490898f247656cc40f524d99222f04aeb4bcd993233042a28bcd0e193fde64b8b7b19561514336870f179b25444aa890b124248ec0f78bc10acd2f1e65d8cb9195232dc64a8b79190e1f6c373854517821ff44ba8909123657525e0c5af0b452ec6ad68bc7176210a45ded5ab17412ec65d88429178a2f0c5de95d117812eee3ed86e729dd2ec67fb84292a4e16c45d893b32b9a2f325d8cbbb17621c343ed86e72499549e5dc93b317b93fde2148bdb2b462f225e3d5a92a4e56c42148bb517ae2f547fb8bc6ab6336b46bf95b11b56573ead085450b62403aad6d5cf2b5a31fcaded5bd191956b6ad68c9d194e329465195d18dce1c343ed94efa9de2542ad6d5d12ba616c4aec95d72b5a2dfaaeccc91276632baaebc66d0dce1c3c4a8895512ee242c49093b10ffa326c3d795d5a47607bc2b355d399324ecc66055d1992e32fc655929da53a5682ae7ccbb197232a465b8c951942321c7fbc7db0b621b9c7fb55cd8cda1b9c387895112ee200aae5c5b11eb14f3e9e784ccab9310fca9855c7899a009c98755b3885a569e0e7841e8ddf1bbc33995b2aa931becaa455a5ab4a037c06795b6a76b569c6ac8d3d0fc21c4430893b4ab8b10a45e255c3929e) (q (ReplayFast.packedGroup 6 0x16c45c849d18bfe4ab44e894fb048a17fc5c485ff2a76109c8c48b66aa7746245be5401989e109c65c4ea582662b524e8d4fb048a54ec4e885ff17123a9a4e8d53b29f617fc25f824501263a9429c865f0cc62e242d789d1084e26ec12e839f2a921eaa4e8c5390cc62744a004ea5aa7653ec2ff8245171217fcaa584bf012612c421389bb16ba205c2d887bf0f8217cc0ef839f1d4a0c2420e9549087643843d54cc199824baaaa5cb8916bd552633686df100625d449d868d052a2d5aa9dd4fb0bfe2e245b64cc186123302a98cfe529cd52067f29480aa3f1fe40c085a6a803205c9ca87c12801540e1cd87a6a80309741cf80e30f4e10eca0054fb848a538e21493b4a90f14e433146f38de62022a40c3ff29cd50061b7841ca76b10ac5f053798a721e8a969c7ed0dfa5002942c5250e7a1e8a5ecc7dd17b149c65ac8b6ea4db30842138c86a49b149439e87a6a14b109c5b350078c02540a7d7c5110a3a3b1e37c87a29d5f19bc3a387089d5b109c6104b59884e2d62755c42b17c53aa65bc8ea7884e2d8a752cb5f247e109c4a88b6916ba25dc9424b5f884e2d7a750c7f729cd2fb62158bec9cab1b8c9e14dd988fa11bc6e8c6f90d35372e33986ed0d39323e2fd881698bb157c0f085f28bcf10fcaa7882f0bce53aa5ecc6e30ffd2ef61c887aa976f1f3420f4bb18c022e260ee9560953b14743be4a83855a0d124ebc7c70845273ea7d882e8bdf08fc1228252897b4a2c2114253872a0d141a3957709ba0d0426687c10062108c20e823303c5091611f824504a5104e055834684a717fc25f8817072a1f041a3841d09aa10ec8529254848b17fc21f954e847f0914a408253047d0916a408bc3047f08fc0498311048a104c01385ef097a144426a85390a76038cae48bd90c0a02147b5825d087a37646e88ddd0cc2206c2d78a4115062a722f7d487048912f612284131fa208fc25884bd139e57247b587bf0bdd273e1228413004e1814acc957b014a48ca25ec24508263f4418a823f09622ef44e784bd2b9217be302918906123dac32f85af0aca17bc5c48bb70ddf10a44e445ef947628744e08a352bae28aa2b2cbc7145d12f61228413004e181418886632b3208a49bc44138bde558a122c23f0962520420986870fa6091426784d10a2213542668031004211f40b386a10d360bccac795c913ae12f4058800f010e02147538e7d1caa14a4099812f139112f63e984d1099e135428884cd08fa1a6cac78c5d0a81091620987d329023f44188823f010e021425882450aca57244eb8bb117b23ac437784bd102e3a843a08a9d15a6493454146ef810a021c7588ea90dde29bc35386fb1d5d2ec620987d31553137440b4a83955e2784513c13524f909162099481062208fc25884190aca2a0c26e84d72a622f644eb9549097a289c20c8309048a29bc339954a939f11ec0948faf0999091604282450e7e10a476389cf139a18444f04a83a55a104a513ca9715122a0c9d98a9c93af288c5178a27146a4ecc520424595a20914554456593ae2ec426b94810aca104a5d8c41329025664266847d08de323a209c23f010e021420984d109aa2ec46e588169763520420984d1083255e45d84ea18162003c05d8087010a13747548eab0a5a23fc83a84a097630c2425888172a621f445d849d78a3a495225ecab3154a2b344eb8a93159204d4ae74413a9020c4411f8087010a0c2425895792b922f645d8918909ba401c7558eb108260e4c750878515a22ad45628a35152e568c55e4413847e021404395792b920c445ec918909ba3ac47568027062a12f40188021082512f626680df2b6d104e0438085012600d40b384bd1cfa038c21e84131d4a206c5208ae51539401ea40900718bb032c62e50078832547a7eec7f10f9d36be28885409b4b1fd436e4d8b81263d5c2bc857b08de051c01a4d898dce31e26bacb0d1eee31aa6b7cd0f1a8316dc58c4d3d8c923f743fe4c8f8d420ce427c4c5d83c6033c01884cc977b007401081e301be13325dcc6e71a5d2ebe304849924e12b1e3ed924484bf00c40108164847f08fca40958704a736bc563825f062202b40138fd1061212c4ae48bb904a654dc056860d061231746478baf27661c345de8d42975f355433686e7247e254449e8bae991f0c246a88d631a9248fc3ed93b50c2225544a98921131e4ea493f88210a86073c216820f2b02083262ecd3d1a82323c69c4bbd98ba2ef2129c0ad004e2ee46c480ad096235bc129923f1aea1c343878d8f0f5a16c4a5f94e304c22d126bacd8b1eda36926b7c0ad1aea35bc3ed870d12a2253c4bb8961177a401c6b34d6f8c1a35e46b7866d0dce16c4387895112aa25dc48589350ffa1ebc9364d759b0e35d46b587db25a536be5638311015a009c6d7860d096257248c48bb91aca358469f93b31a9536be5638311015a0c24ae495371b5d538e2a280ad0c1a4ba4106812d039e159c7fc923a9b5f18348c484b11b5e094c387866d1b461c346d34daf8c1a46246854dad82662b2e1d183bc958f097c56383112b9233ec0569537159536260569536959702b40138bb9096236bc6d68acb1b12364e3ed94be804f009cad24d89815a18342588d891b262cec3738261041a073c91d891d12ee40949d84acb95962ee46cb4dad8a8a16c47b6957f1b5a538c6d04daf815a) (ReplayFast.packedGroup 6 0x52060689480a6ef023404980c701aa4ddaafcd5e108390a36012828d0632038aaf7d5ef2bc957de05180e2abeb023c01593c099db1f6c3ef87dd19d957ce2db8afaabd3073caf455f18cde1cfc38555ef81b20c7aaf6c45f05d211827afc7411ebd57ae20f842101225782af4c60f29d5579e047809108415796af080352bc707649e055e1876a0edc01a55df811e023410755d78842107c04887c72bad53aea7595d0abbb10fc22f55db89ee04042a055d986c60c7aaebc43f1fde1084aeac36f1059574e20e8feb0f9d574621f882eab9f130c01a4dd18e623742ae6c741281d57263e983b50cf21f3aae3c66f0e8e4bd49ab55838f5e10b438585db0612560aae2c26508c156f63fb82d12b6f19cc37886d4ab674cfc85455b1876e1f3aad6c54f0b8215e2ad5c7430dca1e22ad4c60b2b431cc4956548181ba08ec7f7528b86124a2a338c7410fc642a47b1897512f625cc2178431129e211c7ae870d0e121e2c3c486170ce203e4a3e539b88724bac3fc94808def1bdc9cd480d8dee2032acbc035076a52b2a98d2eb087254c2ac7c4271821562e69686e71a395526ae4954899e31f6c3ef8cf0ab0f1cdc8fc558583ea078aac0c053015d2de65ea8b7897db1cf43d24b7997da2de2abec43908b9427e02980ff015d2fae84f8beaaaf310ac5bf556b9fca1072ab1c6092ac51ee63dc93c0aac702a424c84f8a783108c20f836d063d009e01393b58e6647e29c6c3af27814a2e2168420a45b1f2c20e50aba156200280fc67905461a72757c7310ce61bb434d4ead89024d126ecc7f50f9d33067ae900c99271fdca564c1f8bfa154402e80590afd2f0e308891d131a49fc2f7d5b32039009e2f78027190e407c75646dd8e623762013c0270e665612129c6fd08220e6c17f4245884e309a013c2451926009a11fccc1063d009e2f78245276a094c75782450e66094c11f802701261b7428e84cd006600c460f8bc30a7a134494594ee983f037421d836f083a10843e0922c97871ccc3be86f527191b76122873304a608fc2f780271fa2024c2588bc30a2214f426884cd102e00cc23e87c10f7653bc21d841d1fca1b7460f54ef81c60c7ca6ec43d08392f0e399950284a71ccc5e1957904a52f0e1ca873317854ed62f78c6c9d5f109c6124c1f884e30746138eaf183d495639a92549d5f1f6c37194ef1d5d4d1e3849037281d4a169a393baa4973abc371924aa03f1cd4ac74faf9d5e40dc5e04ea98c0e078c2114c938e623eba2f7c5ef047f091411f8c9296bf10a45af4c93887e20c44e7851d0eca561c2664b758c1a407a11fc733048a009c0498b75047e562cacb83848bdf1ccc2f74bd5884e2d8e2148b628f731f1c37a86d28bdf1ee42f787d1276a2f547b98ea897ab17bc3e88b75102d17be9da87b9192617bc5ea4ea78266159a5eac53917aa53b47534bd5a9da2de22f7c245276a1ee46498539250a558c29c85ef29da2f522f7c53909621f6c30285ef015a197c2d794dcaac753b45da5285a9da2f5a649c7b9048a563c6494cc18cf255aa649c4b1214a42ec649928519823652942d26b0fb6568430885b12afa248448d86df132224c440e92850c89324e64990baa4d7109c61c50bb985a109c64a50a5997631462138c509983549c2138c4e992732e4a938ca08f731ee41228c9309a24622649cfd10dfa1e8c3d590bb0a3a1df426687e908fa202416e86d896eb18342f747b9848a1ee429c8b750c0a198c134956296eb1ee4122853924aa147491980ad0bdd1ee69da824509621ee43e98b751bb2133429a851d102e1e8c30686df192633048528f752a4e109c5ae4f75884e2d6a660cb7116fa55f45b94c9396d2109c5bf4bc18e8e1f8440e4b758f7249ac2f747b9a76a0914258958f2b4a2dd45e08c93198215143dc84272b011ee6336891f1242254c91f842706124bac60183a30fc61ee2660c4271861324e2138c4497833f4425887db19263a842a292f3084e2d747ba860d102e1eec5e0866d19822fecaccc3a324f325ac93c4ea1884e3022649cc2b2a4e109c61a4c2b884e30aa634c2d11d412dd6ad284b116ea32b464c8ca5192619b42a295a10c220c2448e892125d62644634900d0fc610b4acc895896eb12c45ba8c6f18e24bce2a2866d0fb65684308891d123e24844ac895313220e8491f92f320394aa633693b112ea24ec4a7868d1edb0ca491f4b758fb612c45ba8c91193a5684308957d1eda248436f84d513224aa43d155a598fa568e2138c1697872f0c9d2423f8bde08fc9d2559987421072ac7c5ef047e0e449d2558d86120d22ac3c033063d56161cd95849f5f37647d784cca76b10a49da5583839e1082ab1c0930c0a14e4ab188170cc6038406f95770f82115c7f7841d03c600bc18f55819862568461e557f81fa02baabdc1311619558e26680210c0a560c9ca80ae953b42ec54e554f8a3a1e8a9dac1e50bde4ed2a9cc6052a71552e5f1842b16dd09163998244aa9310fc4e75271875e4bac21c87ed08063f941f7509f88562dda755c7ed08060fba5c4c42b16e9250e0ef84510be61f1441745e7928625ca122c5e70489274633587dd213d1f961d187e51081091675589d10bfe09145c49270a5031a8c34e849b25013aae2148eaaaa770e6c22e4eab848a274475550bba1761eaaa7dc6f90f5542f685e87aa96cf))) (q (ReplayFast.packedGroup 6 0xea492b964325b209f41458b271f6a0fe46698f7712ea246c3f88fdd2ba2150c9be493d9062310ca158c451aa624f44f1c427195924f6a158c431b1a0ea4aeb843f25b2073c0ee9257168635dcb21827d078e04b44e189071232587a418c7f12c0624f44f188312bae10fcae894e1011e073c0eb860f0c6a578c9cd8cb918722f9c6148bfb0cda15143ef8cb299732ffc9d94cb387463fc25ffc73d1932328cab5842714492886857852a93c7580c49e87f11886365461e8d6d278e59aa49ed6030fe220c4af1893d0b62288421f95d72ba24e6ca70808f039e075c307863513c630b49a4891d12ee395440088030fbe1b9c5ff4c2d8e7a30b44fa8bf92ad61f7c61788010dce25d44bd95a3129e211c14988450f121e2c07c88b493c716c45f289e317be4d24ab587df123a2fbc4bb925e992b1514acc4a21887e20c449e95e32c061fc4ae8939b29c2183c31a84272bae075c0e7808f0b6228842a29349123a246c4bb890b1262159c324812d047a1184a4883690146200407187df1425288639e8a21192a55ac64b8c998dce551a49ec8312bc6310c21f893d17e2283cb018c310fe2575cae894e1039e183c31a9349123a242cb0d8af9081e32e249ec831087e32642a28c432bc61fc4aeb95d129c2023c0e781d70c1e18d42ed891d123e24f44a98847196532e622e845f26e60da44da935099671cf42138cb9147219b4b2988452ad612c41948325197a4e04347878d0dc218342408525196613c43b895f69933310cb0195e3084e32625ffcc01119e2ffab39d1bf185d59b6479885a9edf1514b36828f1edd512649f9448a48f491c9a4566d8b620ea41e3812d2676200a629d1bf18a527be19188449063580c3f8966d2bc6575c21f95d1011e073c0eb882d0c6a4e6cb398bf7184227c44f789ed17c630643ef866d2ad6308c37387ff250a3dc44ba804905263f8c41856738e7a109cb3986e7190e551eaa389611276253c9c08329108959ce50d956b1911578e1d4843f2bc53dbe7b78802852f0a5c1488fe3250951f61a7947cace32394243566d98863094b36966f884e322ab36d6031a7e35743f893c787521f5caeb843f2ba2073c41692570c1e1cf4ae983090a8621149e385daacd7109c6525669884e3202accc7df2b3120c648d894f12d6176c1d0860f083a20c4184965f8e7a1c2ab2cc40124e1578e92b964304fa3f3aad1c7fd1edf3dbc9c047e98dce1ff44ba893b12124e04b2f85668de71fa4379556b8eca0e7c9c8d5c501c525064a09344993b109c64e495fa722257a9d9c4271941310e6218c9125eb4bd46054ca3884e328a97ac42718e149c61d7956b29cd40ae01795e2829718040ee84c3029657827fcc1cf041532be28488f70969310e9388ff928563244657902b188e30ac639842718824bd4b338c42a5eb12145788bfd0c22588c4c589092c36539460e502ba766109c8158caf24e218349668411050e30246088611084e19b4603854518262fd43f183a325e94ece8158caf192231dc648860d259a4ecc9388c7917c231643f587412c46263c42396592a8d4ece3088c6ea0573fe4ad18c9118f932be0ee8601225a49d4307862b0c5e05b47f480e30876108487d841108b932463f583a9081658a41e183c5101207d48154c2b98563242623cc47084e32ba97ad3712c451bde20886f69d5b422c9c048238c224ecc3a084b110464bd43c6898b0a4a24ec75684f0accf18349665665896213c2b31c66b12d55986422903710454bbe977870aacbf04b414783c6ab07184433687411046560c40e55478cda1e2c192832d2a8e2112b2ec4810d1d59360ec808f0752056ca56857eaaaf555c422c66d0e151d1e3a38844a6db4db49e0414b829602a410755ad89be08327fcd42b0fce575c21f95d1011e073c0ee8fff0c1e59340b6848529ca3fe4ad6565b884e310a7fcc42715d63024603813326923fe44e155ad8fa23dcc3998c7918e62f8439e8c7718de5964b2d860d0fa24d242ed8c6d0a8656b4ae98baf09225782b2dc91d123e24f44239381065a1e2ab2cc6df275d595e33e95e4acab3ffc291952ea79f14749e75653a4764f1c384516580de4592b28c4271819593e2138c06ac9b10fc1d4840b24ae590c13e83c2ac97169c2d4851f0c7158a61d4840b2c515926105820d00a605927b0cf611001591e0fd83c4ac8710fc92b9643063d59168568b3c8f5b247448f897712a61ffc3d6870aac870dbca7056418ace150c7ee563f92fa3ddab1ec5950db158ee216830924ad58e62ac8fdcac6f0ea481156358ab21f3ab19c7412b6558beb179374ac6318443ed85b1248a24744c69375203a58be0e7842d29a558b624084eeac5740f447456299fb60f0ab13c41124f5589637d93aea5eb25844af894f1eba207441187ad25e9588e3a087e31039575e21f95d6ac4325ec4a386b2ac3f583c9a4561d8a4a183c322561b8266270ab0cc4052041585e13b883b116e0c2ab0ac6730d3d584e20092969b971cc46e556118e621a8ab07c60f24c157a62ec95e90bbd583620793729fbf3f7c400560ba5d63f94b04c4390ff2539ab03c05106014dd62a29374ac0b1be415986a2ac0718b493a55ffabfe2c829a0d3410ffd58062138c14abff16cc68b48ab9a9a16dc5984433915610caafec3a30fbe0f4aafdd0451f09545e638951718d9) (q (ReplayFast.packedGroup 6 0x407440e86490c8a13f41b08247048221c447c84b698cb3ddc9cd8c648bdf25d44b9891b1eba17bc2ed4cbb886212cc1228d3b197532de3738d7d196d12ce6258b43086212cc66f82611aa61844ab68d7d17dd337e2598c4b168610c46a986112ada2fbc9da939b19bd354e218824517e634ee3ea854f139532d68df8bee896712cc80484b318962d0c2188cb527361844ab687db1a7e1844ab687db1a76153c30887d52bea2c247bb897512e6253c7ae95c7203a32c421687f5083a2ebc3e7936f0cfa57ba69fcc671a7733a44004cb5a73612cc3ea8b430862153c4e58c6b1aea1f7c4ba897b129e211c65a8cc1a76a32fa65ac54f0c161f5433686e719321cfc6299285196a0ca419684810fea48fc3c7857f26da12c429281fb09e112ce6258b43086224f412286112ada4e6c66f84b304c23302259ccdf04c235f4308956d191228d451892f3096634ec4ba897312fa246c7ae893526ea40743248645042a10bc07b90e29a773624a8c4cdf98b2184466f8f5919d325cc4be8f5d126a4074324842d047a40d266fc6112ada322451a8a3116124bcc7bb84b312ea25cc4be891b1eba24d49ba901d0c92191410a842f1a7d33066be8c6695cf2f8c8048ae69967315c216841f039e491a62bc7db2add314ea24868c989710c4625828d1d41313e07c903098970a346374c3187fe54c2601c3ff2a752fc66be8c96969720044ba8973129e3d7491f901d0962183c2fa4b438862310c59ad60118f5272e21f87f12ba65382218cb2b1046091421887db0b6258c44878cb925b2272c59a8cdf1eee25d44848fcf080e0a3c7ed83c503ea04b493d85671afe1eccaba4b2b82b63572588c4910afd2aae15782a10fae2a447ab857f0fe24502548c2a1055e00d24e5c5b1121e58c43ed89510dce3f3c2038fdb078a07d493d8d08921f1f6c0ee841f1fb610b41e3812d100225d44b989091eba159c4e5901c88630914411828d25b232e44878d3b15222a4c5958cd50c2216dc7bb897512e625f44bb891b1eba24d45e1901d281e1924322842d085e10c428180f729a621a40e788f50bb6152c25b490f851a208c122890f162216dc5554b1199724b645928b110c223f3c203828f1fb60f149c081f5127249ec7ae962316592aae3ed8950921f1f5cafa86e30dce3f3c2038fdb05420abc1e281f524f62a546ac8d612bc90916411893d048a243c146939b214a16c43368a0f141730cc2a28a0a941f109c63e4a0b97e65664602490f927a0914411828d19724b644878d8319e22d2c4e1cb4d2159243e65c85b10cda243c7b7891999c61f7c48f8f70921f32e496c85b10dce24642a28fcf080e3f6c1e2812d03ea159c93d890f19e658fc5a749198dce1f5c8df8d86851b57d41464245904624f448c8245191924666af92d919722cc466d85b70fbe24644a8d5a3123f0a3c7e749198dce358c7e784071fb60f140fa927a9047310ca158823188a24641d489e2923350ac62188231aa631146c6893d1b4e247c6bb89e30c22367c96c8cb9168633a42d98919120e24bc4e18649025a08f41e38fdb039e4dd46608921085a264492b962304fa368c18f838b08c1247e4118c432856311465989e29047310c4118c3d155659aa411caab1886208c49e8d6d18ae2fc4627866d123e1f343e083af1806282c61885451caa24744a8898d2b06314a505cc43189e19b462b81dd24ee183ca40862b141610841848ce518a5282e5078a0b08763fa4071491f9886313c62b8d81186215143088d85039e4dd448e891f1242242c4a989912c36571c57c8c4b1caa300c21c84010fee49c272ac3a30fc625626c2cff7083e300c21683a30fc64dc48064d819886283c146c1dd08463f6c9e08fe503ba108c145841f087a49d43158fe9051935f6207927a9adb2aac2138cef988631ea5a4c7f92c312aae5558c431a2d2c4e39984f895570ea46218823127a4b646598cb91556315c6018af9162630c2555c82319660ea496c893d188634dc5558d8119de2d24589c919120e35b248cc6111eba2464b17900c9557310c49e88231a6e0ea496c87d7155618449288fdb039e4dd448e8921121626445898d6d93862d360968d5c96272c4cb1191bf16992aae621893d196634dc1d495f51aba0ea492887d7237e361455587d70e82551c37091831afa35862ac867d1bb1357620383c49a7f091c8714cd987f63ed2660c61126ea429c8064cbd8c223304483482398863094b378c431a9624f46b28cb31a7e208c66c8cb988720fe43fc9270904718443eb8d5d0cda309465e8823085a495c1848cb919cb1d04b1190370e15208e30883a90fae18348df8d610e82598419483251046101cb234cbd8c220ea43eb8d5d29a6108c21683092cc21d0465cd1bf1ac132ce1d48c3983ba3f6c7e749cb8c1e150c93b493da85620c449e8c39186a350c64e942b0752575c21f92d903ba495c59b8d672c8609f47da83c707f204b44e58ce4987324f4418942b2bae073c0ee8c3919664e6c65e8bfd0fbe583c65c4ce78ec655aa65ec7f12ba2183c65c87df18c3109c6304cb98b62491c6154cb38b6210fc3eb83a924ae590c7f2827d05163ed41e383f9025a5904487897d1002200c3ec87dd0fbe1b7cae8882d2ba658f46734c39a85620c460e8c39195b109c6414c39a85620c4aeb81dd1a72073c21f893d0fae) (ReplayFast.packedGroup 6 0x3d744bd884712361b9c3a0956d2b065574ad987890c2618544f9842f189d091e3dc8241075224bc543824107520ebc3dc879d125e0ca41db83b50f960e843e6829717ca2fcc5ef86112ada091a14bc329125e1e743dc8241075e0ea41db83b50f960e843e689ff052e33043ed8d3f048f1f6c804866d03ca2844509897512e625f4674891b12d63d7449a8a33146e2c2451a8a310a9a40745e086170c9210bc10c8cb1048e28f6436889303a217742588baf006a12448024a13a012284a508caff18ca325a14bc66d0dce2c34a8c8a41193628f463589750fbe25ac14b95a293ff27fc5088611276a325a508ccc113ff19b43738b0d2a32326c63589750fbe253c4b595a30baa3db2194c92f0c161ee412083a90f8e1f043e6843f2bae574440b94e103ae183c31a8a8717c21cf40478c99065211841b4879314660e6407143298c1619b411e81f50c9215fc49884811276253c9a283290e1524be3dc8241075224f449785b70b622f8c6468afd161a09845e1492f927a1e743dc8241075e0ea43e083a1125e27fc5f28bf30c2255b465a49ff84c219b44ff87db161a2fc45e1854512d64aca4ffc66d193631ac64685450fbe25ac4ba8d7d13fe5462497c241075e1e7449e83b70f8e1f346218a1103ae24ba508c24107520edc508860d2c9128463ce8241127a0ebc1db87c70f9a310c12a892f830a1744b25479d8f7209041db83b50f8e1f340ee86010bee24bc12281590f3a2844558c5af1e8a362a508c1dd0c0217dc25892750c1e580c2138af50c0244b450895ce8f3b1f3493a81dd0c0217dc1228159201212c4307912d2c0619b41d483b7076a2a1c55b93471f5e2ac4ab6873d0f3a284e7bb8afa8f3b0ebc1d48a1318c61e746334ab78c0244b451f95ce925f180412092750c5618bc307912d2c061ee455b892f0b62593a59cc39f08c524be0ee86010f9a17dc25883af07520edc4978261084e2ce459dcc052ada321a59cc1dd0c021f342fb84b10fbe20045588a11029524beb24823d04ca109c3248931125e253c7ae923f06121084216843b203a28440714af58fb62bce5588800956f077430082410f9a17dc25892750c1e580c3dc83af07522adc5f98be317be2ac4ae54ab784821ee41d48ab70b6231b255bc241076e0ea41d787b903ba1804b0192750c1e1f342fb84b10f822adc8968af3255246fc6c44ab192ea25cc4a78f5d156248fa579c60103ba1f342fb83a9147e052a55bd64925ca24c4499892f129e25dc7ae923f1aea2ac6945901c9557184462b4a87a01257ca505ca0b184d28b61308d7c944b151493c49ff8dce32fa3dcc9ff188658023cec60b0f82205c1db83b50f961f1c0ac803509561ee4369841703ea1e7423049ff84820ea467742458c1615fc26d820e84830904122894d884e302a347c7f50f9e10c633e94aa848b09046388b2b048a10c43ed82410d1e32846a392d9167630e44e18d688d1f1a3c4a6499d83ba107a4a6c24118e11a3e1228431048240acafa868f25b226b420383c3078a0a3c7ed81f5133a49ec9c089391eba2534ae389ff0b6a2c3459e49ad983616d4577499d8b5e1f5c37189ff0b6a26b44ce8b3893ff1f5c5438d45133b3584548468f848a10c43ed824125b21a3c20383c3078a0a3c7ed812d2b4607d4373927b2c8a3522347c24508621a3c3ed8241080e3f3c1e2828f1fb6568c0fa86e724f635aa347c7db03ba180420f8423085a0c245a54431886216bc1228241205657d434787d50c1620c45128ca70fe2153c94d857902b21204a56868b193d20c630585af24791a3e2188245048224f46a68ca70b6a4b6459f4431848240acafa868f19422ac46cb88310c1610c2347c2410d1e1f542a78b2b1396329a347c66d048a090449e8ca70fae3f3c8df828f1b321b9c629443182b62aac1e342458482310c6528241188609146cd882302b60f1c7ed8d9502b60f1c147860b0faa19b455b854f0afe120402e868f12723d744a695c71b221fd4b2642458482310c411815b078e182c55b902b2bea2aaa120cb43086209042db85b1048a109c57a9009184109165a182410b6216dc2d78431189628b43088427048a40241308d3b0dce546cae64245a05657d44ce8aed0faa182c2a7929b0af20564240868b15e61fd4a5642418862312c5a18cdf048a184421382412012098461085450bde4ec43738d7d1899090621389ff140218443ed8af504822002122ccdf086209143ea854f1396314266fc43118962d0c3368a2d0c2255b42138cdf2012098469d85452b32321c21c87f92cb134ee6be8c2299bf4e6c583c6110fb62c1c2a18545197620043ea86112bea25d44b98ce9129e3d7450295c7203a312421687f5083a2ebc9b796570f9d32ee5768c2318ca2fda65bc905113d321e6be8c0098cb33a47bb4b078fb62b9e2f78800945b10c412284270faa153c4e58c16896719b4384923f06120d6c20e842d2bfa09e418588b7212620ec84082990dc64b8a218cb43086212cc2db85b1145a2c1c8048c86945b28b45a18431096616dc2d88ae715f609848048b0d178735f46444b0d8e823262516cb43096616dc21882450faa153c80489cb161912ce6258b43086212cc65d8611145a2c1c1309009196e321c9d88a2f8a8a17ba516c6110fb628b45178c65048325cc4be89770bde3d7449a8bc30a96))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c4a84247848e052a502c80114071ccc2a289750bde24243079485004e58b24ffcb0d191927e654883c293e72b1c67949ef97f230143ed85450fd1278e3a0933f2761272e22691e08f2710fc230879310590c96192890d07522cd24d6c607102e13a49dc494d83ba56b42fb494180360594aef490d82961e3620893988e97187c93a43258e962cd4697890f19fe30540a5828d19721f5c8df8d0b0a8a181c9498269128214942749491025a159c4868953108e34dc69987410f1a0c9442249418a8a052c134860729da199c30785830b164db40e785db1242264469b8d33127b588c667493192765702497c94129091d2e81595f50296181c8c485c504d23244242874b0cc2199c0eb86230a7613a4a488165003e0064a77843b2ae61072487c14b106310fc8f047b983ae52023cec94f13dd1d2e0a582690c0e4624b14820d2c9213a42e786668e0f0904b3247038c1e0904a7646718a6e49021dac45103ae107a14bc44f0eca20b2123c269087e101c22f4245889e575420e42418a7614cc071414b848250ac0a58c35048e0914120942b029630d414b883119390a5e12282412856052c61a8c431b1a350c2da8b3725b23272122c2412856052c61a8247048250ac0a58c35193a2cac120942b029630d4122824787523272122c241029650ac61a8c9d0482052ca158d43048a359c6218d8d127a363c3ed92d913862cda122d42b0482310c0a58d8d127a363c6a18c35052e32720a5c241188650ac0a58d9f048a16c42db8d4f20122d02122d42b0482052c6208245048e0ea45954247a856310c120814b1b3e24f46d08d4f1882091ca158c430482052c6cf893d1b42353c6208245052f0ea448742479ae658c4122c4271951052e12382412856052c8048d41048a50ac14b83a9048e090461583b5188e184433843b58482091c14b83a9075e50ac0a5860b0f821f2c3e3843f2bae5384ae88817011e075c3078635125e08f4324893124ca24ca122c14b0c1650ac14b83a9076a1f1c3e682470482077493a96030bee183c1228159156219c662387db100225cc6748f5d2b9a596c655414ba8560a5c1d483a1048e090449e8c4702961e74615874b0c221514338414ba8560a5c1d4824704821e74a158241048e24f414b83a9188e49d43078601225a1f6c40087cd0c0207742fb83a9076e25cc4be8f5d126a2084324842d047a3fbcb2480d9029519c63ed88012a4e25d44b9894f12d63d74383870325dd0a5e9cd867128560a5c123824120121ee4a158241048e0a5c146867118561f542a789cb188e18443ed9009100225cc6748f5d2b9a32ac2138b06926331845fe467196560a5e9cd828d127a091c120942b052e311c3ce8c2b0c221f6c659874a852f0a3449e8247048250ac3388931129a34e42d88296929b4b643eb96310c222c9c7bb89731eba57348df8d50852f50ac1208247127a0a34338893125b234e414b897512e624244a78f5d2b8e35c43fa894d03ae26b430786390a46147c80680e1085a495c7f2831f051636924d6d02b25b250ac14682411a72091c14b8975121224f43388931129e25cc7ae95c71ae21fd44a681d7030a310c4d685430ba2169a4d6d2d928560a341208d39048e0a5c4ba8909169a159a4a6c7d71fb64db41e38543273d24c612387df2856090449e828d25b235546bc89c31689208e2138bfc8f7316dc578842716051e762d8874b995a3072338ccd319ba58c4675429799ba3ddc5994247a85609046218c4513c60ea45958822848309041d48247052e49ac6504617887e575c41681d719cd0a5e123894d052d0ca633695990dce55b42ea8670852f0ca414b87b886531d2c3dc83290c16091c12087cb0f8e1f043e6843f2bae574440b94e1011e075c31a892f0c2e09942bf8427090227e434580e30ee230da3a5c2410752091c5f38a290f721f1c21f95d72ba253840eb863517fd0ca61948823127a091c12083af0f820e843a5866d084e306c5fd8c29187e1f7c2a2896b237e25d49de8c3a8e970ca4213860104821f340ee85f7127a44b43e3874b0b5e49dc7868823048e052c4d6474b9046091c12083af06521d2c336842718362fec64a8c288e970ca4411893d048e09041d787cd03ba180493b85f70c1e12c42138bfb187e1f7c5794329904624f414bc24704820ea43e08be7194e2c348df8ca2848f091cac7824704820ea463b424784820ebc1db83b50f961f1c3e087cd0f721e74123832920120a5c2db8747884e2baa30bc7cb0f8e1f0421f95d72ba2205c416808f03ae07d431a892e852f24c42138c170fb60a5c5fc86112ada20046748c00852f19b43ed81e52b32200414b897512e625f448d894f1eba24d492789f30c22153430b940f203a19243228ce90e961d1c10c80f7141228145018a3c93e74ed461749318c1610fcaeb95d1102e20b404781cf03ae183c31a8427185a24bc11e8649126224cc48d897724e6176a497c46108be0da43c9877707320bdca2a80e28653091c3ce87b904820ebc49e83290b6e16c42138c2715da30645fb82610c2234ec373951b2c450ca649e82470f3a1ee43368241075e0ea43e0842714161f6c1948bf90c2618441308b3a865319b4acc8329052e098469d85452ce5184e5fc8bf7297e2ba2194c66d2b320a5cb3986110a8a32ea14bc7db100225d44a7924f12e6) (q (ReplayFast.packedGroup 6 0x23c04985f698574b248f784ee9853060c2d48ab10b4d309e0c183f287ef0fc416b83f69847141c2eb936a98430ec4514417b82f60fca60ec3890ec21ea260cc73109365812602c7d3237d300633b84950d352ffe134927a97fb06540c48e5c97f71f2c3e183f097f3171ca0e4bf7911e2142366c6cd0f9d2fc6134921897bf047c1074bc38422083408d93229783016c0b24b4f806a0764af54b4d8ab211fa5a5c3af13d92d163fc9634857328443d342a785720a9a5a1c3a725fd05a630f816896833b447328f051cb12cf625786390b592cee3aa8720966f1fd4acd4ae981262ba2599c23b083d2cae1d88557277d2c9e89785f4961b10b47b14b07808a5442581c3a907892bde118812103092bd61d492d895d311bc01a48d795d23b4c72d818f1d991d463a888d911ad2bce0b9800b126d2bc61ca834a95d32ba473081951dd52ba60c4818b1ccd2b9e29a87a6958f3c349994ab786ea1df2558c51f095d2a9e2d785a4952b0e9c9df4a87a3de4f7c3d44a4f9e6e3d2440d8f4c946f330c66285b1199d0a9e1538a0f146d28f63fb83b10f9d28de0a283c4946711b45074a318b06162c1404a298ff2566a512cc0b0b62301a507c3ab075a00d21d8c3b1141d284e1ed87ce94230334067877c941f0ecc01a4a0b94162c542db8cf4941716d42d88b1694131f6c7b0484d8fb62132502c0652879280eaff8cfe93ff1fe42ad83b30f9d27ce307890e93df34dc4c6c98d1a0127b63fc902093c702b49c743ed83020fb24e1d3ab0ff21f341f749ada54e17424c6c5b11a3121ae033886a919b23344c6494d8c0e46224a0c11d023e1f3a49ec60d24252466050820c921f546ca07490d8fa61cbc7b947b98fa63c2a338c43b238518960eb84208a9b1cbc29dc607102d14ce0508393068d068e9cd82470a9a052c30385af04d2198431287b90c1e199c299853b143e19c4230845f121a1f343e087c71ee613a41069219034616a41c3896e921b118420e8363123243ea338c539087619c412086e714e919c6216843b286e29fc120454d8a9a19c448694008ce33244697454d8a9a243459a454d8296181c12385af04d21984312874b0cce14e43dc860f0a6614ec33883a91922153467f81cf1a1634cc69b85450bb624844c8893c9093109c63b47e9884e31e23cecc070b6a2baa3c9c0291281153620f93c10a9a108a383c7f50da9091e0a582470b7e19c60a586070faa205c134866709c647b230bc5a923ae168a309c6e30dce32c22f7c42713cd0e8618483a08bab07742fb454d804a4c3a259c4e30ccd0e86258870e865314dc29f9342864b19b4384428d860a45b417f4247848e1fa412384b30a9a0a34194814b04d20c94303926d0a7253b430785d5076e35f41d045d599e242ec2a28ae721490a3614687c1237d1536123814b0a9709a43814247a7360ca4123958f18ed091e194814b064a1f5c1d4828d048e33c42a58d070a8a491448e854d025a21222a6c2690c0e082c10881cf26fa26b22a5c3a90fae052c13486071ab633546af86e71eb225ec4b988471eba152c29294ed0cce183c2c1858b2b7e50dc3e78d57085a19fc23095d90839152e3c78379080e118a259c14b04d2181c30b87c10f8e1e4c40b432989661f048df832887430e6cb24841708c10ca60a5860709661f0440b83af07520e843e6866d04d20c944a688310652152c50587070fb628922a5c2690f3a109c2a2866d18fa1f6c93c44b38cda052c13483250bde0a34487877f0c2e1fa43388a0b0fb612cc604854b17be321c309454b8296181c29c8a031eb112ce3ed866d183227b44f88be317ee56642a5854d10020e6c4ba897308c224ec4a78f5d119610b425985d5104119c630b828d2056052c33889c313c61f6c0a586070a7228124f1c617141d270e2138c6e8fd3052c13487e88ce3270c3ed877f143e09a4303842714362f0cb24839b03ae1184400842d087625cc7ae88210c1e19c4a7649c3884e32323f4c4392069185e0a58a1f04d210fc3f4841d08c21eec1c586171233009418f490f8bde0a34336814b04d20c94487939b06522464383854517c256645fa4919884e31f45868c788f3b109c64b879d19350ca633689191832308c4f68be317ee0ca4505495184d224be21c93c49233109c4ff8c888bdf052c13487030bdd1fa60a58a1f04d2181c1da843f083a11841c591cb063e53b40128ffa8e07101c93d45ef987232e496c814b04d20c944a88703048e1c1c2f789ef180117be2a287d70fbe1fa462a85ef15ed1c1e617879d18651c0e4a88cb90296287c13486070e06091c48c8545125e293c4f9891d0e0d24be5868cd092333384671879d8dce55744f1842d29f11c0e4a892d90fae052c50f82690c0e1f7c12387030a8a1fa4922891d0f3a17bc4d987079f9e101c1478fdb2bda0f1449781cf03ae10ec0fd84810e0e177a2f7c5450fbe42b4400812d0bde524430789ac8f3b1f7c96c89c3169d1c0e3ef8cb90cda1c0c37387fd2b4624644f189750e821e72381c7df0296287c1348aa71b0e3f3c4008fdb2bda25cc0eb842d08763d7438149519972052c4a88c2317ee1b9c7ac897b108e20c4613956d0e82183c3c4852529d9254665c824712a2335c5868cda92a3052c50f82690fbe3d644b98f5d12a2358c54a8fcf1fb657b40eb842d08761c0e381882092a3) (ReplayFast.packedGroup 6 0x9427a4c043065e523c65543c18782118a7a3c03920d53bde1ba87789ce339c40cd818f1ded3cde30191f69e23045c0e94f0d842e063c0394d7d8d3235f2782d0d106f5395e1a990c097fb11ac28284a8947328e45fe8e569d3f02240438e9e9dd7223c44c48b584ee0c8c45a4ed38e661cb497e483d9d1639ec73e8e83107a3a12768c217220605c2764c1891d1139d6044834f064640c2733c34f06fd398613a82c49cbb23944324e5581ee46426d3c04d02c9252e00e80808dd31aa49f588b112961ba26d2d2390952003c6d1c015130935c63988d7094371cac50d4da18ce655921ebc06300ca0f5a35ac6e30d69366681382fc9b2f1cd41a24d95881e54ea6c8c4c72469363e338925721f611726c6c1810395362e3ee91669b0b03c47a380769b070dcc3ba4d818db20ec44f64d7f89fa14b26bec05d057530f616780e2984b283c01a814107891b6633e84ab0db12bbe3e687c70b4d2bb66be8aef0b622bb257ccc25187a16cc57c4d7d8b6e16d460d4b438fae2d0a6bcc61903a6223c4924d778e5a46226b5c7431ad533567b18cd52b6535d666a92d09ae719ec36a4759844e140490d4443aaee1d6438f425984b2110c22d4d7187361be43d24cd5885a33526b6c227085e254a627c407189d35aea858d5f127610b44b093a29ad31b948544d61884211841148c509abf554c845950a9abb1bdc20886fb28063d5417f4cdd87f240624a9c0f90a0240c249fc66d127e254c66e868c9aaf1d04586846106f256ca6aac39508c11c26ae187089aa701745744d518a0e14042878f509a9f0d44a6b4d4186360c440a54d3f8452023c08590629a7711a4024883e9a7307ec0f14cf380c243725fbc03b022a079c07781d317ee01d2677c22528e133ae28591b099d313fc8d84ce7820e01a411d911297b702441b580e2976f141423584a09587045410a81d295470484a864875807621d254cc22502f12a3e2338563090d28fe38d9520947306540c78ec8943719d439049f58eae1e924eac06d00d20064012839b05fa0c1437c82ba93770ab417e49b98eae1c824dac5fd295d1ace03580690d6526ce1908096936319ec66949a783ba2eda4cbcef91e2239d24a3c50d04ea326246bc4b10e3d1ace130814f03851a2e21489968aff0cb4818405f80be1fac53d405f8fea29b435987f1142a1f1452f8a7f0d16109c3ec80230032235c2bf85790b5e162c2e184291002057c02f927514ea26ec52d48d78c165472345c481092e1a2c53346b38fe21fac3ec8a5f01b6035c03580690046006435993330c1e18e44a38a39143628fc2d889a7133e059446b823d13b5269e50d85b10fb21f1c0358069004600644d3494781b61fc406b86b3266618e430787f50fb21f1c52f806b00d2008c00c89b513aa251c5618a8f136216c44d3c9db18ae08f421681c5133a059a4a3d3330c1e1f640358069004600644fa89b3039605944d38a990b623b7c7398ef7026a251a4d9d3330c1e1fc43ec840f134e26e42d8884d10021d0c67489b293eb4ccc30787d900d601a40118019047a2a64130816713ea072254cc9db134d27d611e860f0fb2276c20789a693b716c485549d594be26d435993330c1e1f640358069004600640c385b702ca200482788d6936b036c3f880d70d664ccc31c87eb0f8e297c064806b00d22a644ea89db136a04cc2d988d71dbe11544ce827093b71fac0358069038a09844ed49d580d601a4011801902ce0594130840f0395251e07782170492226c429906100ea000c0b946b38fd629ec50a87f9148a1f642d7880112ea1fd41d18a6d0d6654744a38a5b14ea295c60285452cc6299a4ddc61119d1251e2c592748d671f642d78a5f100225cc7ae8975129e162c213842919cd017e37287f10fea036c06c877f0ef61f642d7880112e63d744bd8847128e25d44a7858b0f86017c5ed95bf044e184435989f524ea275466989ba93eb2a8c66989f499cf1fc43fa80db01b21dfc3bd87c30f8e29fc4e289e72b7e49d4ae38cd30c222a8a671c7f100de01ac2ab8ce287f71fe41fd49878c1e261a671c62d0b59191e99e87fe87f70fec3234ce180da01ac3e587c307e5337e99d87fc99bb211414783090689336e3ab928c99af1cd41ca87a499ab0de422e4cc199a60c5c91646b38e861f749d3866f0e1656acad985070d6609e46604cd38e5e4972660c0f928f932fe3f092e0997713fc9fa4cb986aa545265ac18928e517163f585c496771ca459d4c1d8dea307249ec0ad1279175630085d4856f1cec15b4cb38e6e4a62656c23b1f5132ae075944c99531cb49d64ca781d2489a0b4c5fb02d132962fe92ce994711ec9f340c584360312650c06320b9327e10c921c993b0d5c8be4c9b82625312279c063284113c6279881509e13266357907327d1325e456885500ea00141624c95831e4fd47de896d0026000c99b4c91810e4122643c04f202131ae29d814a900f0e4c1c180e28b8b17144034c658fde1dc44164c61875a0f12628c10b2135313e1548fb4989720b41b782450842049c0f147638e625542133c76304cd311e223882d105e117c622c45d08930da49a844478892111c0714c438c0643c2620d0bd0f4530fe30f8c3ba04a33ea61ccedf1ce6062c77b4987930e4ec261bc611201930d6050952a9867037406f8778985f023404984f6985b))) (q (ReplayFast.packedGroup 6 0x8ec28a8069020e4c3c1ba8829237a024c4eb8e990f2a46dc3968778a34717b47e84ce781661aa484088b111b2339c38087051d224fd47e84ce78f06275c1a891a30a06143c7498e9728e6001413c8e8506da339c9de8e52a8e71e0c3548351058a424c460837ea8bf1e0c354942128b70224043944d9d0a512620c8e7ca8430d44032898510de40bc139827912560c84742874f08321c0420a93c0a6fb1aa481f937ca7eb084c9fa852528924cc473f821504365082a24c51900de1aa49878e8504f242047e590550646213c74084cf1d1a488ca1ece53281f0bbc74453f581823a4c65c8e8f281e50f49fa8e8aa87b089c10f94219d2e17b473e540f88ea14643c184cd0e0214b48d1892b12054fd67498cb91d1e1e0c1a893f51cfa087411094059cf650062ce8e96a7eb1aa406085ed1d2e106474290811162241446c85310c2a1d4a81fc001001a40fa9f9c08b09fa219a879ce7b266a43ca9f3cdc9102d4f1e64c8e88997332e435384ff118241d425353bf9d0e0d5407c8f6f1d064efc9e2c2d71d114efe74383550f0a03e4740803d277b01dc42b88c306fd4a361728e889933326473f90b9024239f410f921588aa3a2a64cc2150436086473e8e971d162bdc0c381ad0b3a394c7478c9920ea214c9f94c9988323a1445b88c119323a0c16b82dd1d02483e9468e869933167420c8e851d1e2bdc0d68e53030e165c2cf808f00d6372464c8e9b237a20a422984171d0e1f3c1bf877f241d326664c9363000e48529d9d3e91d1d4d6617d8e8892af0d8428184af0b3a16443528e971d2a206c113875326b224a44ab53b1835a3a229bdc6af08ce143425450ed8b3a542474b85410a1e206c11390eca51b09dc995510b81f2140c3c2852ea11f442c2d64ecf8d764dea501ca0b14051ad639a83912519179e5ec85e70d693a8e7518ece9e1f163c2c287ce9dd316542cd82849ccb3c3c73281931dd11ad633586b495f303bc8474aed95da2be2598cae516614ebe2d087ce82ff05fc0e453ad8c1a13ba8bbc0f322ee35fa97cc46725f14eae27f86430a614e8e100939aa73f143c49b530581ce4c129cdc05302cd4e466bf870511fa23d425b538b80b6059a9bec35f10cd4d169a28348a2c308748b04d73a15e14b25d2c1df29a52dfe3aa8d7296ef411c27980130941096e12d866495bb2b745d2813316ed2b96572957b16fd4dde3e5871908454dd6147949aa01f151480785d8a6e718e459380e2a6e3158c58a536f8d1233da9a1c033093928663ae934293d7153c6ec49d793d648bc4eb49eb93d64ac42138a18a6db024c048919894e31cdc53845678a8a04c42b34a718c12125c61749d794ee4ac450c89d70dbe1b9c3728a6b14e219cc85e842713d54bce39c9536967748bc04889712bce052c21f87cb16764bca9a2c01b00564d129a4c0f911694d1e1c693a4a68b0e4415d53438fa63abc39887a30f4a13848e54b2781aa0344049808f164d46d639791b4a68346dc39149d794fa1b7c048808f13ae4eba99ec73726ed4cee1918e86a66f3a043448e8ca64706dc04052ff836e0582492c92511ea12d2979c0d501a6024c048938aa5df07a412552e58aea1272958c091011e4ac2882d10527a9421e8439080a5031cdc94052e1a59247bc27a52dd8a861eccb2e9450a59f1cdc34d52c18c12125ca2d8cb2a5671cec7b952ad89f213d424084b125814aa601a81e12bd54a9e39c92aca533024404991a0a51b0aa41a248139026171c333528b866a229a941c7d30fae31cc3718c74a4f3079490c527383ba3fda105c81304d2082a938c807272149b603c926ba20e2eda932c5b515f5497e1dd8d8aa4bb09a43305247862e4baa922c42918d91e76213879ca483086ca2f523d814a0d2a913d10700f1487647388daa43713fc7c78bb6a43303b4a028bb6a3ef088ca3851f581e643128f5c63523d547c6687953d19ed47b62da8b1f0dce2c625d5ccf70dce33f25becbab02662df23b2c7650f4947863dd87bf00d601bc2d451c388921e8a8d4c76118a12a3e0238a8e88670d741e8843305913ab675692d09e731cbc33d87209df73cac77d83d11e714646337873f0dca4d028bec22911d5459e203953aa25f102c6224fff845e08a4a754c45887e5954a978c451ffd44b620d92112ba5444e2089248988b3114aee510386f224fa878c6692cbd43be3ea91f48bd311ec2f484cca1bb111492450db887e1172868c73d27b1430607890caa17b0ab439c869ca177040c13850ab8c12125c2bc4c21984200d2224c5230891429e2639504a14b1fc431b882e9d8f1cc47634b33846a2cca845c7ef0ece1b52839c0f10f0e399a835c6410499418e03080f1069e21b282ec35321dd413e78290caa0931844a0750378bf6181c0f150318a9e4a0a815d3830c0616fc02d85789fe31cbc18b8421083a1f2c093950d0e493bf62918ef6967719ec59d4ea39fe23bf475150258f2e5332810c7370d45406608d811f0be5401629c91f09ff702441b78c509fe307c47514e9d83e2079c74e4fef86ba0b227f4c6ab1b493ebe355835d21b53ea638d831e9edf1434a834527807e11a42938f6d81ce01da438c21901ee21c27b0c7730eee148c4174f5187fe0b4417f4eb38dfa4b72751ceb303ce3a8a64cc2790a1a326277ec1ed1df9191e323878e84a303a40f894672352) (q (ReplayFast.packedGroup 6 0x39ec115912318a214747498e912a323a1c07c87871afd0b1e74193591d321aac0dd8e95229a3a34233952b1d2e142c25488ef2072420474288ed1f7a1ba416383d11d123a2c17782f5045a3a044ab8e86858f0b1c0088a9883771ba474193591d32275c0818069223e3a3421b8e930a2e06ec7478467107a3a149db836f1d1648a48918e971cf6142c1e88fae907b3a0c9ac8e9903763a3c355911f1d1a420445888f129a110de88f86e91d064d6474c89d7020601a47c58e8f0a424c34742835704f250d40719123045a08a473d8e8b1cfa20f41e88c3f086e1c0435288190ef950d63748e8326b23a641b48e8701f21e1ca07827906ae3a34740933700920c8ca839435053506ee74186e9261a3a1413c93591d32447c08181bb22da02047409337004200dc99dd3df0d4a420445488a11d120a6c17a933a8dd31ba488fc1bb00a2447a374d3591d323a0c74d9589281e1ba2ac4d3591d321e0ca8d46e99d024cdc37454419d0e50b617b8e88a337466c0bb53ef895e11b4746530d8a42040c0348091276e0dbc74580e322460d741148e7b1cfa0f44869888720725104ae0495786de024408180691ff63a4caa880e28bc73a6c3c2850301f21a941a680e112ae39ec031822326b63a0c1b586c91d0a4da4495874f0ea61c1440d8e911d2e178c986535b8446018c1e88edd20f2220c849801105953b76005800d1db93f263c280f9069a0dc41b68e831d0a50f474090811f92541a4abc4ab12ad339e044827927dd178e18487491d36167473d86a50bda39f49ad8e870bc602241a68dc919ce50b4749535b869a0d941b38e831d1609e41e88c3e99cf0874031895c987f0b2c44290d292bb1e14ac447499d360334281850d0a1e14247498e8f1d2e3a442c48e950e9219ec98547498b123f4495c861f0c5a3e447fa89ef0e9230fc69740d99cf6089474b821d1cfa1a9413c8e9526b63a2c1b38e8706ea3a6c3fa80e101b2034c6e485a9095657fc8d18e910e0a25747408281006a049c7dc8ce71d314d6e1a680cd04460f4416588ad1f7a05dc9ad81870102394aaffc6a5061203640698dc90e021dac33d8f3912ba286c3e78e81141e45e2730c6a5069a014402e8e531d024cd407990cb109e4154aff8e8506d6398474155ff9d021a94aff82cf1d0555beaf1824ea65f39ec1f48e8aa05f02243678e8f00ce1afc74c80e5019e032c06680c7265e394c08381032b363a4c73f8e8709fe1e1c1a78323205e0df410d88c51d2e2414ab793ab1d294cbe13b828f0d9e3a3c35f8e990d4a039401e8077239e213c42888571d224cbc45088c31d0e0d3c191829b06fa4cdc3c384cf1d254cbe0868e93265e13fc2818e8f0d9e3a6a997c10d1d2600f43529603265e3a3ab01c1091cfe039403080890d9e3a6c1ad8fbb126e39ec10d9400abff09dc1ab82c4abef043474984ff0a02500474755f3820a394c01e81091cfe043474980e5019a085c0c795f31d0657dcafa82d3079601d482090c2abef03940828e53021239fcaf98e83031e085c01e80cd2bfe3a3cafb82d307964fc403a55ff821239fc0828e53021a3a4c0728c94abef00cc06784aeabeb372427f85011d1e3ba474b55f3831e085caf7d4172bdb3a24af2c4531d15578e0c3818f2bbf061473d532b869e4caa89fc2250442086c73d8e7d1cfe44fca9ed53d1ca557561b88dc9005e049caea87cf14521fd416955d5805e0dc436394c505a5573e47394c51ece3d5474786a5094d436628090d8ab97066c86655c39d120b5c74053eb8b123a529bdc35f020e4dec7478513241e4fac3549564a41f01a445488ad210a3ef40bb817307a24c1c7448e8b011e0bbc119930f1d02038c7428367241d4fae9f595c1a81e3a029bdc35f0d5e57049b3d36726f651cc74855c191da23bc7de903902e656b600882c495e723fc47d906115e51e5e77886a50d561dec3cb8e98ab3701a408280e2ab0708641a98936aaf753348128795021d55d6044835920f143fe1a883571d0e43fc7425301a2824c02ab9ce8907c239eaa95d14d1d1a06f432985891d1e040c89a95731d2645b4740952b2ac955ce7c8966728ad55be10b94aeaadb163474a556b87d23a0aab2d3591d31554613a835109fe019c07c85230a3a3a5c748808b2aa239fc10d90792abb41d45db5551811613fc0338bb711de41d481c90790586089411083cb1cf644fc73e554789521aac74c553d9d0e03e401e8077109e239c9df8e9b0a3a2edc748553782064cc47299531807a549aa97d37b0d5e23bc81c93ea88b31164744552b88ce13fc250846711d22374a51552781e601daa88c3531d1506ee0dd8e889f17275c081806909fe019ca93800f08d63a44a9595110a3a54bc3558e8306e6038c109822f045a3a5c745863d1f16546aa97c4ff094d549ea93952b9d3632e4a8d552789fe1284a88c9d7020601a427f88ef20ea40e447f95272a323a1ca889514aa4f41d447f84ff0a463a5c31e95152a373a1ca8cc2f51d11545607c87870a61544631e8e97045e038c1a6836f06e63a1474182790d560b12a83c32306f954161f08e88a9df143425354d7835e3de22f4c51b0bd153161ee8e88a8630224a1854af8b1a39eaa1ed47d287952b6357850d20ea424ca55c4a9291f00549f4548183823a22a3ec0f906be3dbaa39c4cf1d192576191895ca7eb) (ReplayFast.packedGroup 6 0x143c2838e9b05ee3a42502c8d51d060d448594753849a3a2c1198e7d010e08b473f80ef04763a5c11b8e7b260e58f44468e9911aa3a0c109850b28de28147de8e8710aa432cb1f424d911a3a64126944085ef11d4a53424d849a415c73d822b1cfe03bc1188e7d010e08e474b888d1d32084c06f80cb05ee093c31d854111aa3a0c1ae806504261dfc3ca8fb31d364e7c45e42f7849a415c73d822b1cfe03bc1188e7d010e08e474b88d51d060d740328213112e227449b8c970a161a94b168e8e849b415c73d822b1cfe03bc1188e7d010e08e474b88d51d060d744468e9900ca084c06f80cb05ee1d4c74d87950a8218ec2c88e8f0a1621b444e81eb0499415e4468e9901be032c82b82f70ea6063c74d91391cfd415e46a8e8307a20d744468e992c6a415c73f80ef289e47a48e3563f85da3a02b1ac8872072235474183d1111a3a641099417296603c48e3ce8121670bb4743488d91aa3a0c44680ef1cfe08ac114822d1cf639f474583d1238e415c8598fbd000a58be42a8078a38f22340778e7f01e23a1c06f80cb05ee1d4c74d865d0f31223644688d51d06084c8e38e8f0d563694a6cc35d1d1658f4b179041a08243328e3c8d51d06536474b888d0426471c748808b2c6a1d4cb1e8e8b26ba424cb1f85911cf558fe1ae83d105860044441563d845a08dc73f818f1cf558d68e38e910116223446a8e8329b23a5c866884f10a621fc9ae962f1d15457673e930722b9471e23a88d51d06536436f80df25923f0c35284cf1d1a00fc03b884f20aa420474291c71fa2077c9b051c78cf61c6c36a488da38e3a6c05b94d91d2e142c747888d109e141c7488077007e51caa6cc8d51d06084c11c823b045e39eca6c8e8aa38f02dc06188d51d06084c287960f1d2e08e411d90f31d150b2606188d51d061aac28582c91d2e08e411d8e7b07a23a2a446d055111a21fc06188d51d0658d43529081058a0b247428011238e39ec1e88e8b045a25b473f51c78426037c11882391cfa3a5c2838e9108ea1c6c8e384ccac6b21fc05b88d51d06084cb1a8e8b2c5a3a5c11c822f1cf65366a6c8e7eac6b08b411b82331cfe39ec983896cac5b141cb14d2c91d21235610988d52c5239fc21b8229045e08b47298e7d1d2e3a2c17b80871d363a2416e82d71d0e3a040788353007a33cc28585071d1e3a4436792c8ac5357cc46a8213031e1d4c0778e7b1d1208dc118823905ae0b747458e7d1d2e3a047438353010e00f42c88e8f0a1633ca46ad5ff11aa41b607a80f11f5339fc21b8e5291ab58b410980dd1d120b8c17282d71ca63a6474080612c5241b442b8e97118658d4745835326be3a4446a8e7b045639fca67906726763a141908e9b05063ea246ace8905c658d41728e9920da3a5cb16887f11aa39fc114930728dd58d6b16887f2c5f084c11b82331cf64c1c0b9562d909e58a4af9533b86aa4ceab14d5ff2c0b03c48665057845608a473d90571cf94c36a628e8aa0db08e411d822f1cf6235473f4ef1a9a23a322bfce950ea6394c10984371cfe064473d8e8904620b8c17a82ef1cfa3a0c7438e81010e01941ae80f50afd0bde17b87539d2a4cd40cd822b1cfd0bde98687531d3241b473f822b045208b473d8e7d1d163bc47448e8305ee58144c4506da61a1d4c74c8e8920da50d61728e82a0db4c340c78e7b0b223a3c077821300c208dc7458361046239f40439079212641d48d286af20d94c36287960f1d2e08e499a47538426037c065930d1d060d7c35494351cf64cd40c78e7f045208bc1168e7d1d2e3a2c043881b07a20b2482f88b101e6236474987530cba58663bf8540a86b0d7c109822b1cfe03bc9be530d80c201c41098ef1261a39ec118822b1cfa39fc04380ef126e3a2445e9434ac1f14342878e8f2c07162474b506d8b223a3a778cef1045a39fc836818f2be70b1c7294ef1858e394c77880871cfa08a473f818f2be53bc67298e8b06c2084c778818f1d1239fc16e82d7045e3a1c7408e9701e200f42878cf29de3394c74583612be639fc114822f1cfa3a5c2879603007a3a0416a8ef12c0b03c47435603845e3a5c287836100c6084c82c80f12bff54ac74355f391aa4a3474c506d858e08ec74b850f046639f472980ef261a324246ad52b2be63a6c72980ef1d16084c06e8e87209e0f2c46a906ca09f394c745835301de4f14740803d209e0c841918e8505063d9c7aa831f1d1e1a9438d91cf1d2157ce72980ef1d1654ac74387831f6623049e288532b13432c740552b85ba3a22a1ac2dd1d0e4cee3c1837e9de3021c1098ef1218d4c3606f80cb01ae394c05a835b06c20d547428e8b1d0e4edc11b82331cfe39ec983818f05aa508c740511f86be13ec28f85130a321d4c74b8e931d2203cc9f986150a6140be0798cf29f5f0d6c74d834f1d0e40bcaf94f8b818602d41a6846b1f161a943ba8e81007a502403b4f8b816a473c778c03d2b8535fe1a983611d0e3a6c086851721ed30fe3558ef092af0424891483d89fa11a425b46e985c23a1a173c2df05ce3a1c65c8e98886f06ec163c2e31d1106ee9ac8e9902063a0c37481bb1d2a06f48a682c71d1e4c347cf916d1d0a008401b8e81266e09e499d42c783763a54a958e97229a3a343748e8326b23a644eb810300d21aac233850b095223bc83a903911fe4204742836f058e)))) (q (q (ReplayFast.packedGroup 6 0x43fa88dc60f1b92527c84b8e7d0222048c2ad85910b263a3c3e7911b1d2244145db511ba12e00c4a4f911b1d0e447474d835f05ba3a0a88ec51d0e2e4d8288dc355069e3a6ca528e84a16302fc1138c9907be3a2a82bc21b21b12366354835f058a22c448288d9223d35fe03180652ad639ea468c5030a1a14247498e8f1d22024c4b74435903239fc10b83cb01ca031c0dd8071031e043c74483dd1d1635fc21a88d110a60b5cac44fa98446018c502884f001624dc1ae83532bfe3a0a733c03d187b0b547404af38a060d8483c498986a210dc73f80f50a42085c03289850d4a12bc964858908ca11b47488e971d1a4d7c17d88db29463a624c2c35101ea085c13a82c5115a40e449485891d2e14049e986412862022c7428e910e363f442e9861891ab1aac17d8e9891433a0c13a8e8f27d222c447893628aff0da484d44f381de066c03a43438e7a127ca1686d6866722c482a88f1109e12a400380788593041c28a807d1d1e10dc73f806903764d6474c89d701c6546474380f505924fd41b9836f1d163a0c74282190d5642044569093113a23041278e670c765862164ce991d1e3a6c3538e8700d2041c0dd89d701c60d341648bdb05b20b3c74283431d020c8c60742c99d323a3c74d86a70a1a10dc73f8e8701ea3a0c36b940f1b4a2c6c17f8217035a39ea0e0c4f3094101f603e847508da13c403e8021020e02040e093b11cf5070603e8589020e0084040843702d6103c0e3407d8a3e10dc73f806903762ac42c4859d1d2a39ec03e8e830d9e1b0c74d8e9913ae0b240e08e93020e30f20e0c50303810b260dd834d06aa0cca0e0c21700c62814321878115e614c203ecab1086e39fc0e08e9300fa15fc74c86bd1d360d7c164457f80fa0704749851f086e39fc0dd89d705920d341a88333ab363a1a164cab10d4a167473d821705923a2c50294311922513203ec1c11d2610dc73f859d1cf6085c2ca8ab10d4a01a46e4850309fa3a6c74891fb01260b2474591bd00fa5782164c3d1296e3fba0e0c4371cfe147c2ce8e7b042e2ac435280690376041c0e08e9b294e4fd474c8e8b13ae0f44071817706de221c74281eba0724f320e0c4371cfe39ec10b937a8377070474981bb0a023a5c1648e8f27d6235474181c11d2606ec2808e9704763a2c11c8e7b07a208bc73f8235260e281432181911da106ee0e08e93140a22840dd8e7f1f52394c2bf8e8b046e08cc11d8e7b1cfa4c1c74b911b06663a540f590b086673ea472994811f52394c0e08e93037639fc2bf8e8b04763a5c3208a051142415c46a8e830426032c8b680811d02014413a94071d1a2614743835f05f23a6c74c89890665446e82b81c11d26281446a8e830426032c0c38ec922da0bd474094071d0d15fe0e08e93140a228482b81bb1cfe0b2474788d51d060194109835d10da227488d8e7b04723a5c320824f0b2215fa88dc8d51d0607047498a0520ae084c1ae911aa0af07047498a0511aa3a0c04380b91cfa08c41198e7b26b63a2a7d4c1bb1cfe07047498a0511aa3a0c7d480870002002c73e8231046639ec745818f229e48227d4c1c11d26281445088d51d06084ca6c8866837707047498a05114223547418213037608a41168e531cfa3a2c043835d10cd281607980f71f51228635288a093130b24747847511aa3a0c1ae83571d163a14119823b29490cce0e08e9311aa3a0c032821301ba3a44234852b11fe23f447d88df11ea24dca5184b706ae0d4474087011d0a3a1c13e8333063d22861648e8f0382037c25792c908da13c2164c1c11d260b2473d822b1cfe03dc27f82311cfa021c10988d51d06019411b8e8b06ba24dc47d82391d2e190429542c983823a4c4508e7f01ee13fc46a8e8300ca084c5028e8b046639f4043898921aa235474183511d0e070474988a11cfe13fc07b8c95059126260e08e93114239fc27f80f7192a394c46a89891d05367617d8ec8940b070474988a11cfe13fc07b8c951ca62354741835d26b6262635595649143070474984ff11aa3a0c0dd8229045a394c73e8e8b01e62622126d11d0a8107060e08e87049a0b26a8c8e528383093472988d51d06037c06582c90a8218144508a0503823a2c74482ef035a3a0473d83d12965070611d8e89086e07043304a05830e235474183510426037c0658e89035a483c73d48a181be032c16485410c0a23547418351140a3a641268e5301ba3de4040916d266e408400f8021006e3a0413a9057058a22a4450829b06420c8c742831f0e5a13dc38d871d1d361c1c3c18d9ca0af1a94355915c8593093472984371cfe03d446a8e8306a2281474c80650426032c3bf940f1d0209d482b8f7901024cdcb08802114d244e446088bd212624dc16282c90d4a45767bd8e8ea27339fc07a88d51d060d441bf505791aa3a0c1268e53140a3a64a078e8104ea0de417f84371cfe03d41a880650426037c0658187035a39ec82b88c11f663a2c119823b1cfa3a5c0439079241e0b2428382c51d1e42ce74886a52591415e46a8e8306a2418484982c307a23a2c119915c85ef142c17b8e8e940b09343a9d3591ca509361268e8b045a08dc1198e7f1cf64c1c3a9888d9f7a25b23a9c88d1d320934745823b1d2e58f4119822d1cfe03bc3a98e8f05ee39f404388d51d060194109885521963a04502886c85ef) (q (ReplayFast.packedGroup 6 0x9e49d980b901c244ea092c1211cfa02e41a18e8706c63a141b28e8304f20494070807f022200c4842888f061e075438087050ba6133474843438e323a3c1a18e830172038401882cf095d1c661a18e830e3a394c03081211cfa02e41b58e8520da0494043807f0a1a21bc461906d116a4cec38c471d81720d0c741836b1d0a41b445a82d91d010d0e8368125017203840908e7d010e00c41a18e970a1e1c7472989571d1e46b4836886692af41b43578867a80e570238ec12500ca048473e808700fe41e483a886f20721c7474786af29551c7609281211cfa021c03f80b901c218764338cf30d4a0dfe01f93ee86870d0c28691c6868741b40928065024239f4043807f20f21674a568e8e824b02e406681211cfa01fc01180290166088410a821f1d2e39fc74591bd086e0dc474d8e531d0616747b78e8e8173048473e8da31d1e02e41109400817300a401181bb0686038c0928e7f26620dfc74d89571d0e1e1428180e5220a3a2c05c8e83024239f4043861d284104961bf8e9b20ee049230ecda31d1e0d0c01891ac824b048473e82150686368c7478031235a02e47418065024239f4043807f0052008c0dd834301c6039443688931b463a3c30e8e91024a048c08880311b9250c474281d50ba6133438e93ae9b470dfc74d8029004606ec1a180e301ca02e474181211cfa021c03f86af0a1a43fc73f82152472368a87fc0e51faf10dc7b78e528c3b0dfc74d85090052008c0dd834301c6039405c8e8300ca048473e8087024601fc088861d1d1e3f5c87f8e968c3b0dfc74d80b91d061abc97e437f824204940918dc9261a0dfc9bb87ce86ff18741a193650ef61dfc0dd812102464c3499b8e910052008c07180e51cfa01fc088839f1d0e0dfc45f888f27aa167c74b53659b9204840918125261a4cdc74886a523f64bf474753378e36108a986c61d068644147458125024604840188dc9156e1de435291fb1d1e4bf4748920928ca133297ec029004606ec1a180e301ca02e474181211cfa01fc2828da5042a39fc21b84a31ca51876014802303760d0c07180e5220a3a2c05c8e8300ca048473e8087024a048c03f80311b92206441388290f9e3a5c11092fd1d22141c2eb886d1252187297ec717241143fe110886d11264f521a1d0ff01723a0c0908e7d024a28148ae8e931d36144c28a85111d1e3a5c2fc8e910d5e175c97e8e5301e23a1c1a18d04a5fb3a6c21b8e7f01ea3a1c5028e930a260bac4508e80a1ff13ec8828e8b00fe43fc74483df193143fe27d80b91d0601940908e7d010e01fc436886f20f2224c81c907521fe3a6c97e85191d1e1abca4784fb09514bf60908e7d010e01fc27d80b91d060194436889321fe3a6c83c907502223a449ea8e970a3e4d94747520f88d612a287fc1110a46147487f8e96a41313342ff85f2a38f1674747515d804600a40dd80e5140a038c28b8e929b47368c2545105824210b4091841ea0ef048c090850f0a1a3a5c7eb8e8e817354140928123005e372416980b91d1e28a636486d10f9d02e66e48125024600bc16984bb1d361a940908e7d00fe28a405c850d0222281474985110a2a3a4474b846b220a12a205cc2c70172394a514cdc9024a048c01782d309763a6c01180290376038c5148e5305ce041c7494a298052008c0dd80e301ca0494091802f05a6048473e807f01711c6674c86cd85b63a0205ccdc909763a6c28686a5010e4f1c83b407f805e37241a680b914523a6c8ae82d300fe39ec0918125097501fe014834d004606ec3668a291d3600bc05c915d05a61da407186bf1d321d5435287191d1e030c05f8111238e01fc7298173031e129c7448e7f11e20b5c42c95371d0101fe21b82e305be041c03f8e7f1d0e3a4c7648787163d471e1a6802f0172457416986a50e323a3c061888911e2129a8aec0b92a563a1c1a9930c8e331b3405c8dc90e323a4488f8a291d35447e017931f0e2e27fa514d11f01711c6605c915d261a0ecc3668dc906c20d6474d8e850e3228a288bc0230052041c88b515d89621b3405c834d005e0b4c98f91398e5a487a366c0b90d9a3a6c88fc3552bfd43fe9ea8e908efb447c0bc46cd81720d34088802f0d9a1484291851d1d1e3a5c748877d05a60f2c87f8e7b1532447e7df8bb6a1ff00bc05c834d0efa0b4c09083e927d91df636685211d1e1474748846b0a463a5c05c80c3022200c400e80230052372435284a911d2223caf093d5097604a473e439d873a1dda366c029069a008c0dd80e3017200c400e802f1b9257842ad84bb05a61ddc3be839d089a544474344bb8d8e1b3205cc34d006200740118029005e06ec741835f06ba0d441ab8e9b1d163a1c74290ff1d2602e49aa80e32b3639fc72995e1083212ec18f94bb070a3a0497e803d1d2e190406193e489773a0c1ab8e8506ba3a2c20c80310052008c00e95e106be3a6c0178dc90e3212ec74b855b2b3e167c09544bb9d060d5c742835f1d361c6c748835d1d16106473e83511d0e00a405c802326aa39fc87f8e93018602fc08886410bae4f54a21889481733a0c1af8e9b0a3a3a442908e8f08d6148c74b802306ae3a141a88e8706ba3a2c06180bd01720444018801d0052578420c8e7d0bae4f54448889520ea23e425d870129763a0413a883b007a394c17c9546a1ff0d7c74d81bb0a2e) (ReplayFast.packedGroup 6 0x4440ed8e7f208e25b476482e31ca5076e21b8e5305ba0d94743906d017239ec1b88e8b04460dac742808906e63a6c06681711d2e05d473e807d1d1e01fc0889047030e4cd489a93bf03b63a4ca708f7c85bb05c474b81751cfa04a409380b91cf601fc088802f1b920b2c16e8e9b0976260c16983cb1106088caea8e8a85bb0b741738e5300fa3a3ca9593be85cf01f41738e8e85bb05c474b82cb017239ec011802903763a4c91485151cfe038c10b81071ca6063c03e8e8f00fe21aa165c023005206ec0728a0501c61454749417185ea3a0c0b8906d2bfd05c60ba8e7d059605c41e5802f05ea3a0c1b882d308323a1404486a5017239ec112807d1d1e018c03f90d482e30bd474182cb06e202e473d822502ea39f403f811102e2220c044834282e301f4747906d22ba05c474386d11d350b2e17a8e8300fa3a3c011802903760b2c16e80e5140a41b47498e870afe0d9474d81710da31a9c1708e9885bb3a2c16e807d1d1e044405c8e7b05962a6444488f120c20bd4741822502ea39f4093806300fe00bc4419575001e3a14254836b0d4a4a8c16942dd859601f47478111017239ec54c888911e20bd4741822500fe0b7474384a120da003c44142cb85ea3a0c05c8e7b044a01f4747807f079654ac7438e8920da0b8c16b8e531d0200f403b8859059633cc47886a528250bd617a8e9b0da23a1c05c8e7b022226141b38e8b07a2437c8988a98930b1b44743807d1d1e0bd474d86af017239ec4c2817107a257b24c2c07d1d1e0bd474d86af017239ec112807f1b490bd63688e87017239ec112807f02220da48ae898311060bd41e88e7f08ae3a2a4c1c1751cfa00c44c142f58da23a1c1b4915d017239ec112807f0222411c0c78ec905ea394a368c0b91cf6089403e8e8f00fe044483686d11ca610dc73f94591d3226146ce9046930b02244c28e8499431abc6d2498582ea39f405c8e7b0222106474583d1244a2a62368d06d017239ec112807d1d1e05d473e807f006236943578e9b0da2260e044808b1d0a3a4428e871b03c21332368c0b91cf601fc1128e890222411c441818f07a2485473f41758052008c05c81cf00620074af08ce682e301f474780b91cf6044401180290376039450280e31d2614542888e9713063a4203ecdc902ea01f474186d10d92567203ec9851ca605d43528171017239ec1e8807d1d1602cc10e816f1cfa1064742908120aa1b2e42790cc80fb00c40148023003a02e473d817107a23a2c03f81750d4a01f465081bb0d963a1caf0896f1d262814a188e850832339e2ad812a8d9705d476e86c50d96339a76ed06d00fa02e473d817107a23a2c74d945f1d3205d436086b919cf00c400e8023005200bc6e4959e99430d9c1b68e871d0a41b4a18498582e202e473d8edd1b4606ec0ba807d017239ec21b8e7f042e261488b8e93140a1a946e48e8905ea0bbc17d8e871d023a64a03945f010e3a6c73e86cb0d8a3ff24c2c6a506ce0b3c1b68e871d063a148368ce680fb32847298171017239ec4c2807d1dbb3a2c1e88da3858e3a0a03ecca11ca613ec0ba8023005206ec03e80e3261e0dd43a4407d820e01f474985011d2d26166508e53086e39fc0ba86a5017239ec00e818703223b240408e9505ea0b8c17781072c1e3a1c7418e811d26261474d4ca182ea02e4018801d004600a40178dc919424cd4b078e9b0d961b14acf4ca1994202dc8664ca18222030405c91731cf5234605c8e7b004600a40dd88d082eb00c40ba84ae94533ef4b1748d1a382043474590f707a23a0a447c77f0f0a465c74d434388323a12165c07f1eaa3a140448cf282eb05c41e580b91cf601fc088801d005e038406784fb0a3e146428982d31d2e3a447498e83044a022c50283d11d163a24823818701021154729818f1cfd05c605c8e7b00fe04440b884fb0a3e14642898e971d223a4c112808b140a220a0b8c0b91cf601fc018801d037612bc35282cb1d2605c47298437222e041c73f8081042e0b3c0c3919b1d0505c60b88e8705963a4c018855b095e02e473d8111037637240ba85891d2e08940bc8fbd0686061c0c78e7f266219742a091bf04e10d0e83686a5017239ec03f8dc9192e3a0c51486cf024e3a6c73e850f192105d60b88e8720da00c42ad8fc30172169c99a904102e905c61658e93006212bc0118029037605c4086896f0afe43ec3a442cb806212bc35280b91cf601fc502888f1d2e162474a89571ca623440ba93351d0e221c7de8343207221547418075000a0b2a4abc43700fa064473f48d1911e3a5c2c480b902ea3ef499a88551109223e5028031095e1a942ad80b91cf601fc0888dc9044a140444180871dba39f474181271451221683690cc868700a40dd8dc902e20d9487b896f11a20d0c749471d8e3a01da433d2210e3b00141614175817239ec0888589266a05d238cd03f20bd05c605c8e7b022200c40b8836506ce0d8c7418e8b1d0a12bc35293cb110a4f320b8c0b91cf601fc0888023005206ec071959b01ca04247298e7f031e085c0b88ca11f7a000442a8074873b54ac741434389fa3a6c74886cf223e0e720eac2d30796434a092c3d1058502e605c81251d360dbc1ba812102461092092c0b906863a1c1b183651d0a3a0c09288a903aa1a9484041d5824a22a405c83431d0e0d9474183631d0a))) (q (ReplayFast.packedGroup 6 0x6120bbc2d71d02215c461884f116601f41ee8e8b02ee39ec1f0895b0596086473f4177909e22cc1ee8e8b05ae3a0442b88c310fe088c16583cb02ed0b2e07280cd05960b4c7aa95f51d0a4cc4a678e7e87bb033416b8e8107ba0b4c7aa827326563a12389d5c30dd300f4368c0e500ed1afe2d7807d030e4cd484b8e8889af0d44836807d0376214c84990cd10ce061c99a8459879606121f2ce8d007e223c8bb962886c739ec11190f285ef3e0c74641bf807a0d548368f6f00ee3a0c427806d116606ec1aa830d1ede3a145ed8e8283633a6428b879507d23a1c8368e89037e39fc1b180cd020e394c03082e51d060d441788e81007a06c474a819b08b243343bb884f10ae1c0445988c3061a0f947428e8b2af6465c74881db1d2d06c60838e531d0203340df8e7f0f2a145c40282f708f206c474744798d7a3e04a5387770dfe11e439586a0836320141a8906d00fa06ec6e484d70d4a1ddc37f8675036239ec0c78fbb2196002c8aa41b1836206142c385931425135e13a835120da01f40dd82c520aa213c865818f2bc639ec1ef8e8b0432369217bc2f71d2e02e4a5744599d321af474786a506c6041c72983e91d0e3a240df82e51d060d4473f906d0336433464b8d4f10ae227406088c309ad0d8e7448e99286a3a641f48e871d1206fc73f906d0f2a01941a882fb05e2394c740803d04ea0d8c74a819b2196213c42b88b320aa230c16283e50d4a3a2c8cb932b1d2e3a140ed94cd1d210d8e1a881bf1cfe41b43ca85170a82194474b82f706c639eca278fbb28b63a2a1b1c7950a2e1504032807d0376372403581b1030a11641ed85871d0a3b3c1b7836289af0dec215824887cb066c833842b241506fe3688e95021641b43ca8517037e0f94742884f11661afc741837309ad1b4608587950a2e44da1f2c4371ca6042c3ca851700fa37242d790cd00ee4cd401b803f007a42e47468e8107ca0f6c34c91a72706150235fc07d20aa420488086a5079642e473d83d11d160dd43bb8701193906fe21b8e5302161e5428b81bb1b9202441b78ffb224601bc74781bf266a43348838bb71d2253342bfc6a5099e3bc226bc1bb00da1afc5ed82db0eee3a14740870106191166044807d037616340c28e9707960bdc10d9094886b11b4a5343638eee0d8c07143e9a85a3a621b1d299270e172c37f42f585c6394a173c07d037606142ce83cb21be3a5a171c0ef1cfe41b422c8e86859701847aa87751d0a3a040448359007a4162164c8b305960b2474242cb8a121ba4045906d05963d541f48d7f1cf624dc10e94488597239c35286c3241e3a3a164c7050dd20c3436641eb837601b442b88c313ae038c87b83731d0e3a6c836933a83b7086c9af41c58c7e093a0b8c10d0afd02e673f8e53031e05c405c8e871d12579405b80c100da05e6a0b8e8282e305d40dd817106d244520bac07d0056006c016809313ae3a4474c85051d1e1af49f040b9831e02dc060807d037601b40378e831d1e25a4a27850507963a2c74890cd1052215405c889d260e39f4ab7863b02e905c673f8e531d0e01fc0c780b7018213ec0dd80e302e23a0c0bc81db079610d40e2863b0ca23b441278e950006226c42984f2838b0f2c73f8e5300fe05ac06084fb037618e40e285d3260e39f485f90c283b7394c03f818f209d071627d81bb1b9218e4a508e910a0a3a3c36785891dd20b4c0e2877a82f339fc72981711d0613ec03f816b1b9220a40bc94c903b6528474885051d1e1b3c2c48ee905a646140e2ce95038a4ad49698a0283b74c1c0ba8e7c82f306ec120417180fe063c05b80c1018601f40dd8969289e0f2c7458171260e39f40ba863b248655bc8cb889d0d4a325a0bac0c12992174c85f896c82e320a427d81bb01c601f46e4841701723a442828e8f02e253242ca859b0bca47ec3e788170e264f720b8d24317e2465c90891fa817352845f8950c80ff0dcc1ba8e83289e3a2a03ec1bb1b9200a40118031017239ec03e8e8f02ea39f4093812900fe13ec286850b0a0a13fc74d8e971d223a4c2f684cd0e2e1f3c4128f7d294239fc32882411d2a0dcc1b4837503223a0c7438e8b0592513c729407f82ea39f405c8e7b00fe04440118029037605c474b817903d63a6c4c1852301c6076c74993312252041c73f8e871ca6063ca3b41db82f205c474b81eb1d36260c16581db1d0601f474780b91cf601fc08882e31cfe085c64a8da5208e394c46a8ec885c705e40f58e9b130605c474b82cb03b63a0c03e8e8f017239ec031807f004600a421b84491ca63a1c87a82e311de23c481c885910ce05bc86642e380fa3a3c0ed8e830052008c0f58e9b02e23a5c2248e87086e394c6a786ab1d321a9405c8e7b00fe018c0bc82cb130643d41118e8b232e1e445db84a11d22119c74684d727cd07ae0bc81711d2e01f474781db1d061abc16580b91cf601fc6d282171fae39fa0bcc1db1d0601f474780b91cf601fc0bc82e31d361abc9ad8e8b06ce0db47438e851f92420474988b111e24d9a0bcc0e103b63a0c0b88e9700fa3a3c05c8e7b022202cc502906d1d263a1c468836906c605e474d8e85110e1abc0f542e383b63a0c05c8e7b00fe04441ba836f1d163a1411183d122110b763a98e9883b70b741b58e85011201fc1b28e8720da02e473d806306e23a2c111907920c2) (q (ReplayFast.packedGroup 6 0xb9ea0e945485bb0f447f788ad20aa3ef442793cb00064882164c0bb01c23a0c1a8906d05910a0e05d80e11d060d4483682831d360b262868ca0850739ec0df8e9301760384741835100ca394c0dd81b10d5629bc6a7906f20b63a4474b80b905063a140f5d08120aa213c0f5428394da3fea0dfc49f01760384741835100ca394c83681bb28fa0b7427f8e9b09461a943558e99037e3a14048836f01c601ac73d82c9132a0a0a164c22305ce3a2a0dfc0e11d06019472980bb06a213fc83684a30d563a64352947d1d36127c16e8279037e3a2c1ba82c905ce39ec8f1808f1cfa088474b88290b1a2adc26b8701116e0c3a173c07d0376372410e8225042e39f474b8e7f232e1e4440b81f90bca078a164c0e11d06022427f80651ca602ec1a8906d0507018487a41bf81c23a0c13c808909fe019472980bb06a241b403090f509fe019472980bb01c23a0c1a881bf058622c482a884f2442001c8f941bf844639ec05d80e11d060d4483683cb278d038605d837900ca394c0df83731d360a0c74980e1277e3a3a070d28d037e02ec1b58e85069a41b40328e531d320b241678e8125920382164c03d064609dc8758076850706fc1b58e8506e63a6c05d906d00ca394c9468e990f064f14740908d05ea1c144608e9110a607ae26792231d19038613d80bb00ca394c0df836b1d0a0dcc74d80e101a601b403e8e910e0a07ac9118e8d00ba00d423684731d1e1c9c35382cf1a4906fe03681bb05063a4c8328e91059206fc74742c985063a4c03681bb0a26038c01689d71d321b0c8f741bf85063a4c03681bb05923a5c28a8bdb01c63a144eb81b11d361c144eb81b11d363a6428a80bb00ca394c0df86cc8593141404582831d2601b405d906d00ca394c1738e9903623a6c1aa82c919e600f436642c980ca394c03e81bb0e26089c1128e8b1cf60b240c2884f0687061c86642e78a0a02ec83680651ca606ec4eb80e30a2e3a6c353835520de0b2e1738e88850701b405d837900ca394c0dd928d1d32275c071834305963a3c65c8e9b0506148c28e82d31d2e3a441e587132ae61df45db800311e22164a9343439d320d0c2568e8e86871a940328e5301761e1c8368cb91d3614743b48e9121ce23bc461907307023a141908fe485eb0d3ca8342e7a162089473d40bb9d0e02ec1f442e3abc639fa163c63d23b2549a14dc275007a549c14d88a510ad02ee1ce80bb13ae06ec35486ab1d363a3c0d6c36922c902ee0328e53017601b403782e31d063a3c74482e91d0209d401e8077109e239c82a82c50186129a05dc0bb1d36275c36f80651ca606ec16383431d061b5c1af81ad21f6038c74282f506ce420474588ad20aa234c42790cd030e0b9c73d933504460f44b07871886870b1c4eb80651ca606ec87b84ad1d1e0b5474082e306850b1e163839c86870194729803d09f64cb2163c0bb1d36019472981bb06be06b487d8e8505ea420482a884f058e3a3c28684a2858f0194729837f00ed06b61af89d700ca394c0dd80e109f606b42518e8f12de147c28c8e931d2e3a443c093f311b2088411382791cfa0d0c74541ad80ca0bd205dc9d700ca394c0dd817106d23a4c0718a0509f6148428e85231d1e3a4474b90e7011623bc83a88f1207221648e7803d1d020b5474180651ca601f40dd935d187e433474583cb2bc6115c73f4065aa36503c9ac8e99035a3a6c4eb806900ca3a4c08381bb0176144c0718e811b464d6474c8783069a41b421b8e7f0d5209d41628fcb21260c8c4608e851f660db474541ada6b23a644eb806900ca3a4c08381bb0176144c071906d06de3a14a0788b51d0102ee0328e93020e4d6474c89d7086e39fc03481bb1d1e02ec0d68e9b0a2e038c1b9836f06ea3a0c7428e8b2102424c46094cf2b8106b6a078e81058e228205dc10726b23a644eb806903761aac3538e831d360dcc84d40659b464d6474c8787086e39fc0328e7b0e2e02ec74781ad118a24147ea9400835b10dc73f807d1f663a2c74481ad212d02ee1a884ff0d56545447f907521264692032c35120da4d6474c84371cfe085c0328e8f09fe3fa2032c4371cfe085c1a8806526b23a643c3906d01761d4c74a880510de230c7d98e8b1d12517c1778e9b13123a02402c5012c051d4e05d84371cfe085c1a8806526b23a643c3906d21b2255c74b40bb81163a440438e7d01123a1405d835120da4b24352935b08323a2a38ec5891d1d116627f8217032211640078b7688b3064422c4717886e39fc32086432ada3a5a22cc21703810b767478e8308b23a0438b8e9b28fa32e416e445986a2019c50284fb287a3a6c28e85231d223a5c045846b20a601f40dd821b044a39fc73d84371ca62edc47788f120722164866871d030e116238bc3792aa254f2141c3791d36147474885231d2e11ac0458067140a13ec13d82831d023a141a790530e2644fa165ce870f0e41b429085191d363a44165827b05063a049948e8485971464748851f1d2e148474d82d30e260b2caf94713844a089c99742cb80c2022c1aa84fb12b90756a9585891d2a147c036806103763724743859d1dd239ec99a8885109e214c43f871303aa39f404782cb01c51c4e502837106d60dcc7458e851d36088c0448af287c3063cab943dda40a3a5a165c7130b5e01f40dd8e871d1205dc0c3933507c2) (ReplayFast.packedGroup 6 0xebc0d4835f06ba3a6c7458feb089a1f3c3cb85991d1d06a60708e830176415406c83cb22023a1403f80770ff205dc0848e7f01ca0194729806123d20b0c740800d05d224dca738215289105de03f95f700ed05d6320861a81c3541406cc077073a06ec03e818500fe01dc084806501c23a3c2c880d881c302ec473807f00ee042473f810d1d2603940328e5300fa13fc9b18bb7094e3a6c74886a50d563a648128e8506ae21ac10d8c9907b902ee03b839d109e01fc03b81091cfe043474980e500ca394cae58e950b2216347478e9709fe086c86680e1030e0d74744911b1d1501de03b8e8f0b3a3a5c2c88e9500ca394c74380bb1d0601fc07284d7113623fc0ba8e930a0218f4295417580ee3a3c2ce8e970b223a540328e5300fe03940858e7f0336086c0e240779d0e02ec741835100ee213c473905502ea0b241628015094905d603b884f11ce3a1c05d8e8306a2019403f905500fa3a4c08784ff0942005416183cb21723a2203bc0651ca601fc072807d037601dc1a1818480ef01947298e8701763a0c03f80e50192031c03e8dc907961fe40ba8e970b2e1ba403b90cd1d0200fc0d4828126023a320bac35100ca394c03f850b01c2086c73f93312a4e219c00391f31161038603f80e500ca394c0308da50592038474940bb80fa06ec05d95050309038687a80012a4d02ee743807f01ca033406480c700ca394c03e8dc9030202ec74785910b3216842ce8e95050a3a5c169931f09561b0c74d80351d32143c01b8783058e4cc406cc40f039902ee0c3807f01ca019472986cb030e3a1c03f80e500ca394c03e88e71d12256c16b810f176e3a0474890cb0afe05da03fc0bb20da06fc747807f0506036428f82cb1d2d03660df8e8f00de019472980bb01c23a0c83681bb03d63a2c9878e8505ea1a948409055109e03642c88e950d7e433206cc0651ca6038474181751d2606ec0df8e8f00de07ac745930f1d0a0bd4352908120aa213c0d88e8d050639ec10e82251cfa3a5c04785950b12038c73080d885eb07ac745828302ea3a4c0df8e8f00ca394c05d82f51cf6089474b8f8107c90bd60ba8e9300fe06fc74780e11d0602ec83680651ca616442ce8e951d2e18f426b82dd91fe14aa0f5c283037e07ac747428380fe06fc74780bb01c23a0c1a880651ca641b41418e8d007e33cc81f808b21650a0e0df8e8f08da0a0c742809102ea3a4c0df8e8f00de02ec0dd82dd095e4c3c0718e8b06de178a16ec0651ca6018405d906d01c23a0c1a881bf1d1e1464748851f1d2e4d7c45e81751d26148497b8e9a850705d4749807f037e3a3c05d80e11d060d440328e5320da0184044827928624da483c86a51172214c0d88e8d08da4b249ef8e9126223a6a0d8c03f2a4d05d603f81bf1d1e01bc05d80e11d060d440328e5320da01840dd851302ea06c44eb80e306de3a14044828320f250c442986a524460bda141c175037e3a3c0378513037606c44eb80e306ea0a0a0bac1bf1d1e144c03780651ca602ec0708e8320da06ec17a8283261e3a1418786a51f063a3401f817511ee214c849807505ba44020bac1bf1d1e144c18786a5095e11940ba8e911d3606ec03782f505064c3c742870500fe12da187c1751d223a6c0df8e8f0a2606ec03782f505064c3c742870501c23a0c13c80bb06a242044549085061d0bd605d80e11d060d4483681751d22022c0328e5300fe06fc74785130c390a0e74581eb8446089ca024175837e3a3c96486a501c206fc74780bb1d3605d4745807f1d060d440328e5320da4d6c73d859d1d2e089c0f5937d1d3107ae0ba8e8b037e3a3c03f80bb20da0384741835126b639ec2cc84750a2601947298dc91f7206a464b892921d906a603e81bb030e06141ed8e8882eb06fc747851300de019472980bb01c23a0c0dd930f1d0a4b2435281ea80ff06fc747807f1d2605d417a8e9b0a1258a203fc2831d2e02ec0708e8306a241b40328e53035201fc1b18e8b037e3a3c037850309fa3a6c748809323790bd60dd81bf1d1e01bc0ba8e9b0a123a4483284fb01760384741835120da019472981a900fe0d8c745930f0e9105d61418e9701760384741835120da019472981a900fe0d8c74581bf1d1e01bc0ba91bc850702ec0708e8306a241b40328e53035201fc1b18e8b037e3a3c03781bb0a02143c2838e931d363a441ba906480ff06a473d84fb037e3a3c03780bb00ca394c0dd960f1d360a0c74b85010a0e3a4c7489065259201fc3b091371cfd0a0e0df871c835306fc747806f00ca394c05d80e11d0601f40dd8dc9035206141e585990b3a3a5c280850f0a0e3a4c74d8e9102ea11d4832836f1d0a440482a884f2442488c01b8e8d0762324c7c141a9818206fc74780651ca602ec0708e8320da061c2c8859d1d2a3a5c26b889b1d1206a40e28e7e837f06fc0608282837f038474181bf1d260b2405d835100ca394c83684a285bb0f2c03e81bb030e05bcaef42c98d5e0b72141c28300d60bd428282c91d210bd60df8e9301760384741835120da369465082dd8d5606c474d42c9837e3a4c0dd9065037e3a4c05d80e11d060d440328e5320da3dbc74d81b106de1aac742908111624154478884f094a001c9104283837e3a4c05d80e11d060d440328e5320da39ec74482830d4a0b2474d84a30a163a5c05c82dd2429)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0424e414582ae0514218476580b6469a3a9cadd0ea604c409a8b048ea72ca40978c848e931d04422472788120f0a38ec7ef105d02de4748851094202dc03a47198a0e18fc30c4717822a21d2389c50726491ba6a9384ff28111b3e02c8055041d1b369158bb68d9701841a890588d7f047cad346838c46199428985a48c3b046c0f1461b823608a40f145e5880e2c0a2f1c75729c11686396940c8aff131c8e844d78d0609ea252c04501d207a498d4437836e544a1fed26f0d3d0fc6397831706910fbe81b881687d324ec46387b50d190f963ab882c87c710e47fb812107fe0fc21f0c3890ec90f7e3aa89b087bb1cd45de43db8eb646ba1ecc49929150f4666c805919b90f1e1d383fd13d90e7629c87aa86ff1cec1a5436b874e33641fc90a308b90d8e018802102bd0d7e1af813102662dea1afcba9025e32221a1c343173e04bc63f4343826204cc5b843238126146c9a7430f845242ea17bcc3905ee3b2c0cc8e5e85ef064c0c68e5885eb0e5422e42e9a8063aac170845c85c71a045a242d7845209c2165c10d1f210b267388e64858f153c85542c58b864a6a161c7390d410ad643b8138850b1204258893c85071cbc18b872484f7131c8ea41eb856a05741e3400d815200347ab849128a10756396873b0295074e08080ae838b08a4581811b2b0906fe39d89e283771f2c3e183ee83530f0c1e4811d00a6081c304816082f31ce41568da082ef017c56341258a02089c49b40e186ea4d4a06cc11b1a7102ee0f8905c8173140407685d703a6225444988f910c212d4003809880ff03dc8f2407d88d24c7203bd34b269a52e469940658ee61dec28e8724801b0234006401194063b7a006c0a9169d002e03e8e832a5602e41e5807d1d0601dc73d80651ca6004473f818f0016030c03f80e51d0e043c1a7800d1d0a3a3c7aa8f8b0d4a3a448749472817301dc73d80651ca6004473f818f001601fc07280b91d0e0d3c1a98e851d16433420c884f22b239f205cc07d1d06002c03b8e7b00fe02e47428faf187902e605c8e8b00fa3a0c03b8e7b00ca394c0088e7f031e01fc07284191cfa399c88c40b980fe0434749807d1d0601dc73d80651ca6004473f818f0016030c05f80e51cce01d44278fa9282101f6744800b06ba3a2c1a884531d0d0046005807f02123a1c1a98e8b069e3a141aa8e9b06a23a0c06180112b9e213a008c07f02123a1c00583511d0654dcae1400d80160d4c745834f1d0a0d5474d83511d0653147b3400b80ee01fc07280651ca6002c05c8e8f001a4cc428080bb1d2e3a0c2c48363242a3a22006c00b00ca038403f810f00223a4473f80b91d1e01dc73d8e5300fa3a0c006884f10fe415496486a52b5a25b2008c0771cf6019428485070021003673f807d1d0601dc73d80651ca6063c070807f021e036400580b91d1e039403a800d00063a347c186a5111a325a03ed5c300ee39ec0328e53031e0384743807f01ca432c42788b3024a01f4742412590ae230c0708e8701b2002c05c8e8f00fe03947aa8f670d863a6c99d8e9881c3002c06080771cf601fc07280651ca604340848e931cfe02ec0c795ef1d05036600583cb01b23a0c07085011d2e02e474780c100ee39ec03f80e500ca394c45785892669038603b8e7b00fe01947298e932662043473f89691d0d03661e580c100ee39ec03f80e500ca394c9e28e8101764cc473f818f27e2432a05dc0b91d1e019472985010a063a5c74d86cf03a902e603b8e7b00fe019427f850d0a163a4c99880119d3602e474b400b801601dc73d80651ca600440c78e8908aa39fa03ec2772655004600580771cf601fc07280651ca60044743807d10aa215c05d889d118639fc1bd821708562be205dc4551d1101f603f80e500ca433472940118016516c03b8e7b00fe042473f821701ca019472980612875002e03b8e7b00fe03940328e531d16088c0058e87021239fc0c781792bfe002e03f80e500ca394c03080771cf63a2c111800b20f2424c830807d1d060f440928011279501f605d80771cf63a2c11180651ca6018403f80e5001624dc427800d1d1a036401b803d1d0209ec03f80cd0192031c0328e5300fa0b4c352803515d211b4748906f1d1d036603b8e7b1d16088c0328e5300c201fc072800b126e213c070400d80ca394c01f80d8801702ec74580771cf601fc064807d0112022c000800d1d0a3a440058e8104fa354c74680d9109e415409293c51d05036603f80e500ca394c03e81bb036201d499882e28017002c03b8e7b1d16036474183d1296622b47de93ca81b301fc06c8e7f26620194729800101ca3a241728e990f0e4ef206cc0651ca6002c03b8e7b00fe03940c7942281773a2c05d8e8301b2002c00083cb00ee39ec070884f10fe4f2a070c0651ca61b4403f40d9879601dc73d822300fe03940328e5300c224dc42780e101b206c474640e180fe03940328e5300c23a4c998810d1cfe327c74340d980ee39ec11180651ca601fc07280c9018e01f46e48e8907b20f8c06c8e81007a33ca06cc27b260102ee03b82bd1de501de03f80e500ca394c030807d037601dc0848e7f0176239c0bb80d92bc6066c1f08e891d2a3a0c1ef85911d163a3c10c835d29bd03660bb80bb20aa01fc03b80e5019e03340328e531b9203641e587f901c23a0c1c791011d0a) (ReplayFast.packedGroup 6 0x1ac03480230032151c7708f45132d151e2858546829b01ac034826102993ba60368069071a3ba27b3c3cf0e0627522e6c5cd1e9b01ac034826d03953d1613481609cc70ea473d492780d601a40c481951cc515a627f84a08a8f26a430c892720ea46c425085470ad13cce39c90ee9dfb1bd4536437f815a0dfa778c1551b393ba615482fc829b05340e14edf8752267276ec06f00da01ac57992a49da7056ca2887cd07892d06035806903862d044d14bef81b6032489b4be98dce1f7c4f14b898cd6588248cc26512312d7e5af8b8917d12d965b2842917dd3b4620d87ce905f10fcaf3882e8d673b2420786b31d97547450a4813881e204a764c40920053af639b84970c125172755c60b0b013aa63e995c92b3d099e133844729c136ae5f385b117c5096e2e3825a9b3f229c302913c9773562c6cf8bb91b553a7e04795249d373a6c76080f91d793a6e07580ed1e653a6624e8b778e6e507a0e0cb77001e070274bc08f1ed23a3c30e4e818c823a0261fc503187d3a563fc85a9283a1f345a24c218c0616025a2cb451841122e47488dd09153a4e2b1804709153a460f2950c9d1f1f3c2afc55f0aba00d26c5cf4d0f0a3cd25a1c47b16851a86a63938b0d4122d63ee873f17b23a346c589e312f622d442380f90f113a363ee91909d170a0c28e8cd29d130de49ba4bf9832645ea276c3172065084627682108cc72fe43314e8799d248c49014e8581225402741c08722493a0627e80f703b6458a73fc0cb01be150273ecfe12c3a4a1a73dc43f0839322e6458fa4982b289460a4d9b8aae169a584c0770dfe3d2a570c35f15c204d4584495d8a0625726b2cd650b66366a738cfbf22d1399e01d80ef032a01d2732c089069e41e2730c10d0a81397e67390fd176d1e5e464844507f21e5a72ec6050a7239663d584f501fe394e27a949709dd372685587c91965369e655906920f532362d889a8978b1d9c90f4bad978a16c45d64b31855a0e44572d6111b2e13941a5412f95ca2cc45d6812f19193696018802102cd2df600c802300d22df2645cab128392bfe57f889a96fb059c0e44b25853e0aac01a4affa0c245a21a1c343164a04d457f4b2f8a9e4b52585c54f1f0a4b52571cae316fa04c40978c8a95c72cbc57181351615179e3ee85e69b13362463d4da38df642f21acc35d06b23c626cec05f1e89054e0a1815300692ca610a8b2892d3042c4b44a99910e2a621f1c3b307c51ed610a87b49b2f1cc4a7d447d88fa447222cc0f708b135fe10b90c29a9f03dc9d54a198dda28624f5c7d513d534e6958912e9a4b022483144438e52110a673c50526d51e66086879899731cec1604ca3836e42da588c60916212cee50f8b3a994320a477e4c9f8e66401264ec3ff21b9326633d908a992f0e546cb4c9580723db236cc7f50db128fe28e8a3e992706346774ac383ce2b0a4dcc72913712f6e0368bda84b3100412c4af18e6a2bc2644c605272917f62fe92688c3707d430d4c878e56474a642c7f123d531fe0428e9e9897153c8154c3f81ea532a61ec7f91945113e2278c4a987301a46434bf98bf63aa203dc19b00f52a563eb8a94928718cc4a14bf78e6655da5f8d44728e11c9638f87250a4253fa5cfd3db28c2518a59cc05920212ca607492ee85c701ac048827d0232016401a836d046e494c20a82e322d52c16119930e95f317b47d6436f86de1c6c9294af38f8a5352121c5b72ae2090a2ecc6450bb2149425893ac95bb564c4014ac78e7a56f254cd2b302952a0e37d88088bd71f343e295d10bd63f62519c3ff1049104e39d841b08265782469ccd711a60f723aec75d27b1284e30392e72511281639d90ee93c74cfc3ff49958c0e3fca2edc5451352176c0968ff893130b4477949858c0e49724c1c5bf0cbd25a628b80e0914b229496a495faabe17c24adc2a307f9255e2df866092631814a4349298e720e3454148d9911e3d5420e47998a2e1e6246ac3f50309234e28b953b24f6042c07048d18df242f2462c74112624eea460c95f0f1122e68e187aa916318242bc48af8aea097a456c05b25c9229632f95fb0cc122862d481190c2d2256398869c831f3c1c776818f1cd1224e17e888f86e20b4a446c6110485221e3968f72910710e41d79296905f10fc412c7972ba1204e13585c489f318b4ae84375808a121c72e809885cf09ec3e48d908373450c8cc410f8a460dd411d882f041a023c108811b05ce209444387d70faa13e41cf8b391026490c333810f0372369a409c829105e08ec441820c89f3221c40882e706ea08ec414882f041a08440478523111a1f4c3ea88110fae0904409825f09f12236a508419236d221e1738825105e3b4c40b48858dce34da2e2c39908c50b9e414882f041a084417385c50dbe10b439e88868b8b20bc3e886f711090b9e30782e70b8a05b2173c82904760b9c441c1dd21310b9e037806b105e0b9c4418bf928aa2212173c82f285e2214414842d0c1e01bc0358a7b14fe315c2d782e6910f29ec7b18a7e910b20a4291919725962ada441d1e10b8e50ba43ac4ff1929219e10b824a905f180430394c8904b20a411d91bd011e083450f8601213120160cb91808f6b06545fb4267888e4294133479788be1174224882c8f2301bc519407d8a1201f212fc05b04be12723bec01f005e0582218c02f0066)) (q (ReplayFast.packedGroup 6 0x49ba574c01926e52a4600c959e94ff00648874a7b803234e253ac019235129ce00c8ffa94db0064afc48078032201a223c019088d299e00c8c5094bf006469f4a5b8032363a52bc0191849112600c8448948b00646b04a3980322d3a519c01915d1285600c8b2a854f00641534671803219c2507c019141d090600c82408653006419443b180320ec24fcc019152127d600c95e093cf0064af549d58032565a4e2c019250126e600c93b6934f006487d49a380324d424cfc019261d265e00c9354870b00641c24987803248da4c1c019248525fe00c922892ef00648c1495b803246f2499c01923810e7e00c839e82a300640a840e38032038a01ac0190069249e00c8f5691172e6c2148c7a8b9b4eec9c08481051e1732415c1d528351ff67ca888703451f1639684c70bfe576c7f04797803202b4974940b127a34fc10746db8fe6194a359c6e70ffa34f44bd823d108e11841bc8bba8a8f0a3c345436d803248bc1ca87330eae0db43d388170a7a14d426884470a8e1c7a1f2c42918e50db600c897f0eae1ccc3dd87bd07220f9441589b908861e9c11d836d21c11a5e3068d768d170e341bf46538032111451946498e7602b41a44645908e440c3c545ef999a1b9c66745cda81624f41bf810d1b5d151e3e183e488f700643f9879687f73f0423143ef8fa6036a1e0c0191b22078494384c70e5210640dc8723237a14f404f946885ef0c5c91682828593269c2ea427b84f610646c8427b8e5a131c13d87230cf6465a15fd2870f9217fc263827b083217d2108c3b70752057a0e1c019228505de42988f682df00644fc416d814213b206dc5ff22bd035e39489f480df57443dd87c529d607840ef85fb0be20fbc399954880db00644ad406b862a1834056806b08e211ec909406b80322d3c01a841917bd01a63998f96804b124445840198032104400c9399003205b43078a5f00de01ac3f585ad0aae296c308926114fd008e3708d6a8033035c00c87d50c16008c1348817004a01b40ad82111da50096203806c804700643ea8a9901ad006653d80d7004a036c0358069004600640bb816f0ba2070c16482f708ae07d4a6981648387036c4d1416f81b6268c06b8a7b02ee09a406d806b00d2008c00c82bf059204b40b285af132e39bc52b8a450fbe3d64856897512fa296c484888b0c3e05bc2a3414d88ce121a06dc06d0812053406bc025138a0e3453940c9881209b422f406d804a28541c685ee804b03241fd802500da01a41808305051e29ec50a81770faa035c2d78d9d2666193459740d78852271432280d72705032601283c10192036c0e190830c8a17420e1c025078229ec0bb85bf0c89036e1fd8eca819300941e085af07f614942078ce3019208f41368bef14be1b7c53d86f50b99032620780db019201ac03481c328a63d9c2a043c194f619241fd80250ca60bc40bb87d50c16205c6e483c08ca7036c06490830a82478495989d48c930feca0a83fb00460064324865302be4672329c6b30c930fec0bb80190046059c035806916fa0bdc345899e87f700941fd84072896118a1fdc02507f6191695d91f887f7009453d83fb14be1b7c29280db0192150438186f5047a19142e6c5cd0c9519162d88a568b9b24cc4bb93c314d9128e396929487f701b403484070609017e42389530f1100961fd8025270629ec1fd80250c0601b403480230032017c2d7866704da09a40af864525260c1417e869707831b6c39986fe80bf0fec0128603130600941fd805f051e01bc03680690046006406b86450b9a057c1e08ee90562194c8148a671e6a3cfc7398f431e4e3a6c4e8835109fe128a322c02300324e1206bc12d02b6420c50a83ff148a3d6480d8aca80bf01b4034802300320c0417e86df081e101c0af82692772118479e8986804b0fec037806b14be009453d840f07fe101c4d18a4500be28542db8f590a9e0e8c21489750b5a2714463860f01ae04b41de828f0c89035e2038a150852271430587d501ae19161bf85ee81af103c4d185b707fe29147ac897d126a25d44638407142a01ac034828f05e22b2c21386490c8a279ca198a39124e1e1c53a402587f601b40348af314f63b842a78ce1060a0bf45a080d7019200941389451140a35f2670cce109020f241478cdd00da01a418282b1148a299c3ef89d10d223bf453a4ce181ae0324769827108c52bce53d8af307f5265e670899695e73b840968a5f00da01a44d1830505fa16dc36f828f1dba29147ac8975118e2b2c50a815b1dd22714539c42b13cd0fee53d817715e6008c00c83fb210605842e38f4c87f729ec0bb8af3025a01b40348a5f1de6295c18282fd05620fec2d886df051e456c5338a450fbe1ff4ad1897514e624247f08c8d14b53bce0bb80230032059c0b28ce384c2118a0bbca57081e0ffc20389a3148a28543ef94bf0852296c4e28ce30e9617440bb4af394f601b403580691df2297c7b481c9038616bc11e8261138a0c1436f8edd148a1f7c69e860f15e60f147a24edd80da01ac77993f71dba261e216898714fd3da677c806b00d2174417b89a29df3420c4e28ef91e8b10a450a4ef980de01ac1e284630f9a1f1c8474ef18c1e2612770c5c31de24672579c06f00d650fa4cbc06d00d60fe45798a948bb718442ed419d8e664a4a0b7c16f1df2086c0ce45478c76) (q (ReplayFast.packedGroup 6 0x56ac3078525200e53b46c88d028acf101c66a454782a2347c2a38c0d08562e4c2b38d1d029609a46ab4797875225cc7ae900d085a3b7c5178d028acf1f5c4434547801a05446b589731eba25ec4238cc71a3e29a453287db0642159c68d85471a3a1d0496896230f1635b43c44547862e151c4d84567875225cc7ae8975129e554cae3842d24b234722a3c73d161a495a0a8c00d1a4622140a88c7d1a6a33446b5897512761f7c2148b9d084e305c2b38d2b0a8e109c60b87b11ee21a449c0812d0cd212046988cd30ed61c9e30687968acf151ca854151801a348c6688d35110a35ac0a885671a560ea43ef87271ee2247e33489ea8e4f0ea448f4567875225d449d8e6e8813247c9c04151801a398c5ce842b182e22146b58975121224ec1d48d23150239cc2b38b2308121c9c581828f02a24e0433e8d311cfb131414145679a0210ac60b85b50ace32e46864e738752003469a8d231a5639be48f950a9cc700343eb8d230ffb18343fe4ccb8e7a1d0c3a08cc91362332a6f9c733254137263aa92a0873b1ccc1ce4daf8b7e2cba452c6030a9e4e0c2df88a4971b2d9c5c64d9d8a7251e22a5c54b18e536463088d0e9b1f1d0432247c59fc239f43e287c90a2e16826c0c6052791284e1348a1f142626122ecc6110bb135f67789436975747b45d545ef8bde331a442c00d1a46221469a4d6b8ffe42a43ef8cd09aa71da43b580e298cb11dc7dc4c43887e1fcc46493d9225a4baa5abd4e31aa5097e606842b1725003600693b504bd271e63a88b5884e303a412c40f11a50f961db8616801b0034119c7e7082220ba037c5c1202d00361f2800d04be01bc764888b046635bc5cc42338466538c21f86b3881e4922121c7f308022092119c6e7138e2db4213843f16ae36045ca87ef081e2092037c233001a2e64214806f18f108ce359842918ca10fc57d83e51b1231eca71825f04661c743078243188631c2119c3e51b1231ec63a8233051e0e3445a949b18ed3196006806e838b3d84416406f80de0712359c00d07ca550c5cd8d7d16da109c5ab843f1b022e543f7871d18ca20b4307873d0a4610fc4e38b9b0db60e342308fff01c609bc6b586b29b03274414788b5071a526c5cb4d7d801a0f94aa189c7173611ec5c087df0ffe25d44a7843f1cc6534c1848af71afa1fbc416873d0ece21145cb4d7d9702550c37f8f55080e3bea1f2cd21001a2e4c6be83e4988f204c6234d7d9a3e00345c98a6b04be1f546be8975129e10ac606843f0752398c0f58309062e0c5468e89272be2346c3f7882d21e21f3a6beca6b08f6331c12f8d7d1d922c626bec25f1eee310c6874d6f885231e26b5cb9b15aa16dc5c84d619ade3482661c12b07b200d21b9c0cd06e602041804c258c121f543e793cf0ade13ba5f4c1d7100d003621f95e704be182c3ea92b315321ff41348c0d001a2dd62138c72902318d4071400d8752056c92b9263292209f400644338dce2c7c2db8d1484af0c0c17f8051237508ce63d89d118e9034606880dd01be08cc116825709d24dfa12fc43f2bce097c2088c2484cf326c752425f887e097c6ca826704be1a14418843284bf099c67f8cf7087e33f43f894e1105e1cf412f8409080231b46618be906f210a423082611719097e930860f04ce20c467a8cff19ee33f43738b150486097c5c64433971a07149224267887e579c21986850fe220c464285e324c253848528267073e18b4230826b021617445ba843f2bce22e41ee88112bae44b40f183b71cf52dd621f95e70db6099c8528c85073e118407e826b24c218b43f8882f29c2178c1788af12bae2bdc90881e30b5200c4a534685873610fcaf395c504cf32141334433906210cc6b58a02886735ac418843f2bce174412f87f124c2538485286350c5a113c0718685111620c42e8825f0fe2498421f94e1214a18b431a95e7089e038c3428ba5086655042148d88886720c412f87f1105e1744930843f29c2429431686352bce113c0718685174a058c39e860f0db6358423086b3193637cc2198ee72172165c37f86b72b611ace5cc8b9117021f7c3594685887e1f5c1d48e6329a62f240f19211225a3f1c01780310f9e3fc48fd868488673b9c7718ecd0dfe0b9411186a508663b622f5c5eb2a9217c212fc43f153207543eb87c10f7610741da95d1105a006413295c5021a028c5ba825f292135ae3f8840f105d2e9663988eb88522e4a0e2c43f080e071486d95dd174a23aa6b0d5e714ff0e6453f4d5396da109c5ab4621a422078c1db95d280df0714310806e838b10fca698407038a577269fc3a90fae29642068fb516060a3c15782a10282274435f868f19f1006600c8e849a7b006474f4d3980323a52670c0191d2d311e00c8c4698a30064747455f8032157a417c019105d2d1600c8b44988b00647544b3980322ce2592c0191649054e00c81528e4b00643924c25803231124b4c01912d12c1600c8b049427006450948258032209245cc0191171104e00c841291a7006446941b9803206e21fec01907f90c8e00c83228863006421846bf80321afa12bc01904ad1a3e00c868e828b00640a24bef803236021edc01907b5099e00c8266801b00640064bdf803241925bec01926012d3e00c8d5282e300640b840e1803203825a0c01924e128f600c8a3c965700649544af38032) (ReplayFast.packedGroup 6 0x1fec4eb86df20421a6c64387c90f9619dc5a483f7059a0b5454389ad0476291c3d48523156d291e29e853501c5290e8f784f0940b0e6c95e49e388663abc6e5805d13ae124c1d8805d0ce61f4c4eb82a316891d2e3a587330a722a7472e4433886626c621c8c02924f153c2d646d38ebe12b4369491f8e7a1d7c3b08a09073e038c21695c49173275c36f8cd70e7a1d8450480e3085a09746aa48878196033c31c47558e521d543d145518faa15443e74579862a0d122a3c7331cb905760ae85468933182424c857b0af212440a944998c12154c4938153093216023f4d26518d91f160068c7c8ed31b7c4eb87330a7254e445c8d9c8e971ccc9bc468f8fb618447ef4625902a1e922fec05d2c0d17be25885fc8bb710a45e845d99192148c9ec45cd8a460da40714567875e10e45e58ff68ab30ffc5094547829200d20bdc3b302f5150e2918b4088671fec1bb807684871114121437788720ffc63441cf86a604920adc11907e505460e7815b00ee05146c486e702a2109c6094151839e17bc0ad815100ee05146c486e70a8e5554373837719fa0e3403b862520122ee433686e71a2a2c7c2198f772b3225d449d88c70ab204b42a18aca8ab34b742a1c28f06fd0dde1c686e700ee275c0068bdd0852404c5cc89750c4a253c5dc866d2b32150c2a28d090c0207742ea9275123212c4317862b064a48fc57486710e7a0c2416783768a8f073c1c6815b02a201dc0a286e70fb6151c67e87d50c063e522a3cd890dce10a45cc9083081e2c7c09990ad0e9634220a2c9d70283101c58183a91f9e0a841578c4f0fae1afc209868f028a19ec0a48141100d104e35f8dd88813156434741cf8826056c0a884090416073c5ab814b048e16bc2e6420b8fd2304a0e7c409001a05446b5841302b6073c5ab860b0faa457a0e7cb5712fa24d44ba891b1212073c97a820b04c2151c3068567084e31b495785db09021f1463745678c1a25f449a89751236242460392af0bb612043e28c088a8f289421395168417246c505872d0416109c63692af09021f1463785450bb1082e5058c070ace1da495741cf92ea246c2e685470e7a1cb47b98fe70e3e12c42e387db0e96159c2138c6d15f631bc856923b025a073c10545678fb62f845758c07297e3022204c00d1ad625d449d815b0752159c44384091a59221e2b3800d02a235ac209815b0fb6068c48f888692ef4ac41d48fcf080e3f6c0ef8a5b0b8b09bc2e2491f92e63d744ba894f0e9258ec9684887982210ac5cb480787523f3c20382af1fb62c0c3b5c11b02c1159e00681511ad625f449a89750826056c2b38c130ed633f440383a90fb6498c14789d11ee2247c693476b8ed616d458f8af5100f10ac5cc476b8e5a4a5468a9631255e34243b4c4810f89159e3b4800d02a235ac4bd88470826056c3ed83a91f9e0a3c7b8866913a2101c581872d252a4ac43eb85670c8e14943c4873d293a05bc3fa89408ed300340a88d6b12f6211c0ad87db0e5a4ac41d48fcf080e0a3c581869112ee1204a4e84c50e7a2ecc9d6456787521f6c7e7828f13a23dc4334856713d6191e5ca842b181d159e3ed83a91f9e0a3c7b887b3080e2c0c09682af0fae191c3b485670e7a1dac7a5880714491dae176876b182a201e2158b8c8ed7362c7a147698b5e337c69f464782c2282c2e8811f16123d2c7a182ed1d9e362a2e6c2690c0e1f6c6be8667085a149485083790c8d151e3ed89e31ec60de4a7e44138a8e104c5cc8429189e31e2209c15102b600346b5897b0a8e104c39d8d8f172e10a46278c768827056c2a3800d02a235ac4bd88470b9a201c18b92fb0e5e26c48da873d0ed21dac8db8bbb0ce213141bc841d08261082403cc4f0f632e542148c748b9b25ec423897512761d0ca858e891775151e502800d02a235ac4ba815b0a8e29dc67e85cd0b5e2f744c28d7d0c4e188c21688072141173667e894f12764abc240893d0e7602b425885cd1a4e18946969381247e0a3cac645cd93a2492c14783f11a59151e00681511ad625cc7ae897b108e25d40ad87b10a8e280c13085cd0c4a355c61d45cd94061bfc1c6840f08b63c4c21694372aa618fc688454782a2056c0068d6b12ea25ec42387b10a8e221c312897512f6211c3d8838d189e17342078ce28b9b231c49d85cd06fe33ec63b8b1d051e36b2312d1b50c49221e00686ff071a221ca6087731ea63d3c20785d0910f0c5c9d247b18fb6287c30382691aae1ec485083791776191c3a185250cce16bc5218625110e33ea521ccf9110f2f3495747b1943e10b421e843b286e183c3acc24129d9151e6668a43148e332c5dd8f63121e03e63c4835301f21d620adc547198e056c0a84797881e284a2afc67114d9056e53587db0f623034213842b18e62e4c1d4840725b23f3c5818b19055e0a84096815b19ee2eac85690131a061e5c30081dd0abe4a3a3d8c7b1172610a46278c728f630e3468f87b1202628145d591f1081e420a312c72f062e26c429986248f631f6c4b987b11eba34743a092d12c4610b430788868a8f331c68f8151001a35ac2a38c7312e63d744bd88470fb610a42138b93181a1ec468e874125a2588c3c5842d0c1e0de4443d0a11a1e412493a8d028f6329ac39783170a661ec468d8885936218963b4876b0ce2189407147b192e63d744bd88472b7e)))) (q (q (ReplayFast.packedGroup 6 0x51c3fd8247057a05441058f3302b1082e15e8145041505660a282bd07aa10a40ac42bd828a1b7c15e8c750dc631cc1b98145057a31d43718c73048e56a45ab42bd848e1f5415e860b2866101215ec6df16ae0dcc0a287b10dc623aa123c145028e1fec12382bd02a2056415684290d160f5215ec247057a051436f839108250af61238735028a1b7c3d886e307220af45d244338fa64aca209ccd707ba1a1428b912127490dce39a8b30857b0ab45724247828a2d5c0a582472506056463a853b0dc61cc4639424796ae052c12385af028a1fec20282bd0b6a1e5c1b94405828a2d5c0a586072b42271c3719650848f0514123928302b231d43718c730e6231ac5ab4247828a091c45a84270809091e5ab814b0c0e091cad0965087ab2e543728b98857b33e43728cfc828b104c2198147028a1fec15e815113ae0f52167d5cd0e1a183c2f742bd857a372c15882bd180a2d5a15ec433028a180c3ea89d7102e125c2d782cf16ae0af43cf8994859f10cc0a286df059d125e2198497048e3034213854a892f051421986df16ae0b3e76483a90e06101c7e782cf1606186c7ed42cf87520e6c3819167080e25dc167825d06521d7c3d44453973a10ac60b44338296275c0a08b56882705141fbc73b23f10f5633987f50a9e16fc6258b2f092a31121dec82d058b08d4310415382a60b120a2c14502f20f540a282b107790f560a2942b16ad0ef60a286df16ed0ee65b283b90e950af60a58497130a265421d843d1305051600682bd077a1f5c0a287f5028e1fec4eb86df02a21cd41d482a907221ad4955834b062a014c81386bf08260c0436486c711421ea490085d0877b0af41ea8d0118fa2c8c691814719a21f7c09985b510020ef44ba8689121215b21eac2bd07aa1fec50185af028e1da40a843d5857a05140a387fb07aa05441fb8c83085210cc5d143f7a02625d439a897d126a24243fa87fb13ae1b7c66b83dd11a610cc39e875f0ec214941fb8adb109a35544d4860f047a042c533912304ba192c2e88d9b1acd0f561ea814488671cd44eb86df19ae234c48f83f704aa35521eac1470ff60544809897d126a25d44a783910e6a275c36f8cd707ba234c39e875f0ec214941fb8d55148a08f408583090c9622e44228d12857b05140a387fb02a2275c36f8824828b051415e42cf819a0b3c14642bdab4a114c3298453086617ec63981470bf6404c4b988cb085a315c3078a090e7a1fd43fd89d70dbe208cafe83a3057a0f5436b86d502d612b47d2867119121742229c433028e1fec0a889d70dbe204c338875f1be510ce21984530ca71e743f44453828e1fec0a884530bf7091c5ab4497a142052a229c39b08c22d7c134814a8867051c3fd8d9502a110163728c1286e752f458f42d189264b3a163c94102c1051e0a387f313ae194a0a3c147058e10cc41a82d102b331e43728c74828f05643728373058e10cc16884970866153c4eb8429028e2e521dcc3b9084e2d920acc3730866125c16383730a9e10cc4eb84291732051ea28814702b22bcc9c64373858e10cc1688373080a1b94219883518e9101621982c706e620d463c4373880a10cc16382d106e61b94213842908a5156639c853a88a7303c5ca83ff071a420a1b9c40508660fb41b982c708522c7c22985af0b6a15645d44453858e10cc1f68373080a0b441dc842708a62c7c3ee86df100225d44b9894f1eba17ec6b18d5b0d3f0ebcae345fb8fba20044b98f5d12ea253c48481330ada0ef4240828f0d461a7c39c87cb18aa571c62644538fa6114c62485fb25891d2e2158b7a88a732c46ac8da91af6364c5a3440588660fb41b982c705a21fec4eb86df0ba210143e4867708a61b662fe89c4880b10cc16382d10dbe42f420282b10415101621986df217a0b1c1688cd904150fb63fc87d313ae1b7c39594db190e26b480f83af16f90dce163843306e60ab415882d10417082c37289c686e710cc39b8405030210cc36f869d17f610b416382d10ab6171c2d783ed06e6345469a8aab1a110fb621987d320010dce37294c3141234aa168c7f90fa6275c36f867305a256f49fe86d9095a27fc1f6874b0bfa1cac1b987788bfb0acc151803486e70da4b0a85fd06e51d2e4eb86df1b42407c159803487db1b7c3fc82d127fa12b4ade89d7080a0fb45f78ef70566536a1dec80112ea242446387b707791b4e08f8bc08a7f19dc33c815c858f10cc39886df166210cc1638c050a7e1b7c3e9860525961d2a29fceaf09261b4a29bc53f0a6e478a369cdcb0dbe1cc429c87ab21121d54757805d0ff219cc36987d313ae28549198e5c935b1f4c33a89fe906b0ac466c44538ff230a21fbc42d08a62fb450442c7858e278c219873113ae1b7c80f8c1907ee060c01a8af3092620d21fbcc190dbe1cc480f87d313ae156c69c883508da2992163c2c713c61fec2198c050e62275c36f85d11802125c3048ebd20421a6c6438c2b00b23f4c579959503061fe41fb8d711422256a166ccd707ba25a417a42c788660b342e182c6859b10cc4f181810e621f4c4eb86df059a156c41a84930936407c5328d388ab719dc64542cd8866278c3fc87fb0e62275c36f8a5b0926126c1d8901f1692101401a82cd252e156c53289ad0476291c7638523156e19d46224a659f064f7c3d14a5b83021fe44f184330e62) (q (ReplayFast.packedGroup 6 0x336445a82d507e505262df86031b5e12cc40b40c9880e05040a4939308c6097413780c9256211743eb816f05520a8415783a9078a1afc25d828d0f3619c431188a5100e1ca41ed950282930e6c064d251055249440a08407256203249c9846304ba223c0a483c50f9a1f1c1d683ab211e101c9cc82b113f212ac45c414982820324958925100b2101c9c9846304ba223c9cc82b105421afc45c87f5029103262f29251077e4ac40a082a10192115c25140c9870e050420385c500b2032422f825d01c6188c45281610236534a0b7d2b107861f1c3e683c908c6231c822814982de423a0a0c40702820a1c24287d70292036c65c8806833b13148d04149880e0504242814925860aa439d81a92ad105262038141029229ec95887eb10120a1c24287d707522c0c7da8807116a1df415782ed0d7e0b1c205845d0d023f1421e8b3c82931bdc0a0c1410ff210e41b54141880e2c0c0a484070282091c46382a9033a4b2422e84632562138481484f10a7a0b0629a8670848f0e6c0a4c149048e101c4ae4247a562067420384ab048e0f241e283ad13f1091e0ce8149080e05be3eb816f00b20efc15084090d721b24182416f860e1b0c17e4149833a101c46092b102920f241e29089075a191c278847513f105260a4819d256205049648387071a427c0b782b1055e454c2788e7f12dd05be9648407078605bc3238a42833b05249588141033a1ccc16084070e060e6c8b388c705420abc58187331f3a1e4482286bf29922b9c7d8419d828206743f8840707520f0c811828f02a234dc6998d29004634820cec40702924ac40a083a907860f1402c902300ee1bfc0ce840d05421afc96d87d70eca168c45888a10596091a0cec5d114063d2a0b7c407123e124c1c386ff0cf905262d68609033a153c76484070fae4ac40b785550b1e515c0a486210a7e2ce41df84768a7f101c1e1853f07561bfc45883870cf9188625586208b5b18240ce8ec9080e4ac40b7855528ae05240a0925105620aa415089f90dfe22c41c383992112091c73f8f91030a2f7c49387c31699091e27884c50986091a2d1c5a30b5919f61e1830307560b4a310c67d13d60eb41d5862092bb2c0c203891f077e0ac415086ff11b20c1248fc407118d168e0d285a291731bfc4584791a08a3e742d246478c8e1e42447d04518c20612331c67b08132cdc20480348947128c21d843d0482091c9e0831f0c3e046c33144e18e664a4c27087ab086a1e9a1e7c1c7204d034611d80d0848f0ea49e082470c390b3616683ce89771c0c12e839b22ce0a843eb837107520ca416d888f09761ea2450d08921391c8645c88a082bb283c0ae41939e4e064c77646aba05e33cc0738ec08d531c8435486ab1e811c8679086a71e59019603287208817102c23148d380b612723cdc79b1f124542166d22f0599231e1e183ab10450cae78a8eb506563c62356c0cd01ba09c2249c73709261ab2460c5131cc1002e01d8039001522e6a6188b891630c14447845c912703bc1274823912611722bdc741118115562ba8491104505be3048555116215ec248814907b205ba33fc4e323f119f63e5867d0cfe05760ae83c4917356bc69a48b587860f1402c8f989143559c698489597ba33f21a4c39f1b2d0a5e3998297060302440468348852f1ccc3f88c8506020a5c1c2923d01c521d62ff95a0909b1cd4048808d268a0d1a192d24f064a48fc1ad9616906b0e7c3d3457980660e4459287350af120962fe8da090470f641e2481395fa16c458048119f5a009a3f4d40b146606fa2acc7d30ab11ede1a989528f3f119c374435f95c20d7c59646378c6e2042133cc9b04ce2db23cec7ef18c51e5e37c96108ef30a3c1a2834b1eaa366229fccb314e214fc96043d98f9a0f621b9c6f906e5156e339855a82a31fec0a847758b7e2c2a218c02b086105d628081748ca703dc329464b81ee192a3b4c0ef10e91b4e2b886d280d314e4034425b8c4e096a33bc00d1a450b4633b82d08ec3154c5884203836a080c2b981628807106489642e988060ba23afc7f917dd1d5627e93908e97579c522471d806230f2365c0f10d9511e629084788e33045c8b0471786aa2572227c0dd089d1b5e1108d788d9b00fc3664431803e10c2363c21b0e311ad60cc87168d1703d4ac1407f843601fa0bac21b02e902e611080b88d0b579c595465389fe46ca325c21b20d519260458d3a854f579c5364157854e055a1d0c649074224f20a0d2b1028118d639b869c8bf718d42fd4647855e016c1e4462182ba27e41e443d9875605741ec8a0e8c171d044b0898b1aea1e2a228c45116661c72206c40d141e182a2aac4070f9a15542a9816e888f538431a8446838b10fc0e24613919a4b42305ca57005e05ba2fdc7f1188d17be562924f1579176e21f871c8adb36ac2158b6f0b622dca2a5cc5f0b62316a256c5db0c25125e28b87788827077c20285f50f9a2cca202c1df0bed0f5601385f48603114485242bd87360c1c182877506e211720abc3c30792055c507425f80b200d2123c0dd063e10f492b420b88522d620acc42716a905160a2820b02b21fecb1b8076841705643eb81450416091c3998c6a848f056412386df056222543e59022848f05640a2820b0c8e1b8c12f420b828e1b7c39a86b505520e447aa834b06020bfc206902682b3) (ReplayFast.packedGroup 6 0x52c06d42a7898e175214cc8130b6a16dc640429785060a4406d872d1fce4db430692cb0f821dfc38081e50ff60e6c516853b0886174471b8e511c5a0bc417282fb1c26388c6e1946d01e2375c84680a31c4a19c46a0867d20690a4614180db04d224c429c8733143e0e6ca8190a112b6028c087420b8a6619c20acc159147105be39a83170a65056618e82a681b7032406d814516ae1b7c4eb8159041619ec18b86c902de0edc4fa80ab164a0fc2105c6e30dce12b20acc39507ba335c29a853d0eb619c418b874a81b7032406d873b23f2056206dc1590faa036c380855507e6102caeb415981b60a5c196815904160a6439d866d064a1f7c7b8828f087e0a42192c42917050a66190866d06da1f7c1d187ff1ee24a144ba897305320a4c241894f12d6232c92785450a920f5c41d8325116e23dc25a80c30a120c2c385436d8e7610fc3368429170a16c4629828f05230e34359956908c21ab4206420b82b20cb414b80db04161f7c39d843f05221cf4a7042918ffe25d44a7897b087e579c336870b127e0c241c983830c6e273a105c73b087e19b42a5880312f6314c14786ff18ce191439e873f0f3a20b20acc32d052e036c148820b0cda0564214842716ba16c493095990c5a15145ad432d852e036c2aa83f3065a56ec39d83210cda15541b687df0852277c4f08bad1ee21ffc942959905320a4c4ba897b090615142a4838d129e20ec1928caf127d0cb62aa8c7c852f20c41d282918aaa1a1c3e240db81b61cec8fc80db05220cb42aa83b92b6a0a5c2148bbf174e2e1c5e985b10fbe200c4bd8973108e101c5e7866b0fca15141fd8bb4880f10fc2ed87ef0c1e20b44ed873d047a53e43c542978aaa56d421f88cf08522f3c4e8828f052d0ee62aa842910622f5a196c32d074b1554adc436d88522e2a148c0db052231da196c43f0bc50a46148828283df1cec302938703de205a148c55506da31f20f7c7c10f7a1b2206dc0db05422de206dc55508a6118c0f783f316f2109c396842904162d742d8880315ba25d424089091236036c2518545191a57a42fc84b1178a2d820f7c46308a6155463b829116a62fcc5f18be70b62200c56e89750902242448d80db17ca32340f7961e8523118c2b6855508a6118c63b83f30e5a200c4ba897b1212246c423842b080e0ee410589c116d626fc95787df0902036c5b88545191a57a42588bc517d619ac4e8896b05220cb41d2878f233e23dc41e40db887e579c2ff89430bd63f8465480db0c6204043e087bb048a038a231c55508c615e41f9843f2bce09bc5b14579884e118e2aa8c77270e0fcc137c60522be1eec3e0872d087e3f6473d82452ba220b411a86290e36090413782cb09de526423044538aaa114c5ea855508c615e2229cc7708c6114a2aad0a912ea15542f2897b12764e0414782830dff1cec9178395192e2bc449f8311014a1cf492a8cd70a6a139c8c686710f82355433ecd3d083d1556064855518ee10a42aa8b968b4323cc8b1455581920a0c5ab85a10dfe1cb41ca91f9215225cc7ae87db0aaa10a45c78b912092184439e867d1041155685489731eba1feca8b8c6f0aaa31c2270d04909c24ea2141c68702a109ee263828305ee1f2413d44a39eea128a37fc72d23f24e1c302915f0f7a1f045ab86c9862e496c74592fb0ce1168606d87bf0f7a1684943873d13e51b0e33d8a3c8cfb10b4660464791d6032463946238e521bd46e4417b82f6059a2bcc4270af118861cd86f51ea115e62148b688aa700ac2bc406d803e01b20b7c68102dd00962a980248aa3154461246098f9a33822fdc761198517e6371925e8bef103c2fd45f5819245e22f9c0f720ad0f062348754857f310c7fb406b812201aa13dc3c104f60afa036c02b00d9129610a84a48bcb03245ab43f387e6109cabc43f387e62da22f1c3171fe2273a2d6c72f29360fc461a808d014e14743388e8b0f96070c0ec92908b47100421c82f48a7f1f5429f451d862e0bdc2108cc10a3a2fa2032c72f062e334ca6e8d5300c91556824924d0d1d0b3e18482ce8a7f1cbc96b453b8ff6545c2138c14873f0e7c338845c89f3023c04985f489c31cf446b434386862b62268c3ff08724922265d00915f512ee3e9872b0a7512ce6c394851ac5128e5f2842b16e10566214815889271d5c50d4463887e178a206c43f08c23f147ff8986880f101c5b9440b887e1fc493094e10c5a0b12105c20b2a95101e215842917cd0fee3f884f887e710a45f943c9887e1cac33a95dd28d611821e1c7f5152105262d88148875b34042da8b2287571b7ca6d8144870f08945f8436b95e63142183c2410596261ca3c42ed9eb62f242d341eb8ede1db4071415d83d60f0c152815c85ab1b7c6438144859709047d342c7806a1afc08c85a6805b00b424e8c2e85630ac49b641b9806a132c0dc42b18f9230b2157d3490f150aa696491750e3d0a8639691f8850f0774300855d099617da12ec0cd019e1dea123c5f30bf22054268954f241106a69ce85d082df13148ea41498b6a2cfa0a0cd6516a1034667687fe8193101c58180c91f6a0bac1fd40c98192050420392890fae14ec06880c9080e0504841928906ce287c2e280e30c461d620a0c82b01930324203957d01921fe40a0845706d505060648141080e1f5c0a4816f0b8e36320b7c7f9074e))) (q (ReplayFast.packedGroup 6 0x2f021afd4671dad0bb60868f1b06aa041c73481011d6a00e4042810b1e0e039417685890b223ca40c7850f0436431a176c0cf08da3f0c0868f1b06aa041c73481011d6a00e4042810b1e0e3c9c0cd82ed0b3a3bb41af8509099e3c8a1afc21701ca431a176c1071cd2042c7838f270336043478d835500c2040475a808501ca032c794863f0a1e086c8c3944503ca07a42e982ed1dfd0c067838e69031e06548b58ed682db19b405692ad0a4a05b217dca4728d10b4ea0c8ce685871dcc7a741bf837e052a14dc2d10db104ae3e98739055a04ac1fa902082571ce415683012b0e52243e98817058619e433a87c30f961f2437d843306e605e406483210d0e4bcc1c689290156139c184831115e604ac1f182d31046103c0b18a030ba20d7c76c8ed51cb60a6c772412b85f6409c924840d272624a420c8fc11f4204aa161c2ad0e721f4c16183f5871a0fd21afc35f15c61d4c7468ade87eb205c275834a87630ec41fa43dd887e0e541ee8cd70a2e19c455b810109d915b61888346855f4b444c788472aae3ab4157857a837307840dc45678ff2134403b8c308aab2b6c0b78ae28aa710a45cd454b90c2109c653454988d21c4cb3680988a8706dc29dc57517811326390881c895315bc24e43338fba2e245ec40058a1a1abc19993e9002a001491384a8821f32b408744a7893e129c17c82df05d61aa478b8f2b128e3d3a253ce790d4e1abc73b82e11cd1117e4ad808d021d0fb603b814a802317440084399a362129c79d86af1e3d07e62eb86d680ef10e41ff81f900ee4a243fc92070acd01de1bb89b105d201dc1ff843908ba0e64306872d07fe58241708e3b102d01de1f6807687330ffc21c845d075e3fdc21c892f2c2645f20fcd2eb075e25c436d89b1147e1c541ff831b1fee10e4380845f08ba297c1cc832309920ffc21c845d08be3fdc1e581f92c12205c1708e3d1c7238d47198e3b0f0214ea264c43907fe117c7fb845d075e25c41148a7f09921464975831b07320c8c7ad8bc9254914ee1b0850f21be206c3a842cba8d20b2c44342ef8ff60bba28ec4190419138621380c918b10bbe1779516856f1de401140658a3a2e642708d3301920adc0328150856f1f4c28e94291731067633a82b7062e06744fa86c889c3138468f87d10a3a1ff45cc451d819235ba285c42d2225138620884cb8fd62a0a1e9c7e307a623348064065801a34d463c87db084e051c3ff8c1312ea25cc4a78f5d06ee349c032869f1a59019653b8064898b24342f144c18e6210fc1cd8d711b2e407c1f080d7063e1d2a166c411059912ce75986fd2c4e06f415e42cd8dfa0b32256c6730de218d2251c7e30c260f4a14ac1452c65052662c829517e9002e0058074828305240a044978f9e0a040938b4e890703dc127447f80ce022c282907888c703d41bdc32f06f5118608c9141167111568f38bc088a3114461944538faa2ebc36141d78b2a3ee2054c0a90c0e5684226805d00aa01a2054cd41012218340548a472b42075c367844c81531ccc0548c05089b09f406482ba854f10fc19285e28147180439684c7054e429c20987bf0f923e1c051444b8e6a0e541a3925509aa1c8a221c7c10845103620792de881705143ff44078b2e167c14043f38b36165414043f192ea25cc48d8f5d09c10fae0758e6487d313f482143d78a3e2ac47e195b686c700fc03a91f501de3c220adc36302be0ec40ad43b98fda202a1dacf210a163ca21d9c1471ec50e961af812f0e861d4a1c9d2b7201626a21c1c7f907050e3e39886f9203e30641688034862711b42fe42858cee184468141d9948e2c4a0b6c8c5050a1c22053c58707d501961d7925b06264a4422580a700ca0e3c0b641c38dc225949ab40a78d0207640e18b25014e0fc21aec6e125c61d0c6af8cbf127224ec1ae8f5d12c256fc3c4878b0c2a254a1c1c3b3184d0ba61d7843905d10dfe33d84ab098a124423f436d80aa074a196c733148e0cb45089502865b1ccc52380e317ee394a189c3af089a496a17ac55300690bbe26585b718e10b963fd951685b7354c985429fa39613d214bd21d02990a4600d802c82b31cb4ab181590e5a124426293ac8507435c86640a98c1a02a4aad40a38e5a3e9c38f91d501460062132d0b5192906fe396860d2abe0a9a0b7c0c902dd05260a488aa82df06fc0a289d70dbe036c132828319ae05bc1ed8255087a3552132c283037e05143718623138d06fe0df87d50ffa036a0dfc0db0c1a06fc14b873b1096499c7ca87c1087e0ed412295d10a8620b20dfc0db0c1a079414b8321015a0b9413281bf08aa115c9d2837f256626e420c8e3b1c4e373c27d820f1bf20bcc16d80eb010a02748228db71c32216c6fb806106a2087449b41bf8d0e1fec06d8291052e0b940df860d04c21e4c12a873b015a0e34ab493a5051e0aac14f82f505de35ac4ba893b12124e0463b83e9025a33c410781d903ba35043f4872712fe125c24085d114161a4452784b285df02b439d9569071a0c840f282f105de4acc7178dc51c8a376c1a98f4685eb0bd417883dd14e6335a0dfc60d04c21e4c13282550e7602b41c69569274a0c4c07184c1127a06fc533949d2b210b9606d8297015a183410682e508324d1a172c0db052e02b4306873b05c90c9628e84ec85cb0e34ab4845b081e2f0a14bc2970522) (q (ReplayFast.packedGroup 6 0x97475a807f1e0e0276081850e80ff021403381011e4a1404072807f024a0404792850102ea39a40828f1b06a60d3c78e8f1908c623fc47e907510ba02745db8f22813b0394066871b19563c54929832108320d7c04e417582023c9428080e505ba00e4038823d02023c9406580c71c3241d442991c909e6061c0c7819506023c9c76b81190ff2161c67485691e3e11942ba8b3908a9049679681251e360424783806702023c9412f83731faa23fc47d827d12461d340ba437382023c9428080e50e8a0b7413ed07529dd097e783808502023c9428080e500ff01fc8b14125810a019c0808f250a0203941aa8785221617cc47e88fb1e0e21740928e8302063c7477f8e6900720dca12ec0011e42019c79481011e4a03fc07e8f1b1e0e097c791808b04ba3cb41aa87850be5097607d8e6902023c94794827d04ba3c7a13ec501007e4f9212ecf23011603f4783821b01fe3c6c07d8e6900ce040479280cf019a09f478c834f108617cc352877f04ba1ddc8d0800c84fb015c79180ff01f60404792827d05c60ce48b7844c85c739a4a988f1484fb11ac0808f250a02502212fc1011e4a140413e400182023c94794850100020b8c791825f1d6a09f607d8e6908c623fc42984db0819097e79481011e4a140412f8865120a118a12fcf2900020b8c7918475018e12a4734810502063c6c7838355069e3cb478c871b1fa232aca3385ff1e2a3b5c80c827d04bd14be4298c94895f21641bdc9050a550d7e0f48efe85c70404792850108c623fc47e885311ea21741718f1b01fe04240828eb51e0e39a401c91c909e614ba171c1011e4a38641a98355069e3c747968f1905c63ad46558f1504fa0dec78f805d192a39a408184af06be3c1a1bdd4a90bae0dea257c0cf018e11b401a84af1f861b144a042e39e3204047928e1901f603f47348f072c0a54c47338187031e3c5476b833905c510360d88f1e800304047928f290a02103475a80fb01fa118c7348f0702023c940728001033614be0c785278b223c9a231c1011e4a0394295400180c223fc47d885300fe000403a440d82023c94794850101ca02142068eed00c60894231440d82023c947948501081a3c1c0818e6900724f92287ce69095300e40808f250a024f92206cf29043602140808f250a0203942068463926e458a206c23d020229742c88664880f3b5c120c1831e4504360f8904d1969010e0828f1b00ce040479284ff02063c1c07d8eb5010a0fd442d868b1e3a219448288f301ca043479480431e4611ac67384b70ba61c04a648ca10c761dfc7d14043820a3c6c0818f0701f63ad4042868b1e3a386423784071e32010c120410d820a3c6c07d8eb502023c940818f0707ea219448284ff01ca190410d852f0efe0432203c71b082a17a476793dc8087010c459808502023c94067834f061a41fc03f87011dfe3ca42f684cc87eb32ac120c2f31e2904360808f2509fe019c0868f2300a203ec75a808502063c1c0828f1b01ca0bcc78a8043065e090442d809a848304040728e190d1624dc78e834f1e321c6ca6684d9082a1aec35b86f10aa2469a086c05101f63ad404281031e0e041478d81011e4a13fc03380e5019e033470c846b05e63c540218cab065e216c86488f30d160d3c25b8f1d1e321c04a908777082a209c3788ecf228212a2080c101020e3ad47348241021a47221f1c59d1e41060e0f281e91dfe046ca41410d821a3c6c0808eb5020e39a40c18f2d0482214442e83e307d74c146558321064e3c541b78f1887c73c8c9358f211e46060c79681071cd2040475a810d060a10d43ca86bd1e3e0974293868700190dee20c8efe8483041c734806102023ad401c808502163c1c0868f1b0196031c70c81870336063c0ca83011e4e3b5c08c85910b1a3c841da8f2904361b44427885311ce1a2c1f591b109423c7478c8f1f08ca029c145805b0069060e0838e6902023ad401c810b01ca0dec79381831e52090403a83bf8b1a063a120c3bf1e4214340c18f29021a3c6c1aa81071cd201840808eb5010a042c78380e5109e090449b82151dfd0efe1bd8f2703060e662c48f2883070dec7938183021a3c6c39e81071cd201840808eb502163c1c287821b27ae41d44298e692392063c2c883991e410dee0868f1b06aa041c734806102023ad401c808502163c1c07284f3109e0dec794850f043624da1bdc0e5020e040475a810b1e0e39a401c84f310a2217412091fd1dfd0906428885d109e043478d81071cd201840808eb5007202140858f0701ca09043458f1d06e7026c19382ed88323c62120c10d02023ad40858f0705da214442e80cf019603340638e190a1a14247908f2308ea468c2f6824128ce221c9648fc31dae165464c86b912822ce2176c85110ba3c6c6558f148307043478d8355020e39a403081011d6a00e4042810b1e0e039470c82ed1e4214340c18f2709e6213c42b88e70d1624dc4618f1d0436085410b8f291dfe3bb41b9837b1e290dce09081070216031c1b992050ff20f9c2038b7c86e70484063859f0b2e12842328b388307042c78381830436085c79482818b1a3bb20c1c2ed1e4214340868f1b06aa041c734806102023ad401c808502163c1c07280cb018e38649eb893710a622f48638e67030e063c18084631dae161c2c981831e2a15d41408b7d077e) (ReplayFast.packedGroup 6 0x3bfc2018f188187030c0818f0703ae3c842c4859d1e4e064477641d780f63c7c07d8eb5008a04047928ce911d223d442e8264818701ec78f81011e4a39a40618f21007e1e7a061c5890b3a064a03dc1011e4a01ec06180c10a0613fc27e8f2d1e423c8c21a85890b3a3c9c77683311cd2064c0eb433188da0004063805113e9075e79580010f961f1c3e681011e4a039406780cb019a031c70c8e6903ae3c1c4c389a31d6a3c6c01c878717f2361408b83271dfe09067688f1883af39a40808f250c860494427885510fe22744b69169228e04447488efe824b433c734407b80020404792807b024a3c9c2c4858d1e423bb40eb83311cd232ec7de82408663075c790800101ca04140818f1b1e0e085c0e0834f043f105478c41d78002087c08181d71e0d087e0c380011cd2062c76b811d00b615d41d48164824b01ec00085af043e39a4092819b0326066478383e7208a3b5a10fc5af00021f1c3e680c700a2087c2d4846d13e9087e0818f0701f63ad402880010f8e1f340808f25018e0f9c091859d0c2e3c840d08ed703e2010490c8f2308de27d2092c07b000204047928e69024a3c1c32183311dda0f9c091859d240a3c8402d8cbb113a24542dc856107ea085410f43f59caa0f8e0f2835f8192059a198c1251e0e097c7de826b90aa433a12fc2410001049600080cf019603344c38eb52392213c43f81251dda09068b4821f882e3bfa092c00107ce048c13591d680f700043e587c70f9a040479280cf019a031c70c8f1d00f63ad40928f070206268c7348f1b06a6090410f82231dfe3bb42ce8f2104be472442788e7176e3c8c24b835e84bf061c1d78af6848339a401c808501ca33ca092cf1d047a0494734810508b5075e0c48ed7019204742a14125843201ec75a80850002040479280e500c200e40218f270c86066c279884f10aa24dc44e83591652106c77f407b82023c9407d80fd1cd23c1c10c804300f63c9a021c58904be3c82000c1011e4a049475a82411e3e000427e84db1e4500060928eb500863c9c0eb8e6901fa3c1c0808f250c86039400084af09e500061208f1f024a3ad407e8f0703ae39a400081011e4a031c70c8003007600f476b8f1506623c843b48eed0b3e165c2304331824a3ad407e8f0703ae39a40218f27000203942ce8eed042e2fe2120c0431e4e075c73481251d6a03f4783819b02023c94321836310aa216444e890508c60304449412583ae39a40218f270002040479281251e3e09040c9949507c509060928f1f018e033c00080cd04823c1c4d18f1b03ae39a40808f2523924c14427885906420cbc19388f3120a3c5478c911124a63cb4380871b107a3c8a092c0c7019e000406682411e0e268c78d81d71cd20404792833123924c1442c8321065e0c9c4828f151e32444402e844d24a63cb434c871b024a0dce27e8f228663031c0678001019a090478389a303ae39a40218f2702023c9470c819303323b5c08c859f0b2e450413ecb3906bd09060eb8e690072010c793800102023c9432184f310a2216442e890502023c9407280cb28ce02642958ed709fa09020c1c1831dad075e0218f270002040479280e5019603ec0818eb51e0e190c0eb8f1f04fa07940f881e91dae3bfc0c1861d1e46174c27e85a1295109f607d8eb502023c940eb8f1f04fa3c840218f2702063c1c321800101ca2c1c4308865113a241429580c11caa064416ec59d1dd9075e13e8f21020a3c6c00081011e4a033c70c846d1562075c2ca8f2b23f61e1c3d4806484fb040479284ff02063c1c0218f270002194c47f88fd20ea23d442e918b04cb03ec75a81031e0e519c76b80e50196026413e81e503d2174c0bac61d1dfd043e83a8ce8808700040ba8f2104ca3ad416e80431e3e040479281051e36043c796878520e2019447e87a910ba0fd2087c06702023c9427f83311e3a039408794c90c760dbe2958f8d19d10cc60818f07020a3c6c04281011e4a03941a982190d16438c42d878707ea3caa087c1011e4a119c27f80670ba6043c77f85ed1cbe3c8a087c04502063c1c0828f1b01ca07a483f84a506ea0d4c08881150ac23c7476b810f009a4bfa021c2dd020a3c6c1328eb502023c940ba8f2109fe03941988f151956219448290710a5a3cb43c380431e550cc616e8001019e032c0638e1900a2162c2c685831462450461c87cf0d2a00348d388ad0b7e17ec0f0863885bb099475a81751e42000473482dd018e033c0668f0713463c6c64a885110ba0cc44b3435f9e363c5417190b519550b76734810104be3c9213ec0e50196519c04c8ce7080d09960808f25000205d479080fb1cd203f4783825f8b1a1da4776425d885a116a0bac5890003040479280cf0196033470c8f290a020004320863d1e0e3c9c0818987021239a475a8f1b00fe3c84092858f0b0a3192092c1011e4a03947958c950f0e4c5203fcf2900fe3c8c06580cd019e040479286411e0e261c75a8085020639a403081091e3614040928321065e0c9c78a8f1906de494c796870106aa1e1438b90710c2a45fc48141258196033406781011e4a190478389871d6a040c734826512cd01fe0808f250c823c1c0848f1b0196033406789871d6a040c734850108d601fc4b3955d10bd01fe0668321065e0c9c78a8f1924a61c0425b852f11ed000679480011e42))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5c42f8f2d20ea10d4086cbb71e410426734803900b611c4239846f08da2a547918f2124f23f32081c0151e3e0e0c02e80971e0e061c79589d7020211c42398a9509222f02080c05b08ae0ec207dce190e3a11b479192191e41033e0498e1904f9017600a8f1f030e0004a49805c819703b46b9809880bb005478f80c91d6a03b404b8f07030e386473482fd060a00e4a93805d0d32214442e80cb1e4e064c0cc8ed7208a3f3436987f903ca26cc2fa40cb802a3c7c18282fd0d3239a40648eb5012e3c1c0c38001115e3b5c0c58eed018f08ac2c88f2109fe013e01c952710a22174076809927ca079431d8270802b3ad400a8e690362214442e8b070856259a00aceb5018e006c010804f009a3c5476b80cb1e561a2402280971e0e061c000828d014e033c45188df2946005424740cf81da025c783818710be23fc583852b03ca07b431d830f1dfd032e17c8f1b1956217c4329075120a41c479694a719d23c82063c18700020202053c5030a023cb42248f28802b0054099829c812f061c00080971cd2029c77681890195029e04b8e69030e00040638f2b014e3c94067800129263c7c2c882f305f23c848138f151e363ad41978e86814f031c79580a7011e025c734818700020bcca89902705f23c5476b8eb51e36065c04280e903e241748958f271e3a216c2c8858d22963c8479483b51e5a019c10d947a818f061c0538af70462023c04b8e6900021b7c0a380fb0b22524c2c680c71e423c7c1da8f25236223bc8b6828d12923c540b886890d521baa07dc187012e39a400080cf9e4e065c065d0b71dad031e07b80010b22524c2c68f211e3e3ca41da8ce90c823e3a053c0971cd2061c00080c71dae065c793894b0b1a3ca476b800129263c7c0238eff03ce08f470c916d204e032478a8eb5041203a42a48f2301963cac17c8f1b20ba44ac78e885b046e06142c880a71e420ed423e80671d060d5479640cb9e2a163478f8689008e164479083b508ce46c4133848a818f025c734809d830e000485b4097847a01c40cd818f1e4e164404b409b8192058a04bc071047a066c79383bf076a3c840ca8ed7031e04640778187019214ec78f803f245646c203fd075236101ee06481648003031c06580010f8e01fc78380971d6a03ec734809b03ca01ec0c3819506023b5c1d3805302b501ee04b8eb501f639a407f8f1b00f63ca403f8f0702023c9407280cf013a3c62067c0610436140473280c390a6433a04ec0971d6a03ec734806101fe3c6c03d8f2900fe3c1c10d81011e4a190428080010f961f1c3e680e51c323b4420a8eff1e3a021c72b409b812e3ad407f8f1b01f639a403d8f2900fe3c1c10d81011e4a190428080e50136226c44f889d10a6241469295151e323cac04e8363219601d478f8f15006e1a6419c844c813b000404b8eb501f601fc0658187075e0c0204dc07b1e5201fc78381010c963c9204bc07b1e5201fc78381011e4a190428080e50a56240444e864b01363b5c03f8f07012e032c0f281e902e9026e0808f2500f63ca403f8f070c821404072804103e2288404c407f80f63ca406780cb019a261c0848eb51e36043476b807f1122026c0618eff044207b408a81d0813701fc42f80cb019a033c4c38eb5020639a401c80e5013501fe0868ed70196033406789871d6a040c734807b1e52214c8e4818b03323bb479385911e4201fc04e410d812e01ec794861b1dfe088400080cb019a033c4c38eb5010a040c734803902123c6c0808f2500f63ca428086ab06a60d3c10f8f1c812f174c04b810d1dfe049475a81e903da3c1c76b81030212060c02c82fc830700042e98097021a3bfc0928eb503da3b5c08e807b136a0f8a092c07b0002174c08689b51dfe025c0f280fd1e0e079c76b811d07524e6a086c1011e4a01ec79485010002032c20b8f1d08360ebc1138f19021a3ad407d80ff01fa39a478d8f071a4a190444e8893030e0c02086c001012e079420d8f190112105c78e835900f63ca411381011e4a03940868e6902063c1c320812503e2093c76b8187009a0842086c1011e4a01ec7948501007240ba04bc1011e4a01ec79480e5021a3ad404281831e0e040c0848e691e36018401c81910c7a01fc7938f2103ae1644776825d1e223bfc0618241012e3c740e7885a84bb14bc4484241882e00020ebc07b00fe3c8479481011e4a18f479382250b223bb20c8c1831e0e043475a807b013a3ca20c1c07b1e520404792864b024b01ec79481011e4a190428080e506f6227a086c1011e4a01ec79485010002039406580ff01fa3c1c320810d024a097478e41258246086c1f381850c32061c496889f049504360808f2500f63ca407e8f070c8203ec0728eed031e219c44d8853024904160f88182818700043e587c70f9a3864193824080f700040808f2500f63c7c06181051cd247d4427885510b2239c43f88f3113a24146748f210b1216747938eed04be45a478e8eff23ee088c0938ed7021a3c1c30d85d30bda52a4791410d8c86451c1f481e52a1a3c8a082c0c300f63c7c00081011e4a039408280fb0206075c78d8eb51e0e3c8404285890b3a3c9c776864300c6085c08687171dae3cb4026819110be21848308913113a45a42dc88671dfe15840f283a92a59064600087c702023c9470c8b07240607940f48321064e) (q (ReplayFast.packedGroup 6 0x33a07dc11b03ea033e06486a080af005402b8b1702aa053c63884291721015e0678f21028611b42bb857100ae3c940848e6901e6053479380fb1dda00540008e190c8618f47838f290a3e08bc5588fc302b63bfc8b48fbd10aa47248658eb51e2a023410083f302a609c20adc05b011e046c4ea4143821239a402b8f25029a3c9c07d8eed0ac2005478f8ca523ea213c43f81430c86065a0a1c01523ea215448a85b88213015c792814d1e4e033c79080fb1dda018c0008fc1009a0204783814301ee190c10b8a610212056c012810082b73c9c7928f070c863cac0ad82eb1e361e1c93d806482b73cac78f8a631e2a0ff43448d0e8213015c792814d1e4e033c79080fb1dda3f04783864314c2298c10b80f7009a0004040814f0286018c2b8846d02023cac08482eb101e345c0a380db0756343a084cf2b1e4a386478d82ff0f0e30e40328fc30a421ea2080c2f9294e3c6c796910b0a060d5441b40fb829a3c9c02b8f25019e3c842ce8f290c7a005458b81a11cd2053479380571e4a033c7908561002a1674794863d162e16e40cf891504d63c1a067c14d1e4e015c7928561002a00042a781090232064c321863d1e0e3ca47e0822f02b6067c822859f1cd23ad44d28271032200e404b81e51e3e03ec7918101019d0426084854f029a3c9c02b8f25093e000477685a50b52183c3fc87f1033239a47e0804d01023c1c0aa864308b231c468c8cc5085e0e8c1e94199802a32ec3b48fbd032f3c1c8b4861b1dfd04260a68f2700ae3c9427f849f002a00044d081091dda1694317862b01c60d3422c8f071f8239a4079886b044610ec78e4109829a329402d89a11e4e015c79280010326190c31e8f071e523f04117815b208a18ac75a810901c611041d84193829a3c9c02b8f250ac2005458b85b90342245465d8e68832333a40228296831f13c489e88a6829b170c02b8f250aea3c7c2b0801500022c5c85b8e69007e47d4427885110fe23740a68487091e3c840098687001a162459185911e5218540b98eec831b025c734418383423de209ed1691dfd015e02b867f284d025e93591c880af158400a84370aea39a478f803f0b86025c02b8f21029a239442c812da39201d475a80f1067a3c6a02bc51300ad025e78f84371cd23c1c077803f002a01d4427885110fe23740a684871e42004c2c8896d1dd9015e9da9132802b025c783801500ae39a40c98f2703323b5cb049044816751fc7914015812e3c1c0008187002a3c9432e80b304e2386402b8e6904563bb40c58ed70192080c8e28e7e824b0c84193832f1e3202a478a40b3812e3c1c00a8f251c32027202bc0151e4a025c7838187000238647bc8057086e45b403f809d8cba2a6203fc65d04e239fc129945680af00547928057030e3de478f8001013a3b5c610916d01923c547938563077631b202bc0151e4a061c02b95131dad015e79380971e0e06347768fa10c1a005479281871ef204b404b8f071e4e06347768fa11d56015c1078af7202e280a02bc0151e4a13a404b8f0700ae081402ece19102d015e00a8f25012e3c1c0c38001209639a402b82710cba3c9c0c9819902b63b5a02bd04b00ba39a200ac0971e0e061c0008015024a015c03f8e69114e0e344bc407f80ae049404b8f07030e000403f860504e101fe00a805d812e3c1c0c3822d04563bb40c5845d067a3b5a02bc12500ba3c8427f8015012e3c1c0c1863b00fe02cc02b812500fe02cc05f8e19002a0624190881706820cfc78d8f0505c501fe0c1863b024a017479084ff002a025c7838e19031239a4079813d00af55fc02b852b1e3e01fc47f413d9c32005409281891cd203cc02e8f2109fe019c1a088171e2a0cec19f813c83133e544534183824a01747908067002a025c7838187000209c41098229045e08b477f8f291e3a021c0c188a7239a0c843db8f1a8307025c7838001030e0494138822b1dda005470c8e6903163b5c7ca9028824b01747908015012e3c1c10082051dae049473481831e3e119c01d86e8830738648b8413d9e3639d478c4125a0960052063c0670002524c1798f1f1e2a119c023856319d223a446e903d10723a4c149813c80bb00540c39027002a149404b8f07030e000470c8e69018e017476b90290e76056c0c98aa90249056e029820101923f32092d02900a6080489e857312f242248dc405d80ba39a2081c9970609031e00a80b99c3251d202ec18b0332149c7764015812e3c1c02e82290172031c77680151e3e39a40c9818b1dae15d4116818704aa534c0b140b9802a3c7c0c38001292501760638eed012e3c1c0818001030e025c78380151e3e01740638eed292639a40c58ed708ae15d405c9289013502e602e80971e0e031c7768e190002061c00a8f1f292639a40c58ed708ae3c7411180631d6a03b413881e503ea4bb477f8117024a3ca428080b920a23c8c78c8715066e052a092c0ed010a00042c48f2109fe414478c80191e5a0d8483e932682073c9c0c9818d1cd23f0476b40c7818e017404b8f070456061c57b81850062007422b89e6818f3ad400a8f1f02063b5c04b8f07030e0004a498e690332031c793404f8456013a081c383012e3c1c115805d002a3c7c75a81870002016c08194930212040404880931e323c8c09281e502be115c1d388d4824b39a401c80ed264e) (ReplayFast.packedGroup 6 0x1140928e68808b0114096c01501f504966d7806c820301140f2931903ca001c31d80151f7a22748b488671dfe07d478340fba392039c8ed40db8efe1e843ca8f1b1e5a0d5483d40b3823203249cd40799cd2005403c407b91ce21fc250801302e501ce07b801523bd01b608c804d034201ea02bce69002a455a021ce7119d1001e00a8001000e3c7c0368ca31cd2010c78381b500ae3c948fa884f11ce21fc6748f210b223bb48b48eff03ea0b5a02bc05700da010c78381b5000e3c7c0008ca31cd200fc70c80731e42036c42788e7176e02ca06dc015025901ce28981a90a81010e064807300da010c02b85c902c501ce000806d194639a40038f1f002a079406d8f2500e6543c75a407383ca000402981fb1dfe085499180151cd200fc03940db808601b400084371cd203bc07d8eff01b6081c080884f11e64b347c8854109aa3ca42898f2318463c82080c0071e3e01b421b8e69007e005403a40db800e3c7c03684371cd200fc0f2801501b503ee0038f1f00da10dc734803f03ca00540fd80dba3ba3ad2021c06d000e3c7c02b80151c3217447ce81b7034a3c1c7348eed01de00fc07d877f00ea0404427885910fe24146bf916900860f2c77f8f250192036c0f281fd03f6472c75a8f1b024a260206dc0db1115040601f80ef002a01d4427885110fe23744b680130911010e0218fd51e5103ee0038f1f00da015c2e881b71cd200fc7ce8f0701de0694776801500ea213c43f8d7f12da004c07d86870a5103ee06483cb02a231ec2148f0c80db015c00a8f27258e280c0368e6901f604040649517084e10a45a58c151302054475a80ad1735040602b8f27258e001c78f806d1cd200fc00a807910ae230c06495170efe0e6c78d842701e20e0207dc057258e01b479380c92a2e109c60a838d137501b60368f250002015c00392c71e4e280c0d08fc11e0e03ec93d8f9081f73c9c5018f29154e3e94577863f1efe27b46e891f102de345a036cfc11e0e3c9c02b92c7140606843218d1701f62bbc4f6806d02de47c2036cf2700ae4b1c0038a0303423bb40318fc11e0e085c3218a6314c203ec5538fa515de04044f789ed146e3ca468b806d0fea34449648f231d0210bc3a692cf0dbe3d8a036caef1f4a3f0478380f71e4e190c776821700c6013470c85a7128211dc03686be82033f0478380f71e4e190c0268e190fe20034b1c8941058e01b6080806c81f73c9c7e08f070c86298453180f700ae4b1c50181a11dda085c0318001009a032400a8e1901f618dc3f8800d069a156c22c89411e42059c0f291870a0613f47968f230ee24b2207dcf271f823c1c32180071e3e015c9638a0303423bb410b801501f63c8467488ed113a120a07dcf27000e3f04783864314c2298c9638d1701ee015c50181a11dda085c031804d0192166c07d84ab02023cac3af8145190e2dfc0a840fb893e27bc3078d171a222ac42f395451b4a343c6028894800f000407d8007005706dca49400780563c8473480071e4a056c734400781f600ac7908015000e3c1c02187691e523bb432081a5162d001e00a802b1e4232ec7de80f309fe03ec0a6805b00ae06d4003816111e2080442c91c91d6903ee0a6802b1e42015c00a8f2702ae39a40aa8fbd02b63c9427f816501e63c1c00388f110b2472475a80c92745001e0a6802b1e42016c02b8015176e12847918465000e136c26c8a3311a601d475a867910a203ec42e8eff013245a40f28f9b1dd9059627f865311fe41d442984a1000e13ca0adc01509ca133c75a80971e45055e015805b00023f0404081a11e0e3bb42d2805b00ae0534064816703ca085c793802b1e4200540ab8f250ca632dc72a415780b6015c0a680c902ce00045168f90829b00ac79080150232046c7768eff043a45a444490611f7a241444d814d1e4e05547348fc11e0e194c79284e51d6a07a4074824882ab215400a8cbb23923c940a9c4e51d69053608c8eed02363bfc00a91691102217402b912700563c840a685d11f3a06dc7838e6901de1da479284e523fe3ad20a6c0011c3217243f590b712821a4c34a830282131c843b98f2c8057016c02b8e1922a6042477f802b007a044408e81191dda037c0a1c673166d037e10e846d002a4b245588f231e5245a42eb90be818b0464776821d023e047423680151c321a4c7dc85ab128213ec289851f1e463c94794858f0bae45a479388890c7a510a01ec0c9271500ae02b805b08da454c306803d005600a44eb933d27c21bb4795403d80ae016c8a9846d08661cdc0008e19007a031434a89411f86037c28c8725029504fe9d08b1c818b000409f90b700ae016c8a980c50d260c0a062c11f023a016c8a987371c32250434e86c1086a0aa47968fdd180a1c8201ec05700b6454c236815702123bfc0438015006a2bcc0b28143062610c421a8f2d007a3f040d082f91e0e0e3c1eb8eed1e363dfc794806306aa0314792403d8e6e0c4c21884351e5a3c54793827308da1a1c734803d029a0e3c41283d711824b247948f251aa218f49f2414d9cd23c5400a8f1b21823d2442c8eb5120a13948888f248287042477f80150002386465181a5036a39a47768f070e32050c13f8f0e82872154077801521963c52084c057019f016c8a9808f02362bcc2368737019e18340fd882525c1033e02d91530e6e))) (q (ReplayFast.packedGroup 6 0x5431d86510496086c79440b38006399c76b405980063b5c0f38115002a3c9c8c080588137000c76b84d500f3519c75a405b80063b5c448914480b3133c78f4057a32621ca029c0f50491010e675962b230100fe000809112b63ca40018ed7002a25a428b8f07160a03d410d8eff03ce175c1258eeb158500f66778eec8063014424e87371c323daa015c9d7000214c4a8a87811e3606b4796402580063b5c00a8239045e08d47768f071dfe079c4334007a3ea435c1f44003807a00ac00180251dda001c0218f211b5e167430280c902c6067c3304025807a3c7c00a802502363bfc0188e69007e465403c4031804a014c0218f21000e00ac01e811f25aa000c04d81b30cca046c08e8031003a00a40178e191562198c0b48fd10c0a063a029c001000e00ac012811f00060474018801d005200bc0b580431e4238642898f7b1f723f0c02b93990cc647ec79585a71d6a13540a28d2f2742189cac084e906220c1a012c16b007a000c00380591dfe02cc012805b1cd10096783803d1e3e00ac7938003000e18ec00a800100e201140e58855113a2ca475a808d00a656040b0815f004a0f640ae40b380b23bfc0158f270006001c31d801522d222247de891710aa16e42b080b31cd206cc04d40b38006001c00a800123923ad4ac08d81273501660598003007a00ac30d8ca500b209b400340b380563c9c0b5803d1e3e000c003863b002a3c1c02d8e690396011442a89150b72158402c405b809a36bc1af405982c6058402c8fb4808b00fc2794043800e010c01e8dae8087000c0228eb5008602cc7764043805605ac0008003008a3ad4ac0873b093e00f478f8007002a38642d2861f0c4e03647c38eff00863c92022c02b093e000c003863b002a016c79280451dda169430f86270caa187478380c31dfd0116003803d012a01a43028f1f00060054a5880451cd23c8c27b80e70a0a1cdc39690e9001a1a9408440c395fe2ca2022c05b1e4a00f478f8003000e0054a588e692392213c4738ceb1e52195411c8f07020a011202dc03d1e3e001c31d84ff01da0dba01ec0070c0a005401e8f2100b63c942728eb501863c8c0c6803d1e42030c79185050006016c79284e51d6a00ac003863b002a060c7e08eed1e0e03a40a781e9240e169431381748187016c036c4cf1e49016e01e8f210006005427f805b018623fc47d88532aba3c8c26d8eb5239239a4036809b03663bb4783821700f5030e01e8f2109fe001c31d80c3208639a2061c03d1e42016c0158f270006026c0d986531e0d016e2b08f2100563c9c27f80070c7600542dc89111226239c47f8bb71e46136c75a80ed0a5500f602d802b1e4e000c003863b002a000406280c31cd202047e0803d0342158477680cf0cca16e4488825b0c3e21fc30e813c819f030c734805b000202040d080c5000600f40038e190c9a1dd2061c0c31d6a0314236805b0056000c00a8e1900e2033c7928f830fea00f42b890ab260a0c842fa830306563edc04882890069033e0618eb5018a00548e48859120a215444e885110ba039c00180070c7614ac280850309fa3ca47968f232a1a024c1f58eff1e362ca40538f06818700542728f25019e39a407982830185033e272802b000e3f0433340c588da016c0158003000e0054000802f0052044408c811b1dda3bfc10e80571d6a56042728173111224140618e6901023f0424c8665093a05e455840c389ca3c94003863b01e600e202bc1191dda046c77f821d0222001c31d801502e641847de889b10aa2ca47838fc1239239a2015c003000e386402b80c300563c7c02d857508da00f48a9811d0c0a1cdc0a192e08057001c0158f250ca2015c00185c70b221dd404d402b80ae0004651802b1cd1030e000800700063864ac0873b0186480479240c3800e16fc0008057194639a40618f1f005700ac28083988187030c001805300ae11b401e849d0222046408d8eed1dfe037c0628e988187001c00080030c0a560470c834080af00040038ca31cd218ec79080c31e4a13fc079852b00ae23fa061c00701863c7c2e3800309ca3ad42ba805b000e1944794865d1e0e195c00a876b02c2133c77f90191e4607a42eb8ad88187001c32e8f070ca200046518e6901de0ed47908015007e01d442788e7236100ae003863b002a47d486b90428007030c0018eb50402001c3038667002a00ac78f80c31e4a000c75a82011e0e07ec77f8215000e18ec0f280f70496226c42991f51cd2000465140c380563c7c0018eb504023c1c0fd8eff042a001c0f2863b002a030c734803f01de4242061c0031d6a07ec77f805303ca001c000808103423bb408b863b1c3213542748f231f0e3ca42eb85070dad00ae0018eb509ca000c75a8201000e181c00080c31cd200ac33340c380063ad41008f0703f63bfc10a80070c7600540f28f2501ee092c061889a8073136c1b9852a8007000c734803903ca04b2001c12500063c9400381011e3e053400080950c0e079431d8015047a08340678f2109fe053c77681a12925053e10b886700f6225a067c05b019e053c040400382023c7c0c18eed03ca0054003863b029a3f0478388671132217444d9061042e05cc001809882ab3cb41aa8f1a829b03b40748f251e0e098c7bc41018202039c0748e69024b3f0478341018902001c0f281011dda) (q (ReplayFast.packedGroup 6 0x16247948519009e000c76b805b03ca07b403f8eff1e4a1404084400b812a013c78f8041002a39a4073800b0b123ca401e8fbd10aa4312005ce69009e3c7c02080031dae0054790800b109e239c43f91b101820ed4a38828080b7000c76b804f1e3e011c082804080b351bc44488f12361013e02084db009e3ad2020c0411d6a015e26f84dd00b9010679380031dae005404a80411e0e07c405f80131e52015c77f84cf1e3e158c02c8eed02263bd202cc5ed01bd015e0208f0700063b5c0f8801300b621dc02c4041808239a400a8f2700ae3c848e48855122a214446e884f11ce000c76b80eb099e3c7c2b18467236253442dd8e930a1a1b8c19940578962010404c8f29045e0004191851b1cd2024c23a80571dfe17b48d18069002607940f1801d0636157a034d1a3045e024c32a94a103d6111a02bc0031dae07b408d40419e4e000c76b80150002010423a80fb1e3e158c0708f7b00d2032c77681011dfe015ca3141019fa219ec049822914be0c6c16d40e18082000c76b8e19002607940f68eff0452038423a85191f860404a868d9b03c5040623a85191f864b24049802f003a04a409385a70cc6468a07dc4750126000c76b8e19099e014400992c9257213640f691531dfe2094339802f024e1022020c0411e3e133c07540419e423c9c0878eed00063b5c089801501f604040758f29008246c47c98f2b0a1a1e54796410f9e4e000c76b80150002069c04080511e3e4a7c9b840419e42119c0018ed70ac6019c0208085002a000408980fb1e5208bc08091b129a203043549471231e006444088891e32237448b82771d2627442dd410191d240f40f9918081f7324c7df8cea81d7000c76b81f3002503861148aa31f42048481b865e8197069c79380031dae005400080810b3201442be93711e3d02fe0018ed700823c9c00a80e9043607c431f91aa80d3000c76b8f271c3200042678f1f0ac6134c28c92c9012a00542ab80bf1e5201a42a0863b1f12490478340999cd2039c04c406980063b5c7938f1f0ac64ae40348ff51d5e280c8f8951f02de33fa05fc5d300063b5c00a859d0bda3bb477f821d173d026e307803d1102217405f80cb01363c1a065c51914be197426a91331d6a03ac1c58f1a817f11d428c8fc325924d8404d84d51e0e3ad432e80e701d644cc7348f1b05f22dfa04ccf231e4e0264792863d1cd2140400a80031dae00ec05dc4af00e9026670c947e80f7004c039ce192871004e04c801300e63c941798f2b05d63c6c3c380648027000c76b807b02263bb40098f25013202ec0018ed7002a095c0d781a71e4e3c1c32182508177026478a80031dae01ec08a8eff011e044c77680131e4a03b4020801500020be4a498f1b035e069c197912b1e4e3c1c4318643241a02ec46180bf04363c741be8f2912b6040204cce6900063b5c79280ed008200548ee407b80063b5c020801500f639a407091c880f73c9400980cb013201cc001805100f64b2403284d92572454c3788da11e560bac3c38f1a80f73c94009807b0133032c79280ed00063b5c02080150132217c43b80fb027104063c28f2c81f7004c00a80031dae01047928f271e4603ec73480510ac203b404c8865120a13f404a852b0c7a3ca490c8f2108da2ac424e880d0e6e4e3ca9f40cb9e4a03b40018ed70082005406591dd1cd1038608089808197004c79280031dae00048a694931e0e06bc77680ed00820382009cf251e3e00540018ed700263c9c06581111e41032e583810f10bd004e583885f10ee03b42b1918100260dd2039cf2501da000c76b8041002a045c79380731e3e158c583837510be004c15a40738efe3c940018ed7008201cc79184fd019501ce3bf8f2500063b5c02080731e52140406540738232045c79280030002047478380731cd20144040811f8b3a071a08ec11900020c8c60e92c88237000c76b804102590466792877f1e4213fc0018ed70082032a08bc77f1e4a000c76b80410222045c79040e181c232d208bc4ff0195044607680031dae0104082c5891e5200f4070d321110101b607d8e68807b000c76b80150b2200f2027c0031dae005402785890b223ca4776822528e222047de885d10aa4724734914d0209013e036804f00f639a2027c0e1009e3c1a070c0031dae07c4039404f9e4203b400a80031dae010403a8859120a13fc42788e70942004c0708eed03563c8427f8001009d038600a8cbb1f7a13fc04980031dae00043b491f728de3c1c78e8f290646256c1b38f2d221a3c6a03dc4db1d6a03b42378f2109fe000c76b800100a2020403d8f2701c2069c7839467215e194a070cf210126000c00a80011dda1694a0e81c70a360c8c1a681c11922088c77f8f1d15f226e4070930a80f7000c76b8015229a06bc7838eed28ce085c03d885a821302140018ed7002a00040898225208e51c41a688811a7a2174082d4671e0d0406428903d084e04da06fd4911791036677680c580063b5c08981f10082005465a88811f7a40f42a581368187000c76b800109aa026c75a885f10c2217404280e903e221dc830889d0186150406c8eff018a164406740d981d2000c76b81f101860054a31856122d23bb40d781a8818b000c76b80c50b1a033e65a8eec818b3c8403380031dae00540008f29076a086c4349471069a3bb41188bde8187) (ReplayFast.packedGroup 6 0x175c4029461158500fe05a80031dae009478f804700163c8c00a803f1dda010c734804f0b224ce4790404f9e3e002411e80031dae005479381cd0c7e158c58b8c211629010e01f8eed00063b5c02181151dfe08c40274043807e3bb40298f1b05d63c5405e80b5004a3c7c004821b00163c8c0018ed7002a00040218f1906b20d6c13b8f1d1e5a19248a58799113a023c046863b1d3a092a021c03f1dda014c78d834d004a3c7c00480031dae0054048806d1e5a0d8478e823712de3c8403c80431e4e52d475a82f91e56519c91892f880f3000c76b81e503e24a2c75a406d80163c8c004850700063b5c0b88799046218ec77f81e703f1014e0008353069e0d5478e8f191e5a02448a5403f817a0d340058f23004a3c7c23480031dae011c00485070436022c00a8113196a463c44088f500da39a40628eb500e23c6c1a7803f1e32014c17f83390152229a038c27300163c8c1758f1504ee3c6419a831f0e0212da01fc00b1e4600041a9834f06aa3c7478c8f2d007e145c31d854080db3ef442a80b280a71e843ca8154809f023c000834d01c6145c796836106b60bb478e4025804a3c9c0278eff011e014c118806d29ae39a2036c00b1e4600240018ed7002a0004030803b01de01d442788e703b60d3407185130219014e06c8152809f0094793800900163c8c0018ed70bae1ed45618e6911223de483081af019d009601280090436005431f804f049603a40a9404f91322174272800300f23b5a012c0031dae07c40a9400980163c8c0018ed71e52013c79380090a0a3c840128e69007613cc427887f0b3a033a012c23d1e52013c0058f230012141479084fd1e4a000c0128f1f0b3a00e60018ed71e4e158c11e80151dda071c08990271dea3ad2012c11f1ef100260048f2d00da3c7410c804f1e4e3ca40058f230116000c76b800100a639a401d80ef09e600e442a8359113a00640388025046a3ad43218eff1e4a079c35a84e51e3d014e0048f2d00da3c740278f271e5208f40058f2300063b5c000807b00fa014c1a983591e360064175823504723c5477f81c7022a079c03f82f91ef23cac78f868908d2201474988e510f901fe0018ed71e520024796800100da3c7403d807d00a60d6400c82351dfe079c11c8eed009e3c9c11e80151e4a015c3218eb5029e01fa03ecf2900ce3c8403182dc80f73ca4027823d000603dc07480f51e4a3ad478d808d02e208e41e740539e520024796852300da3c7410c804f1e4e002c791808b00063b5c000886f126e230c44b80711d6a0234025805303ca079c0578eff064208d4071836920ce3c6a029c21900163c8c0458937112e00548c380531caa18ec78d87991e4901c610c80031dae00540f8824880730184038400980723ad40018ed703e2002403d8f1e807301b478e83610432013c793800b1e46022c0018ed7007239a4030803b01de01c681684f28073002478f806d1e3a0d840278f271e5208f400180711e42019c01c84e51e4900e60058f23011603dc321803910e101c62ce83ce8013013c79380031dae158c038806300123bb40058f2308d2000c76b8047002a121c46d88e111e621e425a81390ba607940f38bc91dfd01c60058f230116013c793806d1e3a08641b080451cd2000c76b8563090201c407b80e901ea3c9475a8f1b05f213a479582eb09ce3c54351858126dd01c60058f23011608641b0846900063b5c2b1804720f2237c243404580c203bc816804480db013c793800b1e46000c76b80711e3e011c2b1846900da39a4022885111ba121a036c0031dae013c79380711e3e158c7948015000201b47968cad12b63ad40478ef5022a3bfa036c0031dae01c478f80471e5208ec000806d0a2a267c78c804f047a0d6c03e8933011e023477f82091d463ad44c9907e80fb002c7918f190e0a3c7c78d809505e63c5418688bb11f201f204acf1b1e32002c79187050e7a000c76b8f271e3e158c795878300ca18942c0938919f501c60018ed700da139475a81f100f501b60278f2700163c8c0018ed7002a3c9402b80f70c863ad40368e690076001c2798f1f10b200e6482803880db002c7918f291e4a03dc0278f270c86015c75a806d1e4211ac0388001011a256c796809505f2129c7958bfd0f0241d447f8d4e812b013c02b8eb51e523c9407b8f270c8601b47908001011a256c796800b1e463c6caae8c3e80db0004046895b1e5a08ec0058f230a3e01b4071899f069a0d9c78c8f1b22161e1448183c112563c7c3a7846d235901fe813811f1e4101b60058001195a08ec4cf93a080b73ecc34588bc809f013c794405780063b5c0f88012809f1624790800b1e46000c76b858d176e016c776404193ae00043c387811e361734796400b80ae3ad40058f0700063b5c0f880130a22013c78f804700820054061806c80b73efc65a400b80163ad426a805b1e4901a606e8f251cd203cc030800102063c741118305014e269caba8f1880b7013c78f8041002a01a442791f51cd206f402d4069809e3c7c02088e710fe33a47908589007a3ca202dc00b204e3ad2005c04f1e3e01040018ed7001606f402d8f2100d23c9400980ed19d213fc0f281ed20ea3bfc47f9313061d01a60de85110cba44cc02ed4250351016e02085891e52016c076809b1e49016e0058001008206f48b685911dda)))) (q (q (ReplayFast.packedGroup 6 0x1b843a187e1222610441c6842d00460a3c157949b1a8d000600b8f2900063b5c0098e690076002400a8001145200f2000c0150006000494f8ed71e3e3c9c2b18b15002607240be817f00163c8c00b8f290a0e11a4734803b000e3c1c24388db11ca23cc42c84b50e2647242e98eff291a3ad200bc0011e3e004c00480031dae00542ce85890b2a0724793857d26e100060098e6900e63c94079800b1e46002400b84351e5a142423680031dae00ec0038f07002a00040128f2700ea216448290710a563c6c31e8f29045e167428f8ab10392269c89c813e804b004c7348f2501e6000c76b803b001200542c48f29229e00f200bc0171e4a009477684e51d6a000c76b81131e56275c0098e69002a4724427887f02e647dc1128f1d1e5224cc182402580123e0c2898f2b13ae11b40018ed7002639a401d80071e0e002c791808b002a0004115859d0b22448c794880f069a141c0128f1d044e00ac0b88f1b01e2431a015cf1d1e5200247e18f2d0e0e20cc40d8673037634dc0b78676804b00242898f2b13ae004c00381031e0d005e79580031dae004c734803b0012001c783800b1e46005427e80f300ea216448280171dda08ac2ce859100563ca431e8f26802f00540098e691e56000c76b803b01e601d4427887f10a614944eb8009000e3c1c000947122d2089477f8f290a3e01a469e4013801200e4236800300264e0c0184013801200e400b846d000e3c1c02880130016000c0128f291562165401f92b522a648d42ff873702f24f4427a40258072005c79380071e0e00040288081034e3bb4064800b1e46004c79284fd00063b5c00a863d192631c41c388892572175c482891719ea3bfc29585bd026a03b40128b66807f002401c846d00263c940038f07045e147c5588639001a2864378806500823caa01cc0031dae3c7c023800b1e4611a40098f25002e3c9c2b1848711c221e446d887f27c6174c00480071e0e005401c8b1514b2069c2788eed0226324c8c08f2903ca08bc28f8d9f0bee18e201cc01700064a7a00bc013000e3c1c00581bd229a409c27840138012001c7838003002619740de914d00ba3dfa009c009000e3c1c0018e1900263e0c0288f790fea069c95c915309c6156c3788f2b0daa407c4eb840915de08bc53a8f9280273c9c0038f070016000c76b80151e3e158c00980171dda069c7d090271842481c75a8ad7179207b477f40179e4e3c7c0048513000e3c1c70c803905e63c5400b90e51d69005e0018ed70226018c0058f2308d2011c0038f070116010c00b88391186220401f404380163c8c23480031dae158c0238045091a044c0038f07002a0a4c09d8873008621ea022c0031dae001c78388e311b6010e461887f007f324c79480db1f2500e60018ed71e4e3c7c2b1800b1e4611a402380090a26001c78380011e56275c24388db10fe324c794822f073e3e4a009c0031dae3c9c78f856300163c8c2348047000e3c1c00a81e50026069c7768113027259c443e401380063aac76b8f271e3e158c00a8b148013001c7838e19001200e4009803f013a043a01fce6900063b5c01d800b1e463c8400a926c802700e40038f0703ca004c75a8f25001200fc079903b1cd100fe0038f07001200540018ed700163c8c7908bb711e221649818e69034e00e40f280131d6a41d447f88e911ea07dc77f81151e4a08ac282808b184614b479480410b1a3cac0638f268073002479080071e0e002c79180031dae005401f8f2500723e84734803b01e64ce201cc03f1e4a3c840058f231c3218ec01c80431d6a03b490d4043831213ac6cf4039807e3c940058f231e42141401c8e68807f002479080071e0e002c79180031dae005401f863b0cba195432d8f271e52010c02281a71cd2025c75a8bb709ca23b478f8915261101160038f070456002c79180031dae00540c28af72536481c0918eff078a175c1a14043800e3c1c01f86550012010c464800319ba19741dc865b1dae1c4494d89c30ff2266c0978ae3085a110429b83b31eca0e92021c181001100fe0038f07001208ac0058f231e4211ac0018ed7002a00047d082711cd206ac01d8f27012e3ad405b84e511ba2a3c78f403980063b5c00a803b01e602ea012c1f71d690026776800b1e463c845db80031dae044c0058f2308d6141400a800111d223b447a8fbd096e51bc8b491f71e523bfc78e808f12b610649d04007804a015c75a800701723c7a003c02500ae3ad40048f250c82002c79185070436000c76b801508d2001c73480c9008e120407b852b11fe240446f889d090e092c09a81e51b3e31c2012c0390012000c76b80251d6a519c42f885d20c2011401e8f20804b00940218f20804b00e401f800b1e46009478f846900063b5c02380090a0e086c04580150002144c2c8803d1dda22047de8063022623d4436883f28ee03bc78d8e6900e2012c1c4824c808700fc004821b00163c8c021955d08fd011601f800b1e460024283821b0116019c43480438072009478f800b1e46002428380031dae005407480ef1d6a39a4a5a8eed0226016201cc03f00163c8c0128f1f0012141c10d808b00063b5c7938563008a39a40218eff009e174c01c823102422f2475580091e4e18fc307823d19ea40dc330404f9e4e002c7918009004a3c7c2838469124a1b1a021c11503ce) (q (ReplayFast.packedGroup 6 0x1cd4535867700a20514854864721de33dc02787c100a6183c0258d0f214253b421d843d0651014e4b98f5d0cee4074517842d133a340a028c395293613b402a80510f9639f44fa4051862e0f7c92d842d07ba1b7c7b1873d089500f60288cc7007a0ba4690403d807a33dc0288cc7019231cc33b87db00a6340ca5f8b1900af1004441405380a2331c0648c7324e623aa01ec051198e19dc032803d00de34843ed81470ffe25d44b9894f1eba01dc97582cf1a3900f6681803d0c1e0144663806f1a420144663867700ca051c487874100ad00f60288cc7019219dc0328a6b00a634843ed81470ffe25f449a87f90a9e40c458c801d1a1e35843088f5f111a551468e8b93007a346a00ec54f270616fc00e8c4b130a3f342d3405780ee3472029c05100de331a028c0c918e623ac1e581511a421f44027c0c918e6109c9598c0c8097183c93a8284808f1f74a784045887e1312021c38d12520ab46ae404189ce13b201fce6d058500f61bf845280771b940324039800a204201bc427004d00be064842915f5009e0648afa803b180c4ab401b819231ea005c6052b41001e32c864f2a7100160038733000a002c2ff81bf03ba028c01b400b800a17fc3999293000e009c263801d07de11340058c1f0035009e00285ff0e664a4c00388750016009c0178af9006f205c3e08fda805f001c43a80050bfe1ccc949800b23f2006e399801b2b2213ba013c5ff0e664a4c013895e80371cccac8836d09ed001600387330bfe00143e983ef0ec61be43cb8c190f921f2c3e18679003230b41b581e118ba48d421284bf099e08ec1a44005800a007400d402d902e1f0420e401d8e6617fc26382b105ce135c2bf91d50e4606e40ef87c90eb60f6c52385f1013e0b2a00dc005000e1ccc2ff801d005e00dc01c83e1128600ec523801b134200b201dc7331cb100e60038733000a00bc2ff801d006e151c59387330bfe205c1cd84130f821eac20e843b148d00de3998007000a00bc00e85ff0dea4ed440b839b08260a443e08e7b083a10ec196402f83ba110c635402181fe0ae200ec0050bfe1ccc94980270bda12f2002c005098e17fc39980212ac212fc0488007102e1f049e0841f16660c64523801d105220d200ec5ff0e66001426380070042205cab084bf003a1f049e0831901222ccc52387332a4620d2010c5ed102e1f5c013401d8e66001c00284c700320c6414484c3012217fc00e80210e6618cc52387a31052107a010c007000a131c2ff87330986007400c84bf00421eac620828b0512007c2ff8b33134e03fc4f58e99162500860038005098e17fc39984c3003a006418c828901222ccc523401daabe091a00cc31f2bb254ca002c7330bfe205c04887330bfe174c3df84050be20014a3484f70a6a14f45238bdb134e00641a687a50efe1bd47c1801d1c1a38c47158e171c5209d416993e8803b00747108dcd1c3e382c673966d1955007600e80211b4e374a010c275004222a445f93e920f63772010c8f510ba339c6558dd4803b38547088e0f0a1a4ffa002c7bf246a10640f085ff0be2175420287d50fae001c453939b003a14e429a853d03a613945ed89a70032008401b80051b2a09c2002c7330f4a54240028e091c0237f4701952f1bfd00163bf9509005e00e47188db51c2e38a40ca8004807300e47208dbd1c9a392c70f8219032a022c28486ca807303d401d80391b661b34708403b9b7639247238e3f1c3a0654286808b04321b2a01cc0f50072393c3668dc68073019ca97850d1c42386c045805a805f37d46f58de11bda54bc6f1401d8f7e17543ea87d7246a07849cd8007114e10642ff80910e661dfc2e98e5309de033407280ff01fa027c3d387ab086a0074380831d006a11940178039007601847338de51bde37a46f88353011613f410c90e2807737046da8db91b7e36f404584fd00ce016a01cc84f10ae23cc46184b91c563ecc721402f9bbe36c47028e070076549c0bb84b8803b1f549a1831e800f1ccc2ff8039000e104cad08cb9109a0e4400e834b068a02941888019148e1e9a00ec0070e6617fc40b95a1197221342098039003a0c4419c82fa803b0e443e0884d0e660d1c20e80a512b60b043d3400780721ccc2ff85ed097e001c40b87c107222ccc20f8423133e029429e803c800f00e426184bf0bda024c2ff8733005e00741db86851666108c4cf8385062202941a581d90bfe568400340398bfe13e401c85ff18ba13e42f887bf0aba00fc05582f4807f17fc209873328d20a7c2b68a46807b1ccc1a3834b16260c545a7403984f6032401340338e82183439d816c80631d04157402b8a3a0d1a014c02901c50096188843b0841005e03b816e802b15141f8401380ee31da005c03300420aea003d3b52b21000e005800718360b341c684110dee004c37d8d4321b6000a009c00b0dee10440038c1b059a39b440480030f86368c6a1400b9a96002c009816f1a85004e0038c1b01923204219954c8017352c0038c1b248e26c46a3814707962a145448d490016353485482950e8225ec48783b3108e03e2005c00718362a2c23d93d9088a17643f98c8108522e841d78245038a11445a040098df21302001cd451a9a2a145448d490e861b840038c1b0006352c0b783b32a8a35a4ad98333044e25ec1a8805e800f0324b3440039a8a) (ReplayFast.packedGroup 6 0x3c00289751236000c043808b276a26c40b7800b1541003e0018abd002e17ba004c0c912ea007c095891b180a002400282a129ea0072004c7d30e62205c0018c05001200ac00781450116021401086f91d89008639884e709d608fc1c59528801f000c0a287310d0e02c40078087011602140448f011e623ae437688a709ce39ac00284eb00422f2479795811dde14a40c58eda80571b7401c401f946a281c214843313b10076043808b003d004e4ba8003002605bc015803500b200b49538045123600742ff8aa4803b021c045801c805b0c84a798083157610fc15383170bc610840ff802c80b325d40158035000605bc4b98f5d010601645258abb15821f7c18b807100ba10b4056832480bb207caa9805c80e3274c06484291455017639e8f3914dd01660158975006a020c0648059033a31da02cc02b12ea00d421994f70106067201ac00302de253c04580890e1a1c3caf890f90f6629bc39e93fb1582032452087390fa6246c043808b0bbe2abc2148f0b13c100ae001816f12ea253c0458089006a1c34af890f914de1cf401593fb158100ae064802b13ca50ac02e402b8856109c0154035806a28040648848806b000c0b7803513f625d448d808701160fbc4fb923b2b0e27c201ac4270192000c0b78a2b085600aea1589c0803f287491d8a22802725d44a7802b249e007c21380c90025007e4ba894f0056493c48d8087011601c401a807724e6007a01ac975127600ac4a7924f00e200d403b8564806b000c0a38083010e022c04287d707a20fe41d38cd919ba0a9414792e30d1a29bc33487f70f9e00d47818ebf03f6016201ac7f70fae25045a1803480e3000c00b8a00805703244ba807100ea004c4ba80710fa6246c03c8077084e53cc500807b1566323c015407b80ee246c043808b24fe45245524079810601dc36d8acc80eb253c00180891d1a43e45638a6e80e3253c03b8abb00e243e48688ac080e3000c04580892a6a012a037c4330295017e9c092bf249d00ae043808b003f2a9400ed23b07ee2a4a005d23b1519000e001800b01920074001800b0192007c50b92170192173c2d7802a80bb10a44de402b8fa253a4647802b1332289c4d5402b826649f421489cc803f000c00592170b9603243778a1c803b53a44a6400b80ba2afc3e9805f0006021c0458c8f155a002c490802b0bba2a6c30786030192499c00e400b8006017455f800b159e007c564808b0112255438690f92be22b4c39e93fb14dd017602f801f1592000c927895500563cdc54d401f803e277402e842b1419017602e80028057007c4ee8003010e022c4908429247628ec55687d7191d007e0018083003e01c40158ac90a9a1ef474580558e5e0c5c105402b80e2007c21680030c0e09a40458089087e10f421c843b15a6294c3f19559159e50cc39a83950f8200ac19480a12772117c3d3401f803e000c850838d00dd000e02a800300ea01ec4db8079019210fc51d84292c1a277203cc055000601d400f808b010e01540018075155a01e454d923b12422644569807d00f626dc02b8a530fc6207439e8c37085a10a44ee826100de33046aa8ac925e22b3a03ec055000601d4556860f0c224984569407b80aa000c03a8aad019228ec03d8079153501ee09985b324f901e6064800300aa01d451d83f700dd01d6064848500ea01e403d92170fa210a42e08a99139101ee90b85c1143901e6a7492170b5e49f403c8afb026215ac4e040798116021c91d891d1216485c2d7927d0fa2586c09a8a99133101d63e88a2329d210a47b989cc8007015455c8a9f242e16bc06485c1090a31c400189af026649f202ac055019253a42ff918880e7022c0428ec31d6d017e06494e880ab015456480c900be277430083fb15a6021c045814b03ba49cc012891914a61f8c0398acf28660f543e08dfb1666146c574407383ba2b4c043808b010a02243bf87412ab210b405682c9084228fc7584055819228ec02f89dd01060a1c0ee8427141a0c5c2d6929118fe01544fa4071819228ec037c4271419017e214801f819228ea008c16f06420ffc02f40078736061c003801f00221ccc3d540118dfa061c003801f00b626c403793b5002101be37e806f1531007ea9d843d087649ec08582711676291a003c187003e14e4003401f8b8a49ec4d8839b0de64b1c80a86fd057a1f1c1468f9f003e2362003c39b073a061c4d88bff24f60e6c399800b1e6e1e9c0b18555000e379c7f6401182c61554008406f8faa17445018e3680db024404980d301aa4d02034c7cd07c9019e370806480c71cd437e8bbc806f1f843708030805f051c3ff402780c62c74017803d0cea009c03280c915f623443a3402f80ce018c58e802f002e2c82017c027059a0192013c027005e00dc1748b0e806f00dc1198b22806f0f2c0318b1d08221bdc58d803715d61cbc021838d056e00f2031c06300d2032457d80430e8d01a60318701001a00f459180670dee0b348898b1b0e42019421687e10dc20aba033c0c90e8e2bea031c027005f2c842138aeb005e00f4268816e805f109c5758433005e2b5202fc0772c15017629f81ee80b71be450240598f7e1822029c90d0079014665e961a809f00f4027843309c22fd2027c4291701012e0a390a8807b00f460680c916e900f601e804b059a3482025c03d072a))) (q (ReplayFast.packedGroup 6 0x18c1c8800100061f440208816800f000c2088007099600f2003c00301921f443fe8b56800b08cc00140018e76000400180c9102a00146bb8c76800b205400180011aee563a000c00300021b7c9fc40018ace000403280c900061bdc20880070966009a000c0010efe1c040648005001a1f14213873b182d001600184110dee589437d87e70e4200fa000c77f0e02000c3a08001007a1bdc20886fb007d00062b380010192000c37b8cc918ea1f8c21380310a16303a000c66d0e8220643bf87010ace032400186a50fc21dcc002842d0822444c011803f0c1611740a4893b129e0de417c82e127764e9c422878b1cf20004024827712c601841e6894512b21ac40098e5e800b1f8401840038006001400787290e5601dc0a8400f801e006400e8005002e000a007c003001e1f6c00c8005002e00f494c8675097600442138c0b00363024308801f20263f7c62b80150a4a10b40ac8c06803f00640028003002e00f425d8c0b144a16dc8048026803700640028003002e1ee401e4011803200140018017007a1f4c785800f003203240028003002e00f425d82ef202625cc7ae867518e24a6403b801118de30dc3478015085a14940ac8c6c801f032400c80050006003c63e8427002e014c60b40198192000c0028b57062e005c494803c800b032400f801b000a002e5e38c76800b000c064801f00362d5c002816f25d60c441848ff70872002c4ba894f127605149dd93810e9248fc240828f00ca12c439980190b46355464f8fc51a79007e001800502de1a1c00680c90f8a109c2688c168037000c002816f001625d44a7893b028a006c33693bb2702120414783a10345006e00187db000a05bc0648c77084e30449398d0707ee015c67d94bf004d001601e80c9000a04ac00d401d886600f200dc14b16ad0016a44803c8007032463d85530036019400e8d17003e003401e8d37000634bc0a5866d03aa02b401994b9071a55a49d282ab061201ac002837719ca333a002c60f0c2249dc6854003803e003469b803d0036019400e8d17019231ec53e8a792c020c8418b85ad0e5e14cc1478005000634a200fc0c918f6007c697890d2c01007e00e870100dd00760648c7b2c022544667801d087e34dc3f1842d003601942ac803d003e019c6af8031051e16b4697401f864210fc69b87e3003610b40648c7b0746019453e8d29003e34bc3a084a32aae09e41ab90870615007e02a867b1d15007685080c918f60e34b00401b9362006c00f8ccf0042003469b87e3003a342c1d1802519fe1514420890708522e6c51680272c363a9c68b85af0a72265200fc01f004200f4336866b1a5e0f7c6944025803e1cd48778552804304ac00fc0c91669007600d960100361cd400e8bb10aa5007630f862b0c5a18bc00e81dd0c02009448c8ae8803b0324445400f801a04ac007800d28561fc43e983fb087e57441de95d6801f01dc006800f253250ac3f887d307f61fec21f882f04de57442279587105a0b147ec83b707920a6c178840f1f5611e40344019872e48f2008c04f18b1001e2088006801f19d46e88cdb0dba124c33a92990fa61fc424d831d1521002e005800f07ee051c85480110032003c339938c8033002c0a3802f0fba42a4695400b801e0fdc3ea800a801f00bc3ee800f003e0604010801d019211144c482430032109c4fe401d801e0072010c00f028e200c85487fb193a27ba00fc00f028e200c85487fb0282032414c8427193a2bb2007c1472152272c40183ad028e200c2d7802f0fb209b4200818114264e5c6c68683009a007c00782d928f20b7c66c810704b200a40b3401f878e05ea008c03d0022305a00ec147100642a44c64019828e0b94401400380060d72009c0031fc5003e1b8836508b50026686800d02563a84004400b93960fb415f4009819231ba002c3171109000e0018005001600640a28009003a4a745254009800600640a28009001e00140b7805f0096004c56640198006005c005803c8013002c00480190039004e3ae8012803b000c002804b028e003c0058ac10eba007200cc28f0006001400786210025003e0108003000a002c55e816f00962b4404186da80170324010801f00061be402d8d710056002c0a2814705aa188c2678f8309ca29bc6c18072801735c402d85170e621be480f812b0016022c04482d11362003c26680191e6100ae37c8003011602141d58797099e1394762402180060014010802f0efe0544001800500421ffc3728a6f0192285c0bc89e88043000c3ee8a6f0fb61f7c3d7800b010e022c0448021149229542ed843f0c1e53842f0873d0ece05143d68a4c80430084001400b800600ac0b7800b000a020c0168abd14a21f4c3ef8039191e00d455a8a6f095a1bc4339880105460acc34d85b10786125454b403980061cac2054035800600ac005802d14a21f7c002803b0ffd00b60018005005a011c537402d8056002c04185570fea00b425686f10ce60acc1688c44805b0544001402b800a000c0a387ff00431f741bb8a6e803b1ffc3ee8a6e80272f64537400b93620024398808b010a022437c812b00b6407c005800f00323aec26a8f30801f0014001839b0c46035c068400b9ae2016c00186f90e6205141d582d50cea188c6c182a909ca29bc26380728013000c0b7803c800b25d44a780130012) (q (ReplayFast.packedGroup 3 0xc37b800719920014004800701921ec40038cf9019231d400192170b5e34ac68887e300021f447858d050c221214013813300a2586c8078393085a241c21384b1047a3d7460782f71aaa1322004d4e50005001e064800f001a002c004800700060b34889804300ca10b401b803c801f00042b5800280130044002800d1a6219bc00080030fa203247858c7d00120ba4877894d19a2340468c85450fca241cb0d800e802300145ce8429019231f2006c00d000a032463e80030d2e56e2006c0070006142c00680652aa6262c49d8743000e00140008011007a542c74481c2802301b40ce400f890a009a006c003000e) (ReplayFast.packedGroup 0 0x21e3400140018ace)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41013 : (runProg 6 (evenMask 217) (s41013,get4 s41013 0) p41013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h84 h93 h96 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41013 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3094 u28 28) u58 58) u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z689,Z4239,Z689,Z689⟩,⟨(R u96 Z1426 96),Z5219,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2384 126),Z6318,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R Z189 u100 100),Z3424,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z847 65),(R (R Z4512 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6887,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3692,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1019 84),Z4792,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1986 7),(R (R Z5671 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2719,Z7337,Z2719,Z2719⟩⟩,⟨⟨(R u107 Z529 107),Z3866,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z4954 u36 36) u100 100),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2188,Z5833,Z2188,Z2188⟩,Z2884⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3234 u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),Z4282,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5273,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2430,Z6426,Z2430,Z2430⟩⟩,⟨⟨Z287,Z3489,Z287,Z287⟩,⟨(R u84 Z892 84),Z4627,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5399,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2611,Z6921,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z424 65),Z3739,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1076,(R (R Z4847 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R (R Z5696 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2767 u125 125),(R Z7590 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z574,Z3988,Z574,Z574⟩,⟨Z1235,Z5014,Z1235,Z1235⟩,⟨(R u107 Z2235 107),Z5859,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2923⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z765,Z4311,Z765,Z765⟩,⟨(R u96 Z1584 96),Z5299,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2463,Z6574,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z315 7),Z3547,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z935,Z4691,Z935,Z935⟩,⟨(R u102 Z1900 102),Z5417,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2647,(R Z6996 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z469,Z3782,Z469,Z469⟩,⟨Z1121,Z4890,Z1121,Z1121⟩,⟨(R Z2081 u100 100),Z5767,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2827,(R Z7753 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z592,Z4059,Z592,Z592⟩,⟨Z1328,Z5039,Z1328,Z1328⟩,⟨(R u107 Z2271 107),Z6010,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u121 Z2953 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z796 96),(R (R Z4487 u36 36) u100 100),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5321,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2503 u128 128),Z6760,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3637,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1003 84),Z4748,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u102 Z1961 102),Z5485,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2667,(R Z7134 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z488,Z3827,Z488,Z488⟩,⟨(R u7 Z1149 7),Z4932,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z5786,Z2136,Z2136⟩,Z2858⟩,⟨⟨(R u93 Z644 93),Z4119,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1375,(R (R Z5196 u36 36) u100 100),Z1375,Z1375⟩,⟨(R Z2321 u61 61),Z6114,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3119 u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z699 u94 94),Z4244,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1432 96),(R (R Z5250 u36 36) u100 100),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6346,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3430,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z854 65),Z4563,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5379,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2576,(R Z6891 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z368 71),Z3708,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1023,Z4796,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5684 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7418,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z547,Z3881,Z547,Z547⟩,⟨(R u84 Z1215 84),Z4963,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2220 107),Z5839,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3257,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z733 71),Z4288,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5285,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2435,Z6506,Z2435,Z2435⟩⟩,⟨⟨(R u102 Z291 102),Z3500,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z901 84),Z4639,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1791 u43 43),Z5404,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,Z6925,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z431 65),Z3754,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1081 30),Z4863,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2050,(R (R Z5700 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u126 Z2800 126),(R Z7594 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z578,Z4012,Z578,Z578⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5018,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u107 Z2239 107),Z5867,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2929 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z779 u32 32),Z4339,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1589 96),Z5304,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6626,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3568,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z942 u20 20),Z4715,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1911,(R (R Z5449 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2655,Z7042,Z2655,Z2655⟩⟩,⟨⟨Z476,Z3799,Z476,Z476⟩,⟨(R Z1127 u94 94),Z4899,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),Z5771,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2839,(R Z7763 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z596,Z4083,Z596,Z596⟩,⟨(R Z1340 u94 94),Z5044,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2278 107),Z6030,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z800 96),(R (R Z4491 u36 36) u100 100),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u1 Z1666 1),Z5325,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z6808 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z336 7),Z3644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1007 84),Z4769,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1966 102),Z5497,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7192 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z492,Z3833,Z492,Z492⟩,⟨(R u71 Z1165 71),Z4936,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u58 58),Z5819,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z2863⟩,⟨⟨Z654,(R (R Z4207 u36 36) u100 100),Z654,Z654⟩,⟨Z1384,Z5202,Z1384,Z1384⟩,⟨Z2332,Z6134,Z2332,Z2332⟩,(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3204 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z704 u94 94),Z4250,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5254 u36 36) u100 100),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2404,Z6378,Z2404,Z2404⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3445,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z871,Z4573,Z871,Z871⟩,⟨(R u102 Z1743 102),Z5391,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6895,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3725,Z387,Z387⟩,⟨(R u93 Z1051 93),Z4803,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2007 71),(R (R Z5688 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2745 u61 61),(R Z7450 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z553,Z3885,Z553,Z553⟩,⟨(R u84 Z1221 84),(R (R Z4995 u36 36) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2224 107),Z5845,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z2905⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3261 u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z742 71),Z4301,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1572,Z5290,Z1572,Z1572⟩,⟨Z2441,Z6530,Z2441,Z2441⟩⟩,⟨⟨(R u7 Z302 7),Z3506,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z905 84),Z4658,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z5409,Z1871,Z1871⟩,⟨Z2634,Z6931,Z2634,Z2634⟩⟩,⟨⟨Z453,Z3759,Z453,Z453⟩,⟨(R u30 Z1090 30),Z4867,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2055 u36 36),(R (R Z5704 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2809 126),Z7676,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z582,Z4030,Z582,Z582⟩,⟨(R u121 Z1276 121),Z5030,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5970,Z2254,Z2254⟩,(R u57 Z2941 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z784 u32 32),Z4359,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u93 Z1595 93),Z5309,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2485,Z6694,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z324 71),Z3609,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z952 84),Z4727,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1952 102),(R (R Z5453 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2659,(R Z7072 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z480,Z3805,Z480,Z480⟩,⟨(R u7 Z1135 7),Z4903,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z5776,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2849,Z7836,Z2849,Z2849⟩⟩,⟨⟨(R Z620 u29 29),Z4098,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1358,Z5048,Z1358,Z1358⟩,⟨(R Z2294 u100 100),Z6066,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z806,(R (R Z4496 u36 36) u100 100),Z806,Z806⟩,⟨(R u65 Z1694 65),(R (R Z5356 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),(R Z6843 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3651,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1011 84),Z4778,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1972 102),Z5505,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u84 Z2696 84),(R Z7249 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z514,Z3854,Z514,Z514⟩,⟨(R u71 Z1172 71),Z4944,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z5823,Z2171,Z2171⟩,Z2869⟩,⟨⟨Z663,Z4215,Z663,Z663⟩,⟨Z1390,Z5206,Z1390,Z1390⟩,⟨(R Z2342 u125 125),Z6150,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u121 (R u107 Z3056 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R (R Z4268 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1487 93),Z5269,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2423 u43 43),(R Z6410 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R Z269 u38 38),Z3470,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z884,Z4582,Z884,Z884⟩,⟨(R u102 Z1756 102),Z5395,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2602,Z6899,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z415 65),Z3733,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1060 93),(R (R Z4843 u36 36) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2016 71),(R (R Z5692 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2758,(R Z7568 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z561,Z3975,Z561,Z561⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z4999 u36 36) u100 100),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u107 Z2230 107),Z5851,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2914⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z749 71),Z4306,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5294,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2451,(R Z6558 u28 28),Z2451,Z2451⟩⟩,⟨⟨(R u7 Z309 7),Z3524,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z910,Z4667,Z910,Z910⟩,⟨(R Z1896 u38 38),Z5413,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2642,Z6976,Z2642,Z2642⟩⟩,⟨⟨Z462,Z3775,Z462,Z462⟩,⟨Z1108,Z4884,Z1108,Z1108⟩,⟨(R u102 Z2070 102),Z5762,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z2816 126),(R Z7739 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z588,Z4046,Z588,Z588⟩,⟨Z1288,Z5034,Z1288,Z1288⟩,⟨(R (R Z2264 u36 36) u43 43),Z5994,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z790 96),(R (R Z4476 u36 36) u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1649 96),(R (R Z5315 u36 36) u100 100),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,(R Z6738 u28 28),Z2493,Z2493⟩⟩,⟨⟨(R u71 Z328 71),Z3613,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z999 84),Z4743,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1956 102),Z5471,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2663,Z7103,Z2663,Z2663⟩⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨(R u7 Z1143 7),Z4927,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5780,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z2854⟩,⟨⟨(R u93 Z631 93),Z4111,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1369,Z5054,Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),Z6090,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3018⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3417,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u1 Z823 1),(R (R Z4505 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R (R Z5360 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R Z6847 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3670,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1015 84),Z4782,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z1976 102),(R (R Z5667 u36 36) u100 100),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u84 Z2705 84),(R Z7254 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R Z519 u43 43),Z3861,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1182,Z4948,Z1182,Z1182⟩,⟨Z2183,Z5827,Z2183,Z2183⟩,Z2875⟩,⟨⟨Z682,Z4226,Z682,Z682⟩,⟨(R u96 Z1421 96),Z5214,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2347 u125 125),(R Z6254 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u121 (R u107 Z3060 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3097 u28 28) u58 58) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z691,Z4241,Z691,Z691⟩,⟨(R u96 Z1427 96),Z5220,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2386 126),Z6322,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z194,Z3425,Z194,Z194⟩,⟨(R u65 Z849 65),Z4559,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,Z5376,Z1720,Z1720⟩,⟨(R u121 Z2551 121),Z6888,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3694,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1020 84),Z4793,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1987 7),(R (R Z5681 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2731,(R Z7356 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z535 107),Z3868,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1210 96),Z4956,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u107 Z2216 107),Z5834,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z2885⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3235 u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z722 7),Z4283,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5274,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u107 Z2432 107),Z6434,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u102 Z288 102),Z3491,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z894 84),Z4634,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1788 u36 36),Z5400,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2612,(R Z6922 u28 28),Z2612,Z2612⟩⟩,⟨⟨(R u65 Z427 65),Z3750,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1077,(R (R Z4848 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5697 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2769 u125 125),(R Z7591 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z575,(R (R Z4002 u36 36) u100 100),Z575,Z575⟩,⟨(R u57 Z1239 57),Z5015,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2236 107),Z5860,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2925 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,(R (R Z4321 u36 36) u100 100),Z771,Z771⟩,⟨(R u96 Z1585 96),Z5300,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2472,Z6578,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z316 7),Z3550,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z938 u20 20),Z4706,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1902 102),(R (R Z5444 u36 36) u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2649,Z7016,Z2649,Z2649⟩⟩,⟨⟨Z470,Z3784,Z470,Z470⟩,⟨(R Z1123 u94 94),Z4892,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨Z2830,(R Z7759 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z593,Z4060,Z593,Z593⟩,⟨(R Z1336 u94 94),Z5040,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2272 107),Z6014,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,(R (R Z4488 u36 36) u100 100),Z797,Z797⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5322,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6762,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z3639,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1004 84),Z4749,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1962 102),Z5487,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2668,Z7141,Z2668,Z2668⟩⟩,⟨⟨Z489,Z3828,Z489,Z489⟩,⟨(R u71 Z1158 71),Z4933,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5787,Z2151,Z2151⟩,Z2859⟩,⟨⟨Z647,Z4190,Z647,Z647⟩,⟨Z1376,Z5198,Z1376,Z1376⟩,⟨Z2323,Z6118,Z2323,Z2323⟩,(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3120 u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z701 u94 94),Z4246,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u96 Z1433 96),(R (R Z5251 u36 36) u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2393 126),Z6350,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3437,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z856 65),Z4564,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1736 u36 36),Z5380,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6892,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z3710,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1044 u29 29),Z4797,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),(R (R Z5685 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7446 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z548,Z3882,Z548,Z548⟩,⟨(R u96 Z1217 96),Z4965,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2221 107),Z5840,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3258 u125 125) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z736 71),Z4291,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5286,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u107 Z2438 107),Z6510,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u102 Z292 102),Z3501,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z902 84),Z4642,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u107 Z1805 107),Z5405,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2623,Z6927,Z2623,Z2623⟩⟩,⟨⟨Z436,Z3756,Z436,Z436⟩,⟨Z1082,Z4864,Z1082,Z1082⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5701 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u126 Z2803 126),(R Z7595 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z579,Z4019,Z579,Z579⟩,⟨(R u121 Z1270 121),Z5019,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2240 107),Z5869,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2930 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z780,Z4347,Z780,Z780⟩,⟨(R u93 Z1590 93),Z5305,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6630,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3572,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z943,Z4718,Z943,Z943⟩,⟨Z1914,(R (R Z5450 u36 36) u100 100),Z1914,Z1914⟩,⟨Z2656,(R Z7043 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z477,Z3800,Z477,Z477⟩,⟨(R Z1128 u94 94),Z4900,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2100 57),Z5772,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2840,(R Z7764 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z597,Z4084,Z597,Z597⟩,⟨Z1341,Z5045,Z1341,Z1341⟩,⟨Z2280,Z6038,Z2280,Z2280⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z801 96),(R (R Z4492 u36 36) u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u1 Z1672 1),Z5326,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3645,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1008 84),(R (R Z4772 u36 36) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1968 102),Z5498,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7198,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z493,Z3835,Z493,Z493⟩,⟨(R u71 Z1167 71),Z4937,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5820,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z2864⟩,⟨⟨(R u30 Z655 30),(R (R Z4208 u36 36) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1386,Z5203,Z1386,Z1386⟩,⟨Z2334,Z6138,Z2334,Z2334⟩,(R u121 (R u107 Z3047 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3205 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z705,Z4254,Z705,Z705⟩,⟨(R u96 Z1439 96),(R (R Z5255 u36 36) u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2409,Z6386,Z2409,Z2409⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3446,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z873,Z4575,Z873,Z873⟩,⟨(R u102 Z1744 102),Z5392,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2589,Z6896,Z2589,Z2589⟩⟩,⟨⟨(R u1 Z389 1),Z3727,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1053,Z4811,Z1053,Z1053⟩,⟨(R u71 Z2010 71),(R (R Z5689 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2746,(R Z7451 u28 28),Z2746,Z2746⟩⟩,⟨⟨Z555,Z3898,Z555,Z555⟩,⟨(R u96 Z1222 96),(R (R Z4996 u36 36) u100 100),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2225 107),Z5847,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z2908⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3263 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z745 71),Z4302,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5291,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2443,(R Z6534 u28 28),Z2443,Z2443⟩⟩,⟨⟨(R u7 Z304 7),Z3517,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z906 84),Z4659,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,Z5410,Z1885,Z1885⟩,⟨Z2635,(R Z6936 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z456,Z3760,Z456,Z456⟩,⟨Z1103,Z4877,Z1103,Z1103⟩,⟨(R u102 Z2058 102),(R (R Z5705 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7692 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z583,Z4038,Z583,Z583⟩,⟨(R u121 Z1277 121),Z5031,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z5974,Z2255,Z2255⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,Z4363,Z785,Z785⟩,⟨(R u96 Z1637 96),Z5310,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2487,Z6713,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z325 71),Z3610,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z969,Z4731,Z969,Z969⟩,⟨(R u102 Z1953 102),Z5467,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2660,Z7078,Z2660,Z2660⟩⟩,⟨⟨Z481,Z3806,Z481,Z481⟩,⟨(R u7 Z1137 7),Z4921,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2850,Z7851,Z2850,Z2850⟩⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,⟨(R Z1363 u28 28),Z5051,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6074,Z2295,Z2295⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3412,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z811,(R (R Z4498 u36 36) u100 100),Z811,Z811⟩,⟨(R u65 Z1695 65),(R (R Z5357 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6844 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3661,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1012 84),Z4779,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1973 102),Z5507,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2697,(R Z7250 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R Z515 u43 43),Z3858,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u71 Z1174 71),Z4945,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,Z5824,Z2175,Z2175⟩,Z2872⟩,⟨⟨(R u30 Z669 30),Z4221,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1391,Z5207,Z1391,Z1391⟩,⟨(R Z2344 u125 125),Z6154,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3231,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),Z4274,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1490 93),Z5270,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2426 u43 43),Z6414,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R Z270 u38 38),Z3471,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z887 u20 20),Z4583,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1757 102),Z5396,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2607,Z6900,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z418 65),Z3735,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1064 93),(R (R Z4844 u36 36) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2018 71),(R (R Z5693 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2761,(R Z7578 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z564,Z3976,Z564,Z564⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R Z5000 u36 36) u100 100),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u107 Z2232 107),Z5852,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2916⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z751 71),Z4307,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5295,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2454,(R Z6562 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z310 7),Z3525,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z915,Z4679,Z915,Z915⟩,⟨Z1897,Z5414,Z1897,Z1897⟩,⟨Z2644,Z6980,Z2644,Z2644⟩⟩,⟨⟨Z464,Z3776,Z464,Z464⟩,⟨Z1112,Z4885,Z1112,Z1112⟩,⟨(R u102 Z2071 102),Z5764,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7747 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z589,Z4054,Z589,Z589⟩,⟨(R u30 Z1305 30),Z5035,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2266 u36 36) u43 43),Z5998,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,(R u121 Z2949 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z791,(R (R Z4482 u36 36) u100 100),Z791,Z791⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5317,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2495,Z6744,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z329 71),Z3632,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1000 84),Z4745,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 Z1957 102),Z5472,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2664,Z7112,Z2664,Z2664⟩⟩,⟨⟨Z485,Z3824,Z485,Z485⟩,⟨(R u7 Z1145 7),Z4929,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5783,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z2855⟩,⟨⟨Z632,Z4114,Z632,Z632⟩,⟨Z1370,Z5055,Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),Z6094,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u57 Z3019 57)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3418,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z840 65),(R (R Z4506 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5361 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6884,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3689,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1016 84),(R (R Z4787 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1977,(R (R Z5668 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u84 Z2707 84),(R Z7255 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z522,Z3862,Z522,Z522⟩,⟨(R (R Z1203 u20 20) u32 32),Z4949,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2185,Z5829,Z2185,Z2185⟩,Z2876⟩,⟨⟨Z683,Z4231,Z683,Z683⟩,⟨(R u84 Z1422 84),Z5215,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2377 126),Z6270,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3117,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z693,Z4242,Z693,Z693⟩,⟨(R u84 Z1428 84),Z5221,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6326,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3427,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z851 65),Z4561,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1732,Z5377,Z1732,Z1732⟩,⟨Z2556,Z6889,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z366 71),Z3696,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1021 84),Z4794,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1990 7),(R (R Z5682 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,(R Z7357 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z540,Z3875,Z540,Z540⟩,⟨Z1212,Z4959,Z1212,Z1212⟩,⟨(R u107 Z2217 107),Z5835,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3254,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z723 7),Z4286,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5275,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2433 107),Z6478,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u102 Z289 102),Z3495,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z895,Z4635,Z895,Z895⟩,⟨(R (R Z1789 u36 36) u43 43),Z5401,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2613,Z6923,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3752,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1078 30),Z4860,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2030,(R (R Z5698 u36 36) u100 100),Z2030,Z2030⟩,⟨(R Z2770 u125 125),(R Z7592 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z576,(R (R Z4004 u36 36) u100 100),Z576,Z576⟩,⟨(R u57 Z1251 57),Z5016,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2237 107),Z5861,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z2926 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z773,(R (R Z4322 u36 36) u100 100),Z773,Z773⟩,⟨(R u96 Z1586 96),Z5301,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6594,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3551,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z940 u20 20),Z4711,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1903 102),(R (R Z5447 u36 36) u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2651,Z7025,Z2651,Z2651⟩⟩,⟨⟨Z472,Z3787,Z472,Z472⟩,⟨(R Z1124 u94 94),Z4893,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2832,(R Z7760 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z594,(R (R Z4074 u36 36) u100 100),Z594,Z594⟩,⟨(R Z1337 u94 94),Z5041,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2274 107),Z6022,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z798 96),(R (R Z4489 u36 36) u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1659,Z5323,Z1659,Z1659⟩,⟨(R Z2505 u128 128),(R Z6783 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z334,Z3641,Z334,Z334⟩,⟨(R u84 Z1005 84),Z4750,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 Z1963 102),Z5488,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2671,Z7163,Z2671,Z2671⟩⟩,⟨⟨Z490,Z3829,Z490,Z490⟩,⟨(R u71 Z1161 71),Z4934,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5788,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z2860⟩,⟨⟨Z652,Z4191,Z652,Z652⟩,⟨Z1377,Z5200,Z1377,Z1377⟩,⟨Z2325,Z6126,Z2325,Z2325⟩,(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3121,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z702 u94 94),Z4247,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u84 Z1434 84),(R (R Z5252 u36 36) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6358,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3441,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z859,Z4567,Z859,Z859⟩,⟨(R Z1737 u38 38),Z5381,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6893,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z3712,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1046,Z4798,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R (R Z5686 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7448 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z550,Z3883,Z550,Z550⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z4992 u36 36) u100 100),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u107 Z2222 107),Z5841,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3259 u125 125) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z739 71),Z4297,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,Z5288,Z1553,Z1553⟩,⟨(R u107 Z2439 107),Z6518,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u102 Z293 102),Z3503,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z903 84),Z4643,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u107 Z1808 107),Z5406,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2629,Z6929,Z2629,Z2629⟩⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,⟨(R u30 Z1087 30),Z4865,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5702 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7596 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,⟨(R u121 Z1271 121),Z5020,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2241 107),Z5870,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u57 Z2939 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z782 u32 32),Z4355,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u93 Z1592 93),Z5307,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2482,Z6650,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z321 71),Z3575,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z948 84),Z4719,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R (R Z5451 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2657,Z7049,Z2657,Z2657⟩⟩,⟨⟨Z478,Z3801,Z478,Z478⟩,⟨Z1129,Z4901,Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z5773,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2843,(R Z7765 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z598,Z4091,Z598,Z598⟩,⟨Z1352,Z5046,Z1352,Z1352⟩,⟨Z2281,Z6050,Z2281,Z2281⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z803 96),(R (R Z4494 u36 36) u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1689 65),(R (R Z5353 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R Z6840 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3647,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1009 84),Z4774,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1969 102),Z5502,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2693,(R Z7217 u28 28),Z2693,Z2693⟩⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,⟨(R u71 Z1169 71),(R (R Z4940 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5821,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z2865⟩,⟨⟨Z657,Z4213,Z657,Z657⟩,⟨Z1388,Z5204,Z1388,Z1388⟩,⟨Z2336,Z6142,Z2336,Z2336⟩,(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 Z3207 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R (R Z4266 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1484 93),(R (R Z5256 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2411,Z6398,Z2411,Z2411⟩⟩,⟨⟨Z247,Z3449,Z247,Z247⟩,⟨Z882,Z4578,Z882,Z882⟩,⟨Z1746,Z5393,Z1746,Z1746⟩,⟨Z2596,Z6897,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z392 1),Z3729,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1054 93),(R (R Z4839 u36 36) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),(R (R Z5690 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2755,(R Z7491 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z557,(R (R Z3927 u36 36) u100 100),Z557,Z557⟩,⟨(R u96 Z1223 96),(R (R Z4997 u36 36) u100 100),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u107 Z2226 107),Z5848,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2910⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z746 71),Z4303,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1578 u32 32),Z5292,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u107 Z2444 107),(R Z6550 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u7 Z305 7),Z3519,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z907,Z4663,Z907,Z907⟩,⟨(R Z1893 u38 38),Z5411,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2637,(R Z6961 u28 28),Z2637,Z2637⟩⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨Z1105,Z4879,Z1105,Z1105⟩,⟨(R u102 Z2059 102),(R (R Z5706 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 Z2813 126),(R Z7693 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z585,Z4042,Z585,Z585⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5032,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2258,Z5986,Z2258,Z2258⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z787 96),Z4367,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u96 Z1638 96),Z5311,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2489,Z6715,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z326 71),Z3611,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z997 84),(R (R Z4739 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1954 102),Z5469,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2661,Z7091,Z2661,Z2661⟩⟩,⟨⟨Z482,Z3808,Z482,Z482⟩,⟨(R u7 Z1139 7),Z4922,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5778,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2852⟩,⟨⟨(R Z625 u29 29),Z4106,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1364 u28 28),Z5052,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,Z6078,Z2306,Z2306⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3413,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z814 1),(R (R Z4502 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R Z5358 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),(R Z6845 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3663,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1013 84),Z4780,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1974 102),(R (R Z5665 u36 36) u100 100),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u84 Z2699 84),(R Z7252 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z517 u43 43),Z3859,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u71 Z1175 71),Z4946,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z5825,Z2177,Z2177⟩,Z2873⟩,⟨⟨Z679,Z4222,Z679,Z679⟩,⟨Z1392,(R (R Z5210 u36 36) u100 100),Z1392,Z1392⟩,⟨(R Z2345 u125 125),Z6166,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u121 (R u107 Z3058 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3232 u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z4275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5271,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2427 u43 43),Z6418,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R Z271 u38 38),Z3472,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z888 u20 20),Z4587,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1762 u100 100),Z5397,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2608,Z6919,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z421 65),Z3737,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1067 93),(R (R Z4845 u36 36) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2019 71),(R (R Z5694 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2764,(R Z7588 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z569 u28 28),Z3982,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1227 84),(R (R Z5001 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2233 107),Z5854,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2917⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,Z4309,Z758,Z758⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5296,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2459,(R Z6566 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z312 7),Z3545,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z917,Z4683,Z917,Z917⟩,⟨(R u102 Z1898 102),Z5415,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2645,(R Z6982 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z465,Z3778,Z465,Z465⟩,⟨Z1114,Z4886,Z1114,Z1114⟩,⟨(R u102 Z2072 102),Z5765,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2825,(R Z7749 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z590,Z4055,Z590,Z590⟩,⟨(R (R Z1312 u28 28) u58 58),Z5036,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6002,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,(R u121 Z2951 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3373,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z794 96),(R (R Z4485 u36 36) u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5319,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2498,Z6753,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z330 71),Z3633,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1001 84),Z4746,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1959 102),Z5482,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2665,(R Z7132 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z486,Z3825,Z486,Z486⟩,⟨(R u7 Z1146 7),Z4930,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z5784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2856⟩,⟨⟨(R u93 Z635 93),Z4115,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1372,Z5056,Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),Z6098,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3420,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z843 65),(R (R Z4508 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5362 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6885,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3690,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1017 84),Z4789,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),(R (R Z5669 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u84 Z2710 84),(R Z7297 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u107 Z523 107),Z3863,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1205 u20 20),Z4950,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2186,Z5830,Z2186,Z2186⟩,Z2877⟩,⟨⟨Z685,Z4236,Z685,Z685⟩,⟨Z1423,Z5216,Z1423,Z1423⟩,⟨(R u126 Z2380 126),Z6294,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R Z3092 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3118 u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z696,Z4243,Z696,Z696⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5248 u36 36) u100 100),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2390 126),Z6330,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3428,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z853 65),Z4562,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5378,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2560,Z6890,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z367 71),Z3707,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1022 84),Z4795,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1992 7),(R (R Z5683 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2738,(R Z7413 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,⟨(R u96 (R u84 Z1213 84) 96),Z4962,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2219 107),Z5836,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z2897⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3255,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z725 7),Z4287,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5276,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u107 Z2434 107),(R Z6494 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z290,Z3498,Z290,Z290⟩,⟨Z899,Z4638,Z899,Z899⟩,⟨(R (R Z1790 u36 36) u43 43),Z5402,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2619,Z6924,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z430 65),Z3753,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1079,Z4862,Z1079,Z1079⟩,⟨Z2038,(R (R Z5699 u36 36) u100 100),Z2038,Z2038⟩,⟨(R Z2771 u125 125),(R Z7593 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z577,Z4010,Z577,Z577⟩,⟨(R u121 Z1265 121),Z5017,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2238 107),Z5862,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2928 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z776,(R (R Z4323 u36 36) u100 100),Z776,Z776⟩,⟨(R u96 Z1588 96),Z5302,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2476 u46 46),Z6606,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u71 Z318 71),Z3564,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z941 u20 20),Z4714,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1905 102),(R (R Z5448 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2652,Z7035,Z2652,Z2652⟩⟩,⟨⟨Z473,Z3789,Z473,Z473⟩,⟨(R Z1126 u94 94),Z4895,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2091 57),Z5770,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2836,(R Z7762 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z595,(R (R Z4076 u36 36) u100 100),Z595,Z595⟩,⟨(R Z1339 u94 94),Z5043,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2275 107),Z6026,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z799,(R (R Z4490 u36 36) u100 100),Z799,Z799⟩,⟨(R u1 Z1663 1),Z5324,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),Z6789,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3642,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1006 84),Z4768,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z1965 102),Z5494,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2677,Z7168,Z2677,Z2677⟩⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨(R u71 Z1163 71),Z4935,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5817,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z2862⟩,⟨⟨Z653,(R (R Z4206 u36 36) u100 100),Z653,Z653⟩,⟨Z1379,Z5201,Z1379,Z1379⟩,⟨Z2330,(R Z6130 u28 28),Z2330,Z2330⟩,(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3123 u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z703 u94 94),Z4248,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5253 u36 36) u100 100),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2401,Z6374,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3443,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z864,Z4570,Z864,Z864⟩,⟨(R (R Z1738 u36 36) u38 38),Z5390,(R (R Z1738 u36 36) u38 38),(R (R Z1738 u36 36) u38 38)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6894,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z386,Z3713,Z386,Z386⟩,⟨(R Z1049 u29 29),(R (R Z4801 u36 36) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),(R (R Z5687 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7449 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z551,Z3884,Z551,Z551⟩,⟨(R u84 Z1220 84),(R (R Z4994 u36 36) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2223 107),Z5842,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3260 u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z740 71),Z4299,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1571,Z5289,Z1571,Z1571⟩,⟨(R u107 Z2440 107),Z6526,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z294,Z3505,Z294,Z294⟩,⟨(R u84 Z904 84),Z4647,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1814 u100 100),Z5407,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2632,Z6930,Z2632,Z2632⟩⟩,⟨⟨Z452,Z3758,Z452,Z452⟩,⟨Z1088,Z4866,Z1088,Z1088⟩,⟨(R Z2054 u38 38),(R (R Z5703 u36 36) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z2807 126),Z7661,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z581,Z4023,Z581,Z581⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5029,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2242,Z5871,Z2242,Z2242⟩,(R u57 Z2940 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z783 u32 32),Z4358,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u93 Z1594 93),Z5308,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2484,Z6670,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z322 71),Z3579,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z950 84),Z4723,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1951 102),(R (R Z5452 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2658,(R Z7058 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z479,Z3803,Z479,Z479⟩,⟨(R u7 Z1132 7),Z4902,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5775,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2848,(R Z7768 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z599,Z4095,Z599,Z599⟩,⟨Z1355,Z5047,Z1355,Z1355⟩,⟨Z2287,(R Z6062 u28 28),Z2287,Z2287⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z804 96),(R (R Z4495 u36 36) u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1692 65),(R (R Z5355 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z6841 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3649,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1010 84),Z4777,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1971 102),Z5504,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2694,Z7232,Z2694,Z2694⟩⟩,⟨⟨Z499,Z3840,Z499,Z499⟩,⟨(R u71 Z1171 71),Z4942,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z5822,Z2164,Z2164⟩,Z2866⟩,⟨⟨(R u30 Z658 30),Z4214,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1389,Z5205,Z1389,Z1389⟩,⟨Z2339,Z6146,Z2339,Z2339⟩,(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),(R (R Z4267 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1485 93),(R (R Z5257 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2415,Z6406,Z2415,Z2415⟩⟩,⟨⟨Z268,Z3469,Z268,Z268⟩,⟨Z883,Z4579,Z883,Z883⟩,⟨(R u102 Z1755 102),Z5394,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2599,Z6898,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z398 1),Z3732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1058 93),(R (R Z4842 u36 36) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2013 71),(R (R Z5691 u36 36) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2757,(R Z7529 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z559,Z3974,Z559,Z559⟩,⟨Z1224,(R (R Z4998 u36 36) u100 100),Z1224,Z1224⟩,⟨(R u107 Z2228 107),Z5849,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2911⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨(R u71 Z748 71),Z4304,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1579 u29 29),Z5293,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2446 107),(R Z6554 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u7 Z306 7),Z3521,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z909,Z4666,Z909,Z909⟩,⟨(R Z1894 u38 38),Z5412,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2640,Z6965,Z2640,Z2640⟩⟩,⟨⟨Z461,Z3763,Z461,Z461⟩,⟨Z1106,Z4883,Z1106,Z1106⟩,⟨Z2064,(R (R Z5707 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7737 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z587,Z4043,Z587,Z587⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5033,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2261,(R Z5990 u28 28),Z2261,Z2261⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z788,(R (R Z4474 u36 36) u100 100),Z788,Z788⟩,⟨(R u96 Z1640 96),Z5312,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2491,Z6737,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z327 71),Z3612,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z998 84),Z4741,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1955 102),Z5470,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2662,(R Z7097 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z483,Z3822,Z483,Z483⟩,⟨(R u7 Z1141 7),(R (R Z4925 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5779,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z2853⟩,⟨⟨(R u93 Z628 93),Z4107,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1365 u28 28),Z5053,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z6086,Z2310,Z2310⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3415,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z817 1),(R (R Z4504 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R (R Z5359 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z6846 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3665,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1014 84),Z4781,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1975 102),(R (R Z5666 u36 36) u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u84 Z2701 84),(R Z7253 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z518 u43 43),Z3860,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1177,Z4947,Z1177,Z1177⟩,⟨Z2180,Z5826,Z2180,Z2180⟩,Z2874⟩,⟨⟨Z680,Z4223,Z680,Z680⟩,⟨Z1393,Z5212,Z1393,Z1393⟩,⟨(R Z2346 u125 125),(R Z6194 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3233 u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z4276,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5272,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u107 Z2428 107),Z6422,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u102 Z286 102),Z3475,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z891 84),Z4623,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨Z2610,Z6920,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z422 65),Z3738,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1072,(R (R Z4846 u36 36) u100 100),Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R (R Z5695 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2766 u125 125),(R Z7589 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z573,Z3986,Z573,Z573⟩,⟨(R u96 Z1228 96),Z5013,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2234 107),Z5858,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2920⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z762,Z4310,Z762,Z762⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5297,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2461,Z6570,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z314 7),Z3546,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z932,Z4687,Z932,Z932⟩,⟨(R u102 Z1899 102),Z5416,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2646,(R Z6995 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z467,Z3780,Z467,Z467⟩,⟨Z1118,Z4888,Z1118,Z1118⟩,⟨Z2076,Z5766,Z2076,Z2076⟩,⟨Z2826,(R Z7750 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z591,Z4057,Z591,Z591⟩,⟨Z1322,Z5038,Z1322,Z1322⟩,⟨(R u107 Z2269 107),Z6006,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u121 Z2952 121)⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z795,(R (R Z4486 u36 36) u100 100),Z795,Z795⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5320,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2501 u128 128),(R Z6754 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3635,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1002 84),Z4747,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1960 102),Z5484,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2666,(R Z7133 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z487,Z3826,Z487,Z487⟩,⟨(R u7 Z1148 7),Z4931,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5785,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2857⟩,⟨⟨(R u93 Z641 93),Z4117,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1373,Z5193,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),Z6110,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3422,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z845 65),(R (R Z4510 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5374,Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6886,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3691,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1018 84),Z4791,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1984 7),(R (R Z5670 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2713 u100 100),(R Z7322 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u107 Z526 107),Z3864,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4951,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2187,Z5832,Z2187,Z2187⟩,Z2878⟩,⟨⟨Z687,Z4237,Z687,Z687⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5217,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6298,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41013 ok41013)
