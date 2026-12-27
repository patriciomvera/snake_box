import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s37084 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 891806189405683744) (lf 57349)) (node (lf 11476983971) (lf 981901276059746388) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228129) (lf 918839882200711232) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332690034767) (lf 6272586614173472079880) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1187977) (lf 3244369) (lf 8560199068592405823526) (lf 1187977)) (node (lf 90068884532267570048622602) (lf 1117021359777448042) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 118211393151171) (lf 1117012562409111624) (lf 118211393151171) (lf 118211393151171)) (node (lf 16577798375) (lf 6493920523659648335884) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403094675) (lf 864776899690758172) (lf 8560289157077627813956) (lf 10403094675)) (node (lf 11879702701) (lf 94564443029548) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301325) (lf 9150612001129799385178) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 7674737324360576057356) (lf 811091) (lf 811091))) (node (node (lf 120409073885339) (lf 963872584167505978) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 1103503965503078436) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 909809593067438102) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335429) (lf 3391797) (lf 1044942872669356064) (lf 1335429)) (node (lf 125905692565667) (lf 117656804655190) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 8043735284817523802176) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 6493992579054663139336) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9887797121271134789642) (lf 3473755) (lf 8191264189316566958122) (lf 9887797121271134789642)) (node (lf 26941055082509) (lf 864776895194464284) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 954875277631717452) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 6051225687487578062860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10537312403) (lf 94567329038380) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 1116987273641721900) (lf 12148170899) (lf 12148170899)) (node (lf 6375989319) (lf 9150639028225121796196) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 882786895388737556) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635340) (lf 954868679756480523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 954863184077553718) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232641372183) (lf 1103496269726875696) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 84666153697306) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 999889283538419748) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 1117012563684425818) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412128323) (lf 1053947873035288640) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007363) (lf 855758700152291336) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3359079) (lf 909831583300042808) (lf 647215)) (node (lf 6936768500368374268044) (lf 9150539909450900865052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206509478091) (lf 9150548947436481200212) (lf 129206509478091) (lf 129206509478091)) (node (lf 199018786078794) (lf 909804095509102604) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1237015) (lf 98962489376779) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 864790092018352180) (lf 103915996995749) (lf 103915996995749)) (node (lf 62128917192783) (lf 1103492968507588616) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 7453340371076686266388) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 1116998270033264704) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1053942375879884854) (lf 12953559213) (lf 12953559213)) (node (lf 9076798001593970114710) (lf 1103509466953613406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211543) (lf 7674611231267590848538) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 882796790993584166) (lf 13221798021)) (node (lf 15637815461) (lf 136348770959456) (lf 15637815461) (lf 15637815461)) (node (lf 954875284410613892) (lf 1117004865827602504) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108474179749) (lf 7453376393276635529224) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7600842271574581133446) (lf 3539315) (lf 7305793463174249873470) (lf 7600842271574581133446)) (node (lf 1450159) (lf 9150395803058917769260) (lf 1450159) (lf 1450159)) (node (lf 44535388872717) (lf 1026938369496318038) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7453250294686092181516) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659209) (lf 100064618610742) (lf 10134659209) (lf 10134659209)) (node (lf 34638307581975) (lf 1026919677798645812) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1103486372377247766) (lf 5839167571) (lf 5839167571)) (node (lf 2023647) (lf 909809593067241494) (lf 2023647) (lf 2023647))) (node (node (lf 14966579351) (lf 9329049672) (lf 14966579351) (lf 14966579351)) (node (lf 11732412989545260630046) (lf 918836586081779770) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 5682263782215928414216) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522847) (lf 7674728324857902694426) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548869) (lf 3309867) (lf 891809487940616224) (lf 548869)) (node (lf 15235113123) (lf 116557561462868) (lf 15235113123) (lf 15235113123)) (node (lf 4362592289) (lf 105559559307328) (lf 4362592289) (lf 4362592289)) (node (lf 105784551419033653416149022) (lf 7305604282303086018568) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 352267) (lf 3391829) (lf 7453277332776530870314) (lf 352267)) (node (lf 102815948431523) (lf 774704904257503260) (lf 102815948431523) (lf 102815948431523)) (node (lf 963883583311200390) (lf 7516979272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805324288167) (lf 7305577262904345001996) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013723795) (lf 85771235885084) (lf 8560289158177139441734) (lf 12013723795)) (node (lf 11879686289) (lf 8412670155297269645356) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 1053967664244621408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023669) (lf 8560226075896518934540) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 1026922978682372154) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023605) (lf 864791191529979958) (lf 66524816023605) (lf 66524816023605)) (node (lf 1531270608053633044) (lf 1103489671985922086) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3416479) (lf 7674701301061115166742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3522869) (lf 999910174259494944) (lf 1335431)) (node (lf 15369347237) (lf 1026938372113596502) (lf 15369347237) (lf 15369347237)) (node (lf 97322144410151951708749891) (lf 954868681635692608) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 7674584199774221926408) (lf 1859683) (lf 1859683))) (node (node (lf 95118293049477) (lf 3244383) (lf 909823886718599216) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 9150449837458353291292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12101424440460528091144) (lf 9150548943038434689100) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 66527500755017) (lf 693631312187310092) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136283283) (lf 864790093561856052) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 7084369478396991160372) (lf 12550824099) (lf 12550824099)) (node (lf 1712335) (lf 1117019159479058534) (lf 1712335) (lf 1712335)) (node (lf 8121147495) (lf 738671706507608084) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186389) (lf 981890281211904064) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911211163) (lf 963870383332311094) (lf 105015911211163) (lf 105015911211163)) (node (lf 12618104422856248672278) (lf 134703462531128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 909811792090497050) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3277119) (lf 7453367401470543560740) (lf 4630618117)) (node (lf 15503515811) (lf 126452897726560) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 9150611986836148224064) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 936823494652919816) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302673) (lf 3359083) (lf 909834881834975288) (lf 1302673)) (node (lf 8707709974640019669132) (lf 981870488190664732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410416439491) (lf 1053958868151566420) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726115) (lf 7305649320498383061004) (lf 15906726115) (lf 15906726115))) (node (node (lf 10256777031044682629126) (lf 98965375549492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098981675319574676) (lf 963869282075738164) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 62128917192777) (lf 1103463281961631756) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147497) (lf 8560181044298291658772) (lf 8121147497) (lf 8121147497))) (node (node (lf 6375612447) (lf 117653516124167) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 864793389479493690) (lf 12684992669) (lf 12684992669)) (node (lf 2040021) (lf 630578716770140168) (lf 2040021) (lf 2040021)) (node (lf 3326231) (lf 7453277323980437848090) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3162443) (lf 999890383050047526) (lf 319495)) (node (lf 127555161342116) (lf 125351842578443) (lf 127555161342116) (lf 127555161342116)) (node (lf 1630279) (lf 1035944469373550664) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 7674755336560062316552) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879456905) (lf 3449251) (lf 7453376422963449479230) (lf 11879456905)) (node (lf 12819226791) (lf 9150404810258172526636) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920055308) (lf 1117010363385905238) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1925327) (lf 855760899175546892) (lf 1925327) (lf 1925327))) (node (node (lf 10067542152) (lf 1026920779927552054) (lf 10067542152) (lf 10067542152)) (node (lf 105015642841255) (lf 1116991671688233012) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107586627) (lf 1103492969715548186) (lf 6107586627) (lf 6107586627)) (node (lf 16510599358) (lf 7453223278585886048278) (lf 16510599358) (lf 16510599358))) (node (node (lf 1297071879269629980) (lf 981896878281670732) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115691372703) (lf 963872581281824826) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253801626) (lf 8559955857719852957704) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277089) (lf 7674755346455666966554) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3506477) (lf 107756703383584) (lf 548875)) (node (lf 29140078338053) (lf 1053958870366240852) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362477601) (lf 1116998268757803072) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099727) (lf 747672307484590088) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1400971) (lf 3539285) (lf 1044928579018096682) (lf 1400971)) (node (lf 8633859947400709554314) (lf 810733702350274588) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466157489704943750) (lf 125351842578504) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 8559955859918876213260) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7748434236364146507923) (lf 837764098019508268) (lf 8560289163674697580624) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 126451354222688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 693635710233821204) (lf 2023651) (lf 2023651))) (node (node (lf 8043618171440365453450) (lf 102263910432826) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1405189058732695604) (lf 100063074910262) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14832804037) (lf 1103509463195516966) (lf 14832804037) (lf 14832804037)) (node (lf 3227913) (lf 8191237156723686408214) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3227961) (lf 7453232293481722200100) (lf 1597579)) (node (lf 125906229502117) (lf 1117010363385823243) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235326147) (lf 963875880890449984) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 7453232278088559411208) (lf 6913024067) (lf 6913024067))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 7453340386469849055280) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 85769423749148) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829040083011) (lf 112157703012428) (lf 58829040083011) (lf 58829040083011)) (node (lf 66528037642313) (lf 7453178237092054122508) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147925125) (lf 98960878764043) (lf 12147925125) (lf 12147925125)) (node (lf 31339638579237) (lf 819754095744565300) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966972615) (lf 134699301470216) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 7453250299084138692628) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386137229) (lf 1026926274868150283) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844155546) (lf 1035927976699232310) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967038151) (lf 1103490773510832196) (lf 14967038151) (lf 14967038151)) (node (lf 3490067) (lf 7453223280784909303834) (lf 3490067) (lf 3490067)))) (node (node (node (lf 9463472261) (lf 3457347) (lf 8191264186018032074788) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 128649974775819) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289283) (lf 1116998268758130752) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 7305766411889671651336) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433739) (lf 3539307) (lf 936857579513495608) (lf 1433739)) (node (lf 3288719399) (lf 85769423945756) (lf 3288719399) (lf 3288719399)) (node (lf 8634004080183119200394) (lf 1026937270790029396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772442827) (lf 747674507715854348) (lf 15772442827) (lf 15772442827))) (node (node (lf 12282159251) (lf 864791188308672523) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 918833287546896436) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078771784) (lf 1103496267310956556) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 136905708437736) (lf 8560226080294565445652) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 4228112407) (lf 9060483144) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211759) (lf 954865381221662778) (lf 35738356211759) (lf 35738356211759)) (node (lf 50033349713947) (lf 6493884492663606050824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 891797393312776218) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3375437) (lf 7305793449980110340134) (lf 1368199)) (node (lf 127555161325704) (lf 1117018061242564708) (lf 127555161325704) (lf 127555161325704)) (node (lf 56630687899719) (lf 981902372551442504) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 8560226073697495678984) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 3416479) (lf 7453376426261984362564) (lf 1204243)) (node (lf 35737416622125) (lf 7822284272944942678060) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 9150621006130030886998) (lf 114912724082829) (lf 114912724082829)) (node (lf 128658297176238) (lf 936825693676175372) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 50031738724379) (lf 100064887177270) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322663) (lf 1035926877858742324) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916739) (lf 134703328296992) (lf 14295916739) (lf 14295916739)) (node (lf 925793) (lf 7453232285785140805654) (lf 925793) (lf 925793))) (node (node (lf 1335331) (lf 1026932874555457612) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 1026922976333529146) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 6272568599774962565128) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 90163711868960) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 122052099375136) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 1117009263874179083) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115624304816) (lf 8633995066380284166208) (lf 106115624304816) (lf 106115624304816)) (node (lf 14967038159) (lf 909801896485847048) (lf 14967038159) (lf 14967038159))) (node (node (lf 42334217805837) (lf 3490135) (lf 8560172049193664806954) (lf 42334217805837)) (node (lf 1417261) (lf 9150404801462079504412) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 1117019159478976584) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 7231799293808627335180) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801122309) (lf 981879286095626284) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 1026915279752134700) (lf 3959873587) (lf 3959873587)) (node (lf 5436465223) (lf 136347495825504) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7453178241490100633620) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 105562176553024) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 7896161326730020814902) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470535) (lf 1103496269324222506) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 8191264178321450680342) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 792723698129174564) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1026940570868416602) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 981890279399964736) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 7674611221371986198536) (lf 15772459235) (lf 15772459235))) (node (node (lf 253963) (lf 3424613) (lf 7453376415266868084784) (lf 253963)) (node (lf 103915728511117) (lf 918820093407363100) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291233317385855918090) (lf 1117004865827897420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712016101) (lf 76969572302860) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108525670533) (lf 963869285364187188) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 8043645206227906461748) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53331750412365) (lf 1103478674856214536) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130743) (lf 882786895388934164) (lf 16712130743) (lf 16712130743))) (node (node (lf 990895282651873428) (lf 105560632983563) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685107381) (lf 1026920778115612726) (lf 12685107381) (lf 12685107381)) (node (lf 14430036119) (lf 1103496271203270726) (lf 14430036119) (lf 14430036119)) (node (lf 3227925) (lf 6494019610548032061466) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 792724797640802342) (lf 11074117765)) (node (lf 11879637129) (lf 9329049696) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 1026932871938015304) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 7453367386077380771848) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695879) (lf 3391859) (lf 999910174259494968) (lf 1695879)) (node (lf 4228243495) (lf 1035913683719208988) (lf 4228243495) (lf 4228243495)) (node (lf 1679437) (lf 1053958868554301524) (lf 1679437) (lf 1679437)) (node (lf 15906726117) (lf 765688906225369100) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429905047) (lf 954863185889493046) (lf 14429905047) (lf 14429905047)) (node (lf 65425170178103) (lf 963869282746941492) (lf 65425170178103) (lf 65425170178103)) (node (lf 114912791199888) (lf 1103496267847827476) (lf 114912791199888) (lf 114912791199888)) (node (lf 1941725) (lf 8191048005539336503318) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 125353654517832) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893935570990) (lf 1035930175722291258) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 122610379350219) (lf 7453115184498247565320) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440925) (lf 1044919782925074458) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989884648439812) (lf 3490125) (lf 7674737338654227218470) (lf 1188989884648439812)) (node (lf 58827831877675) (lf 126453166243942) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 119853210615880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238713586335782) (lf 666609712812425228) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 3422740499) (lf 136348770959367) (lf 7674755369545411149892) (lf 3422740499)) (node (lf 1369155862660497452) (lf 864785693971841068) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130305886871693) (lf 1035947767908532314) (lf 130305886871693) (lf 130305886871693)) (node (lf 7583965233) (lf 7453367388276404027404) (lf 7583965233) (lf 7583965233))) (node (node (lf 85232590957988797898440714) (lf 102259413696523) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1107989974220161190) (lf 837769593765707830) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14430134419) (lf 1103473179177041956) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 8191120063133374562326) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1117004865827602443) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 1026922977138868282) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 7453160220494521352200) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 891803990382395424) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 909820588183601184) (lf 90117)) (node (lf 12013854883) (lf 981901273039798283) (lf 12013854883) (lf 12013854883)) (node (lf 4362592313) (lf 954868679756546112) (lf 4362592313) (lf 4362592313)) (node (lf 53332690001999) (lf 693629113164054536) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1138699) (lf 3260753) (lf 8191291208715307974694) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 136348502524016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 127007486173379) (lf 125351037239368) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257863) (lf 666609714423037964) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 954848892238331932) (lf 7674755370644922777670) (lf 12013707411)) (node (lf 106114751783085) (lf 94565516771372) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 1035947768579670106) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 7674755338759085572108) (lf 811059) (lf 811059))) (node (node (lf 102815008776339) (lf 981886979388424203) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558581) (lf 864791190456238134) (lf 35737953558581) (lf 35737953558581)) (node (lf 186922681647172) (lf 1103509463061299236) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293443) (lf 936831191234314262) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597573) (lf 3424565) (lf 936857579513495584) (lf 1597573)) (node (lf 125906229436579) (lf 117654187327499) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 954868680561950784) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 738665109437841416) (lf 6510338081) (lf 6510338081))) (node (node (lf 95118293082253) (lf 3490139) (lf 8560199070791429079082) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 7822284264148849655836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729259970569) (lf 954875278705459276) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 6125012663782550487052) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12147925139) (lf 1116987273641295883) (lf 12147925139) (lf 12147925139)) (node (lf 12550856883) (lf 9150611975841031946284) (lf 12550856883) (lf 12550856883)) (node (lf 14027448523) (lf 1117018059967430756) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 891794094777696276) (lf 2007253) (lf 2007253))) (node (node (lf 1279038238836817932) (lf 963875882433953856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 9150539923744552026166) (lf 105016045559979) (lf 105016045559979)) (node (lf 65427317907479) (lf 1103509463866605616) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326221) (lf 855768595756744730) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3162431) (lf 1044925280483213348) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 125353386082400) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042021443) (lf 105560633245760) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 882780298319167496) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593105864873558022) (lf 3408231) (lf 936853181466918968) (lf 9961593105864873558022)) (node (lf 8707709976289488486564) (lf 963856088607408156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410282221763) (lf 981901274516242516) (lf 120410282221763) (lf 120410282221763)) (node (lf 199018786078762) (lf 936825693675978764) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 47832446984211) (lf 1026919680147488820) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996995733) (lf 9150449850652492824628) (lf 103915996995733) (lf 103915996995733)) (node (lf 53331750395977) (lf 1103496267042521096) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 7453367392674450538516) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846491) (lf 112159246352456) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 1116992771199991862) (lf 12953559197) (lf 12953559197)) (node (lf 16711868629) (lf 5460866824533992112136) (lf 16711868629) (lf 16711868629)) (node (lf 3227927) (lf 8191120065332397817882) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3408201) (lf 891803990382542886) (lf 1105927)) (node (lf 15637717129) (lf 1035953267681312868) (lf 15637717129) (lf 15637717129)) (node (lf 1026932878448541828) (lf 981901273039798344) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497435301) (lf 7674737322161552801800) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9731940489) (lf 3252619) (lf 7453367415764194721854) (lf 9731940489)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 1495239061920104516) (lf 1035945568885276758) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 7674611223571009454092) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237141) (lf 100062001020939) (lf 1237141) (lf 1237141)) (node (lf 65425170161703) (lf 1035926877187604532) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 1103492969447112726) (lf 6107603027) (lf 6107603027)) (node (lf 2023615) (lf 936831191234117654) (lf 2023615) (lf 2023615))) (node (node (lf 14966841503) (lf 954875280248963148) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405495) (lf 9150503897146556252218) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410684874907) (lf 666607513789169672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 8560172040397571784730) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3375405) (lf 909823886718533664) (lf 548871)) (node (lf 8338730055520019054755) (lf 1026937272333533268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35737953509409) (lf 1026926274868215872) (lf 35737953509409) (lf 35737953509409)) (node (lf 12913153249393756454942) (lf 7453178234893030866952) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 614411) (lf 3424597) (lf 909820588183715882) (lf 614411)) (node (lf 129204227498147) (lf 774704905331245084) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177349128326) (lf 136347495694408) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 7453151215494289850380) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161207443) (lf 85769423388683) (lf 8191291228506517274698) (lf 14161207443)) (node (lf 106114751766673) (lf 954857686519414828) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117504253868195217548) (lf 125351842578528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 5682272796012252938260) (lf 2007267) (lf 2007267))) (node (node (lf 6862900449933387776138) (lf 1026922976333217803) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1405158271937331252) (lf 9150449851752004452406) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 186922681532436) (lf 1103490771497566246) (lf 186922681532436) (lf 186922681532436)) (node (lf 3514795) (lf 7305793441184017317910) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3359031) (lf 999913472794427424) (lf 1597575)) (node (lf 12148056197) (lf 1035945571099918422) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 747672308692598792) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479093893) (lf 3277151) (lf 936845484885475376) (lf 112710479093893)) (node (lf 97318390292645) (lf 918820090991411228) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532530700077006856) (lf 9150566957436944203852) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528037642341) (lf 7010456379322219577356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537312389) (lf 864790088797028363) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 7822239241346715402292) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 1117021358502314090) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 7453223277486374420500) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230805) (lf 105562176749632) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 9150548930943806783542) (lf 102816351084699) (lf 102816351084699)) (node (lf 12618104419007622332438) (lf 134704133701688) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 936833390257373210) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3309887) (lf 7674728330355460833316) (lf 2483200005)) (node (lf 12282355879) (lf 126450683084811) (lf 12282355879) (lf 12282355879)) (node (lf 55531042086981) (lf 1035933474928508992) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 999873890375630856) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 3441003) (lf 936856480001851448) (lf 1433745)) (node (lf 8707709976289488437388) (lf 9150566931048665137180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129207314800843) (lf 116555749523540) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 7453223273088327909388) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777044238822162438) (lf 1116991672695062580) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1098977826827436180) (lf 98962489540660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12396644407632502292552) (lf 1103466580496564236) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121032761) (lf 7674755343157132083220) (lf 8121032761) (lf 8121032761))) (node (node (lf 2080595991) (lf 117656804573256) (lf 2080595991) (lf 2080595991)) (node (lf 7084401006900703232156) (lf 864793390553235514) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16644751572) (lf 6051162634893771505672) (lf 16644751572) (lf 16644751572)) (node (lf 3162395) (lf 8191147086930162090010) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3195211) (lf 1044926379994841126) (lf 581639)) (node (lf 1044931881714614408) (lf 125353654616164) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 47833655337027) (lf 1053958868151468104) (lf 47833655337027) (lf 47833655337027)) (node (lf 9003074083391570215076) (lf 8191264170624869285896) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14026940553) (lf 3473785) (lf 7674737351848366751806) (lf 14026940553)) (node (lf 1433767) (lf 837764096207568940) (lf 1433767) (lf 1433767)) (node (lf 114912724082885) (lf 1026938370301657174) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925295) (lf 882782497342423052) (lf 1925295) (lf 1925295))) (node (node (lf 1269787) (lf 1035927978913873974) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 8486529193584326639668) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107586579) (lf 1103509462390210586) (lf 6107586579) (lf 6107586579)) (node (lf 991345) (lf 8191093041535610290198) (lf 991345) (lf 991345))) (node (node (lf 1297089471455674396) (lf 112156629106699) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12953575607) (lf 963872582355566650) (lf 12953575607) (lf 12953575607)) (node (lf 990912328639266970) (lf 5682272789415183171592) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293473) (lf 8191264180520473935898) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 108856349229088) (lf 286739)) (node (lf 55528894341157) (lf 116557293158484) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421873) (lf 7822338327135587500096) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070935) (lf 74770549047304) (lf 14967070935) (lf 14967070935))) (node (node (lf 1663115) (lf 3359063) (lf 7453340383171314171946) (lf 1663115)) (node (lf 8633913991695816810634) (lf 819740900531290140) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535120453701) (lf 1117018059967332424) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 5682272791614206427148) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 864785690750451723) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 981879283209945132) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1117019159478976608) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 7010456383720266088468) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 1116994971229945914) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1116992771199664182) (lf 1531963) (lf 1531963)) (node (lf 14295802005) (lf 134701583368234) (lf 14295802005) (lf 14295802005)) (node (lf 3260681) (lf 7453376400973216923670) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3277113) (lf 8191102056431446442020) (lf 1335443)) (node (lf 125905692565637) (lf 119855827910746) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624729795) (lf 9150548936441364922432) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 7674593206973476683784) (lf 6913024035) (lf 6913024035))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 7305793455477668479024) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1116978477548503068) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 1117004865827766348) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 7674539165976971395084) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14295408773) (lf 918833289090400308) (lf 14295408773) (lf 14295408773)) (node (lf 31339638579221) (lf 837768494254080052) (lf 31339638579221) (lf 31339638579221)) (node (lf 1695943) (lf 1103472077786349576) (lf 1695943) (lf 1695943)) (node (lf 7986667575) (lf 792714902036152340) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572181645) (lf 1053947873035026443) (lf 121506572181645) (lf 121506572181645)) (node (lf 846779546229620890) (lf 1053942375477149750) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577716439) (lf 1103492972534120516) (lf 16577716439) (lf 16577716439)) (node (lf 3522835) (lf 747682204297248794) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 765703199876530214) (lf 11074084997)) (node (lf 11879637157) (lf 128652189450336) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311491) (lf 954875276826345544) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 7453340364479616499720) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695883) (lf 3285391) (lf 999907975236206648) (lf 1695883)) (node (lf 4228259887) (lf 1116978477548699676) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478226456714) (lf 9150611997831264501844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772442795) (lf 7305658327697637818380) (lf 15772442795) (lf 15772442795))) (node (node (lf 14429642899) (lf 100064618414134) (lf 14429642899) (lf 14429642899)) (node (lf 31339772796951) (lf 954862083492184116) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027440332) (lf 1103509461450686476) (lf 14027440332) (lf 14027440332)) (node (lf 2007277) (lf 6493947550754970746902) (lf 2007277) (lf 2007277))) (node (node (lf 6375596055) (lf 6443040779) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 981886979388538938) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224275530) (lf 630578718380752904) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 909811792090693658) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1630343) (lf 3391821) (lf 7453367402570055188518) (lf 1630343)) (node (lf 1400875) (lf 1053968765702455398) (lf 1400875) (lf 1400875)) (node (lf 56630151012419) (lf 117654187327560) (lf 56630151012419) (lf 56630151012419)) (node (lf 56631493189671) (lf 8560289124092278980616) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1543675923) (lf 3383707) (lf 7674737355146901635140) (lf 1543675923)) (node (lf 62126769446959) (lf 864785692898099244) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793849541) (lf 1053959968065929302) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584161873) (lf 999876089398886412) (lf 7584161873) (lf 7584161873))) (node (node (lf 85231410240267290920763402) (lf 1116992772475125814) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 9150620987438333214772) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 134703462531104) (lf 14295916691) (lf 14295916691)) (node (lf 925761) (lf 7674593214670058078230) (lf 925761) (lf 925761))) (node (node (lf 2617548835) (lf 1035940073541779532) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 1035930175722487866) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 675614714654539784) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 909817289648668704) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 909831583300042784) (lf 1106053)) (node (lf 11611185315) (lf 1117009265149542484) (lf 11611185315) (lf 11611185315)) (node (lf 12953567408) (lf 918839884616663104) (lf 12953567408) (lf 12953567408)) (node (lf 14967038111) (lf 936823494652723208) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 7453376411968333201450) (lf 9887652997285959254020)) (node (lf 26941055131685) (lf 837755299040804892) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 128650377510984) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076843046387410583718) (lf 7453160222693544607756) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10182836931262867980292) (lf 94564442800139) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 1035922479141093420) (lf 12282405043) (lf 12282405043)) (node (lf 6376005711) (lf 1035953266137808996) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 105557948629003) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 954863183003811894) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641470487) (lf 134701986021424) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195149) (lf 8560199059796312801302) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3440955) (lf 891802890870915108) (lf 1089541)) (node (lf 56628540203047) (lf 1026940568519524363) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235375299) (lf 9150566950839874437184) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 792708304966385672) (lf 15369789635) (lf 15369789635))) (node (node (lf 385035) (lf 3457381) (lf 7674737344151785357360) (lf 385035)) (node (lf 130304007577741) (lf 954848889352650780) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291233317385788735498) (lf 963886874932985940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093924) (lf 855760899175350284) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 117110136348821) (lf 963869282075574283) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 864790090944610356) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62127843434573) (lf 134699301666824) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023655) (lf 891794094777892884) (lf 2023655) (lf 2023655))) (node (node (lf 990895282651873420) (lf 105562445316160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685107373) (lf 9150611981338590085174) (lf 12685107373) (lf 12685107373)) (node (lf 16577650839) (lf 1103509465343000646) (lf 16577650839) (lf 16577650839)) (node (lf 3277077) (lf 765696602806763546) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 7453277330577507614758) (lf 13221601413)) (node (lf 15637815463) (lf 136347495694343) (lf 15637815463) (lf 15637815463)) (node (lf 125907840311429) (lf 1035940071326974024) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 7674728314962298044424) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433759) (lf 3424627) (lf 1044946171204288568) (lf 1433759)) (node (lf 11879702699) (lf 9150620974244193681436) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921925) (lf 1117009263874408532) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726093) (lf 7010528436916257636364) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 963869283820683316) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027440272) (lf 1103472078725873686) (lf 14027440272) (lf 14027440272)) (node (lf 1941693) (lf 792716001010778134) (lf 1941693) (lf 1941693))) (node (node (lf 12819095707) (lf 126452897726536) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893935570974) (lf 1053944574500208698) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 122610379350171) (lf 7674476113383164837896) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473693) (lf 7453340374375221149722) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188989884648439812) (lf 3539277) (lf 8560181054193896308774) (lf 1188989884648439812)) (node (lf 58827831894059) (lf 1117019160754192486) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217821732469624815622) (lf 1026940568519524424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400238713586106406) (lf 6051198665889813790732) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 5570224147) (lf 774704907143184412) (lf 8560199085085080240196) (lf 5570224147)) (node (lf 11216124835161333678124) (lf 9150449846254446313516) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121510062301381) (lf 119854284406874) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 7674728317161321299980) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897410068490) (lf 918836587893719098) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220161174) (lf 9150422830154240180278) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14698569923) (lf 1103478676735262756) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7453277321781414592534) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 1117004867103031372) (lf 11476967587) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 9150611983537613340730) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 995415378645057692) (lf 7674521149379438624776) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3260711) (lf 909818389160312864) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 999892582073188384) (lf 155653)) (node (lf 15235080355) (lf 981901276328181844) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 963875879145504832) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001951) (lf 7010456377123196321800) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 106507) (lf 3342673) (lf 8560226090190170095654) (lf 106507)) (node (lf 90068884532267569981440010) (lf 136347495825419) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127008023044291) (lf 126450683084872) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257831) (lf 7010429357724455305228) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 981870486713761803) (lf 8191291226307494019142) (lf 14161191059)) (node (lf 12953460911) (lf 918828889500385324) (lf 12953460911) (lf 12953460911)) (node (lf 121509793800333) (lf 1117012562409291866) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 8560199054298754662412) (lf 679987) (lf 679987))) (node (node (lf 120407194820755) (lf 981886982677020730) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 8412580088802280210486) (lf 66524279136309) (lf 66524279136309)) (node (lf 186922681647124) (lf 134701314932774) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 999881586957025302) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 3473717) (lf 1044943972181000224) (lf 1138823)) (node (lf 12148121765) (lf 117657073090646) (lf 12148121765) (lf 12148121765)) (node (lf 6644342851) (lf 8486457142587358347328) (lf 6644342851) (lf 6644342851)) (node (lf 6510223393) (lf 7231862342004387381256) (lf 6510223393) (lf 6510223393))) (node (node (lf 112710479126669) (lf 3539291) (lf 8560226092389193351210) (lf 112710479126669)) (node (lf 1351106279510458380) (lf 864776896805077020) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57729796874249) (lf 9150539935839179931724) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 6272586616372495335436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14295408787) (lf 1116987274916986924) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 1035922479812231212) (lf 12282388643) (lf 12282388643)) (node (lf 14027448519) (lf 1053968764158951526) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 909808493555613716) (lf 2007221) (lf 2007221))) (node (node (lf 1279039888305586188) (lf 963875879145439243) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276715) (lf 963870382258569270) (lf 105015911276715) (lf 105015911276715)) (node (lf 65426780905495) (lf 134702925594680) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 882790193923620890) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3211583) (lf 7453340379872779288612) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 125351037239307) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 1116998268757999680) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 891787497708126216) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187979) (lf 3424615) (lf 1044939574134423608) (lf 1187979)) (node (lf 8707655931444491223180) (lf 963856089681149980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129206375243971) (lf 1026937269984690260) (lf 129206375243971) (lf 129206375243971)) (node (lf 199018785882154) (lf 738667308461096972) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 47832447049751) (lf 1026919677798285323) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 918833285130944564) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 1103503963624030216) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577650871) (lf 8560172037099036901396) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846487) (lf 116557292929096) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 864793387868880954) (lf 12685058221) (lf 12685058221)) (node (lf 1761493) (lf 5534653800828964536328) (lf 1761493) (lf 1761493)) (node (lf 3277079) (lf 7231916395095520575514) (lf 3277079) (lf 3277079)))) (node (node (node (lf 73735) (lf 3424585) (lf 909818389160460326) (lf 73735)) (node (lf 15637815433) (lf 1035953267949748324) (lf 15637815433) (lf 15637815433)) (node (lf 1026937276495052932) (lf 116554675683400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041039229124) (lf 8191246156226359771144) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879456909) (lf 3375481) (lf 7674728344649111994430) (lf 11879456909)) (node (lf 12819226795) (lf 819749696624312364) (lf 12819226795) (lf 12819226795)) (node (lf 1495239061920104460) (lf 1053959967663194198) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1067481769849749676) (lf 792710503989641228) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237129) (lf 100064887046198) (lf 1237129) (lf 1237129)) (node (lf 93696104730989123407855638) (lf 1053941275965521972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933443) (lf 134700509429786) (lf 5704933443) (lf 5704933443)) (node (lf 16577716415) (lf 999881586956828694) (lf 16577716415) (lf 16577716415))) (node (node (lf 53328528793629) (lf 954875280517398604) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 954865382027067450) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253867210) (lf 666607515399782408) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211553) (lf 7453376403172240179226) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 999895880608120864) (lf 155659)) (node (lf 1351717) (lf 1026937272601968724) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 1035933474257174592) (lf 4362543153) (lf 4362543153)) (node (lf 12913153249393488019486) (lf 7674539163777948139528) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1155211) (lf 3473749) (lf 936842186350592042) (lf 1155211)) (node (lf 129205167038635) (lf 810733701276532764) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575395639430) (lf 1035953265466703944) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007367) (lf 7674512144379207122956) (lf 15504007367) (lf 15504007367))) (node (node (lf 12013756563) (lf 1116978477548142603) (lf 8560226109981379395658) (lf 12013756563)) (node (lf 12953460881) (lf 963864884700430380) (lf 12953460881) (lf 12953460881)) (node (lf 8707800064226900869260) (lf 1117018059967332448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 7453160227091591118868) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 1053944576715079738) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1405189058262908980) (lf 954863182198407222) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14295916741) (lf 1103492970520854566) (lf 14295916741) (lf 14295916741)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1044949469739221024) (lf 1204363)) (node (lf 15369412773) (lf 117656804786262) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 8043744292016778559552) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7231871349203642138632) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552966797) (lf 3318163) (lf 999895880608186416) (lf 112711552966797)) (node (lf 103915728511147) (lf 954848888547246108) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 1026932871938179148) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 7231817308207136849932) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12147990677) (lf 864790093830291508) (lf 12147990677) (lf 12147990677)) (node (lf 6863008549520194945170) (lf 819754094670823476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 747678905762365460) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186381) (lf 105559559241739) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221098) (lf 981884781841825846) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967038163) (lf 134705073340472) (lf 14967038163) (lf 14967038163)) (node (lf 3293455) (lf 1044919782924877850) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7453376408669798318116) (lf 4630683653)) (node (lf 15503581351) (lf 126453166162016) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 1053947873438023744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 1044909887320424456) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 3457387) (lf 999906875724562488) (lf 1695889)) (node (lf 1433647) (lf 1026906483659112476) (lf 1433647) (lf 1433647)) (node (lf 129207314768067) (lf 1117009263874277460) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726059) (lf 7674584201973245181964) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777044239291965446) (lf 1116991671687872523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857884217955877012) (lf 1026919677798449204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226540220488) (lf 134699569905676) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1693419988264484920) (lf 8191264177221939052564) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 4228112411) (lf 119855827861576) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 9150449853951027707962) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 855768595756941338) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3244363) (lf 7453340380972290916390) (lf 1122439)) (node (lf 127554490237064) (lf 1117018059967332359) (lf 127554490237064) (lf 127554490237064)) (node (lf 47834058006599) (lf 116555749425224) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 8560199052099731406856) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14027202705) (lf 3187075) (lf 7674755366246876266558) (lf 14027202705)) (node (lf 1564847) (lf 9150422824656682041388) (lf 1564847) (lf 1564847)) (node (lf 121510062301387) (lf 9150611998930776129622) (lf 121510062301387) (lf 121510062301387)) (node (lf 1892559) (lf 891789696731381772) (lf 1892559) (lf 1892559))) (node (node (lf 32437673631771) (lf 1035927979182309430) (lf 32437673631771) (lf 32437673631771)) (node (lf 100617327796375) (lf 1026919678603984948) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 134701180551200) (lf 14430150867) (lf 14430150867)) (node (lf 991329) (lf 747680005273993238) (lf 991329) (lf 991329))) (node (node (lf 10625756967207516225564) (lf 112159514951756) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 9150548933142830039098) (lf 12953575599) (lf 12953575599)) (node (lf 999919527894007962) (lf 675614713043927048) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326241) (lf 8560199061995336056858) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 111055640920096) (lf 548883)) (node (lf 10773132750418740527108) (lf 116555749425163) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115624304816) (lf 8043699256020504772672) (lf 106115624304816) (lf 106115624304816)) (node (lf 14967070927) (lf 882780298318970888) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155085) (lf 3408215) (lf 7453367404769078444074) (lf 1155085)) (node (lf 8633913990596238000266) (lf 8486322014807327686684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 1053968763756265544) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 6272568601973985820684) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465157) (lf 864785695783780396) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 981879284283686956) (lf 3959857203) (lf 3959857203)) (node (lf 1695823) (lf 128650377511008) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 7231817312605183361044) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 1116994970222805003) (lf 1286173) (lf 1286173)) (node (lf 34638576115755) (lf 918834387058524214) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002017000365523092) (lf 1103490771766001706) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3309881) (lf 765702100364902436) (lf 1597587)) (node (lf 125906229436549) (lf 119853210615819) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161600707) (lf 981890278326222912) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 6494019600652427411464) (lf 7181459491) (lf 7181459491))) (node (node (lf 7527046286980976582794) (lf 3375461) (lf 7453367408067613327408) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 918820092333621276) (lf 130303739125901) (lf 130303739125901)) (node (lf 99739700883462732043010058) (lf 1026932872743518284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 8559982881516640485388) (lf 15638257893) (lf 15638257893))) (node (node (lf 14295670933) (lf 954862086109429812) (lf 14295670933) (lf 14295670933)) (node (lf 29140480991253) (lf 864790089333997620) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 1103473177297993736) (lf 1827023) (lf 1827023)) (node (lf 2040055) (lf 7453277320681902964756) (lf 2040055) (lf 2040055))) (node (node (lf 846763051944411276) (lf 1053947875249963072) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855786745484361882) (lf 100063075106870) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967038103) (lf 1103496271069052996) (lf 14967038103) (lf 14967038103)) (node (lf 3178773) (lf 7453232287984164061210) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 7453250308979743342630) (lf 13221568645)) (node (lf 11208532105) (lf 9060614240) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182403) (lf 981896874993221704) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 7674701293364533772296) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302663) (lf 3482023) (lf 1044943972181000248) (lf 1302663)) (node (lf 3154468903) (lf 1026906484464451612) (lf 3154468903) (lf 3154468903)) (node (lf 8634058123378647646346) (lf 1035944470044786772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 7453232280287582666764) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282224791) (lf 918834388870463542) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930791) (lf 954862084565925940) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912791199888) (lf 134700106973204) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007261) (lf 693636809745448982) (lf 2007261) (lf 2007261))) (node (node (lf 6375858207) (lf 9328918600) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148511) (lf 102261024423994) (lf 34638576148511) (lf 34638576148511)) (node (lf 1558297154224275482) (lf 7231754255613330292744) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326235) (lf 936833390257569818) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3440973) (lf 7674728331454972461094) (lf 1122313)) (node (lf 32438747504683) (lf 126452897808486) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630687948871) (lf 117655261069384) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427854647335) (lf 5534689831825006821388) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1812111379) (lf 3178881) (lf 8191246189211708604484) (lf 1812111379)) (node (lf 62126769446957) (lf 8486367059599694495788) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 1117010363386036310) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 1044912086343680012) (lf 7584161841) (lf 7584161841))) (node (node (lf 85232590831888008332066826) (lf 864793387331960843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135801968320663) (lf 1116991671688364084) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698602707) (lf 134704133701664) (lf 14698602707) (lf 14698602707)) (node (lf 794689) (lf 8560036930209727168534) (lf 794689) (lf 794689))) (node (node (lf 2885984291) (lf 112157702848523) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 102262098362426) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 7231799291609604079624) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 91263223513120) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 891820483057057824) (lf 1138821)) (node (lf 12148056227) (lf 981902375571374166) (lf 12148056227) (lf 12148056227)) (node (lf 12953551024) (lf 9150503900445091135552) (lf 12953551024) (lf 12953551024)) (node (lf 1004422578034032798) (lf 1044909887320227848) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 9887797112474035109892) (lf 3391835) (lf 7674737340853250474026) (lf 9887797112474035109892)) (node (lf 26941055131661) (lf 837755300114546716) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 1117021358502264904) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 7674521151578461880332) (lf 1908841) (lf 1908841))) (node (node (lf 10182981046450943836164) (lf 94567328907308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550840499) (lf 1053936877919010860) (lf 12550840499) (lf 12550840499)) (node (lf 5302214727) (lf 9150621013826612281444) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 81367618813972) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888187405) (lf 918839882200645643) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 8412670160794827784246) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 47834326425623) (lf 1103489672657010736) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 8191291199919214952470) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3473723) (lf 909817289648832548) (lf 872488965)) (node (lf 10846928735012479320070) (lf 119856096477274) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8338874188302428700867) (lf 1026926274868412480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 7453277314084833198088) (lf 15369789603) (lf 15369789603))) (node (node (lf 385055) (lf 3506533) (lf 7674755358550294872112) (lf 385055)) (node (lf 103915460010125) (lf 8412670146501176623132) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813212455107) (lf 8412679184486756958292) (lf 113813212455107) (lf 113813212455107)) (node (lf 1925227) (lf 882782497342226444) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 981883683873701940) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 8412580087702768582708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53331750412361) (lf 1103489669972656136) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023639) (lf 909808493555810324) (lf 2023639) (lf 2023639))) (node (node (lf 8117414155484147122316) (lf 1116998269764829248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 1035927977370370102) (lf 12685107357) (lf 12685107357)) (node (lf 122609976533143) (lf 1103509465611436106) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293461) (lf 7010528444612839030810) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 8191147093527231856678) (lf 11074183301)) (node (lf 15637733513) (lf 136348502524000) (lf 15637733513) (lf 15637733513)) (node (lf 125908377182341) (lf 1053954470104891464) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681061) (lf 8191237149027105013768) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1695903) (lf 3473779) (lf 999913472794427448) (lf 1695903)) (node (lf 11879702695) (lf 1116978477548830748) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921869) (lf 981902372954128470) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 7231889365801174908940) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782210711) (lf 963870385144250422) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 9150548929844295155764) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027423888) (lf 1103473178237517846) (lf 14027423888) (lf 14027423888)) (node (lf 1810621) (lf 82467130441750) (lf 1810621) (lf 1810621))) (node (node (lf 14966579355) (lf 9060614216) (lf 14966579355) (lf 14966579355)) (node (lf 11732417495893935505438) (lf 102262098165818) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066955) (lf 8190984947447971807240) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 7305793443383040573466) (lf 3490077) (lf 3490077)))) (node (node (node (lf 145140366778374) (lf 3178833) (lf 7674755353052736733222) (lf 145140366778374)) (node (lf 90067113590792198824411146) (lf 128650377510923) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768226848774) (lf 1035947767908483144) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257891) (lf 6124985642184786214924) (lf 15638257891) (lf 15638257891))) (node (node (lf 82814444134824463330082835) (lf 810733698323546123) (lf 8191291225207982391364) (lf 82814444134824463330082835)) (node (lf 1369155863667154990) (lf 918828887084433452) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130306155323589) (lf 1117012562409160794) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 8560172032700990390284) (lf 974931) (lf 974931))) (node (node (lf 102815008792731) (lf 954865381221548043) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107986125593821334) (lf 864791188845625398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14698569875) (lf 134701180715044) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 8191147084731138834454) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 963886877550231636) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 1035930176393625658) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 936839987327189024) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 96760781733920) (lf 286725)) (node (lf 12013887651) (lf 116557293027412) (lf 12013887651) (lf 12013887651)) (node (lf 4362592305) (lf 981890277923422272) (lf 4362592305) (lf 4362592305)) (node (lf 52232909938767) (lf 7231817306008113594376) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 221195) (lf 3375445) (lf 792726996664057898) (lf 221195)) (node (lf 102816082665643) (lf 136348770959472) (lf 102816082665643) (lf 102816082665643)) (node (lf 127008023109831) (lf 128649974775880) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288199) (lf 7231790286609372577804) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403111059) (lf 85768349646859) (lf 8560226107782356140102) (lf 10403111059)) (node (lf 12953460909) (lf 954857685445673004) (lf 12953460909) (lf 12953460909)) (node (lf 130305886822541) (lf 1035953265466703968) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 8191291194421656813580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073901723) (lf 102263910301754) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023607) (lf 8486367065097252634678) (lf 66524816023607) (lf 66524816023607)) (node (lf 1531270608053633044) (lf 1103486373450989606) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 7453340372176197894166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3506485) (lf 936859778536783904) (lf 1204359)) (node (lf 11611185285) (lf 1026938371845161046) (lf 11611185285) (lf 11611185285)) (node (lf 5033746499) (lf 8634031095177303195712) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 7453223270889304653832) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552868493) (lf 3162463) (lf 891809487940681776) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 864776897878818844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12101532530700077023300) (lf 963882477960216652) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454243913) (lf 6493947545257412608012) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339626131) (lf 819754097288069172) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 1116987273641852972) (lf 12282388627) (lf 12282388627)) (node (lf 14966989007) (lf 9150639029324633423974) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 936830091722489876) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 981890277923356683) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 8486466144289054965814) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104422856248672326) (lf 134703328297016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 891797393312579610) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3244351) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 12282290339) (lf 125353654517856) (lf 12282290339) (lf 12282290339)) (node (lf 55530505183301) (lf 1026926275673751616) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 909801896486043656) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187975) (lf 3457383) (lf 891820483057057848) (lf 1187975)) (node (lf 8707709976289488486540) (lf 9150548916650155622428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129207314784459) (lf 1035944469373648980) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 7231862344203410636812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10256632915856606773254) (lf 98963563118603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098981675319574692) (lf 954862082686779444) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 62128917192781) (lf 1103509461182251016) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 7453376399873705295892) (lf 2039929) (lf 2039929))) (node (node (lf 4228128799) (lf 116557561364552) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 7822284280641524072506) (lf 12685058205) (lf 12685058205)) (node (lf 2040023) (lf 5682227753418909384712) (lf 2040023) (lf 2040023)) (node (lf 3293463) (lf 7305703371390492999706) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3490121) (lf 936839987327336486) (lf 188423)) (node (lf 96768164659336) (lf 125353386180708) (lf 96768164659336) (lf 96768164659336)) (node (lf 1026937276964839556) (lf 1026937269984591944) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041039229092) (lf 8560181037701221892104) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026940557) (lf 3408249) (lf 8560172060188781084734) (lf 14026940557)) (node (lf 1433771) (lf 819749697698054188) (lf 1433771) (lf 1433771)) (node (lf 1495237412451287052) (lf 117655261151318) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1925351) (lf 7453277316283856453644) (lf 1925351) (lf 1925351))) (node (node (lf 1220745) (lf 1026920779659116598) (lf 1220745) (lf 1220745)) (node (lf 93696104730988573316399126) (lf 98963563479092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107619411) (lf 134700509626394) (lf 6107619411) (lf 6107619411)) (node (lf 1827007) (lf 738672806019235862) (lf 1827007) (lf 1827007))) (node (node (lf 53330676293661) (lf 981896874993221643) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372719) (lf 954865383100809274) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253867162) (lf 7453151213295266594824) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244321) (lf 7674737332057157451802) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 104457765847072) (lf 286731)) (node (lf 29140078338083) (lf 1035944471588290644) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362543137) (lf 105560633049152) (lf 4362543137) (lf 4362543137)) (node (lf 12913148743045081579550) (lf 8559982879317617229832) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1269899) (lf 3490133) (lf 999892582073303082) (lf 1269899)) (node (lf 6862972516324592599178) (lf 8412526031313100505116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035945575865442438) (lf 1053967664244621384) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15504007335) (lf 8191020978444014092300) (lf 15504007335) (lf 15504007335))) (node (node (lf 14161240211) (lf 1116978478823964700) (lf 8560289160376162697290) (lf 14161240211)) (node (lf 864788446912544912) (lf 963864885774172204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854109071898132620) (lf 1053968763756265568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 6272586620770541846548) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539944263818) (lf 102263641997370) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1405189058732695606) (lf 100062001168438) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14295916693) (lf 1103496269055787046) (lf 14295916693) (lf 14295916693)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3178809) (lf 747687701855387684) (lf 1335435)) (node (lf 15369281669) (lf 117657073221718) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 963875879816708160) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7305658325498614562824) (lf 7181492323) (lf 7181492323))) (node (node (lf 6346382602072256233604) (lf 3342687) (lf 1044931877552980016) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 85768350007324) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829174317131) (lf 1053954470105055308) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500738633) (lf 7305604284502109274124) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295474325) (lf 98965106786356) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 8486322028001467220020) (lf 1482805) (lf 1482805)) (node (lf 1695947) (lf 1103464381204840456) (lf 1695947) (lf 1695947)) (node (lf 7986798679) (lf 7453232284685629177876) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572230797) (lf 105562445185088) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221082) (lf 1026920777310273590) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430134471) (lf 134705744511032) (lf 14430134471) (lf 14430134471)) (node (lf 3326223) (lf 738675005042491418) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 7674755351953225105444) (lf 4630814725)) (node (lf 15503646887) (lf 128651921014880) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 9150639008433912496192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 7231979435594699227144) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302667) (lf 3506539) (lf 909835981346619448) (lf 1302667)) (node (lf 3288719403) (lf 1035913683048071196) (lf 3288719403) (lf 3288719403)) (node (lf 8043708269824413548682) (lf 8486529211176512684116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307900334251) (lf 6272640659568023879692) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 84023517546408279781031942) (lf 1116991672963498036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675319459988) (lf 98963563282484) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12396716473473078771788) (lf 134699570102284) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16712130793) (lf 8560199058696801173524) (lf 16712130793) (lf 16712130793))) (node (node (lf 6375596059) (lf 119852807815179) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 918836583665827898) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 6272523563778688778248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 882790193923817498) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3342667) (lf 7674701309857208188966) (lf 1237127)) (node (lf 127555161342088) (lf 1117018059967332363) (lf 127555161342088) (lf 127555161342088)) (node (lf 56630151028807) (lf 1117009263874179144) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 8191291192222633558024) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248239752) (lf 3219847) (lf 8560226103384309628990) (lf 936845489248239752)) (node (lf 1450033) (lf 864785691287486508) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 1035945569556414550) (lf 130306155323595) (lf 130306155323595)) (node (lf 1892527) (lf 909804095509299212) (lf 1892527) (lf 1892527))) (node (node (lf 32437539397651) (lf 100064618741814) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642742935) (lf 9150611980239078457396) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 16442130464) (lf 14698586323) (lf 14698586323)) (node (lf 991297) (lf 7305658333195195957270) (lf 991297) (lf 991297))) (node (node (lf 1297089473536073758) (lf 1026932874287022156) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12953575583) (lf 981886980865081402) (lf 12953575583) (lf 12953575583)) (node (lf 14832853205) (lf 6124994647185017716744) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 8560226083593100328986) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 114354578456608) (lf 548899)) (node (lf 10773348923200854310916) (lf 116557561593940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953567420) (lf 8412634137495366893632) (lf 12953567420) (lf 12953567420)) (node (lf 14967070879) (lf 891787497707929608) (lf 14967070879) (lf 14967070879))) (node (node (lf 42334217674757) (lf 3424599) (lf 7674728333653995716650) (lf 42334217674757)) (node (lf 8633913991695749628042) (lf 819740901605031964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 40136939708425) (lf 126451354222664) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 675616913677795340) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 954857688331354156) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 9150566939844758159404) (lf 3557187619) (lf 3557187619)) (node (lf 5436465227) (lf 1117021358502264928) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 7305604288900155785236) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1116994971498381370) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115739) (lf 9150503894947532996662) (lf 34638576115739) (lf 34638576115739)) (node (lf 1761367) (lf 1103492970789290026) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 7674755344256643710998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3359035) (lf 7453250307880231714852) (lf 1597603)) (node (lf 8412526040113556504708) (lf 119856096346202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235342531) (lf 8634058116775067467840) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 7453250292487068925960) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046286980775231620) (lf 3391845) (lf 7674728336952530599984) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 8412634117704157593628) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 9150611993433217990732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 747674506507845644) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516339626117) (lf 954862082686615563) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 7822284277342989189172) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1103475376321282056) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 855765297222058004) (lf 16712130791) (lf 16712130791))) (node (node (lf 990878240020267148) (lf 105562176880704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559227) (lf 1116992771199860790) (lf 12953559227) (lf 12953559227)) (node (lf 16577650887) (lf 1103509465208782916) (lf 16577650887) (lf 16577650887)) (node (lf 3195157) (lf 8191102050933888303130) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 8191120071929467584550) (lf 10000375941)) (node (lf 15637733541) (lf 7516979211) (lf 15637733541) (lf 15637733541)) (node (lf 125908377247941) (lf 112156629106760) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132963) (lf 7305793433487435923464) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1433735) (lf 3359091) (lf 936859778536783928) (lf 1433735)) (node (lf 4228243499) (lf 9150611967044938924060) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478159274122) (lf 9150621005030519259220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1062978719843958954) (lf 8191102043237306908684) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14429708439) (lf 954863185621057590) (lf 14429708439) (lf 14429708439)) (node (lf 34638441930775) (lf 9150539922645040398388) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912791199888) (lf 1103490770289606676) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007229) (lf 7453178242589612261398) (lf 2007229) (lf 2007229))) (node (node (lf 86441664369572614550798358) (lf 125353386082376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96111964126363120197550110) (lf 1026922976333332538) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558295504352788506) (lf 7305541231908302716936) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 999883785980280858) (lf 3375389) (lf 3375389)))) (node (node (node (lf 145136138895364) (lf 3457357) (lf 7453376409769309945894) (lf 145136138895364)) (node (lf 32438613270563) (lf 126451354222603) (lf 32438613270563) (lf 32438613270563)) (node (lf 98530627489893313900199942) (lf 1117010363385823304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238713586335814) (lf 5682263784414951669772) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 1812127763) (lf 9328918535) (lf 8560181070686570725444) (lf 1812127763)) (node (lf 1369129474381430828) (lf 8633941012189639344172) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121509793849485) (lf 1026940568519573594) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454063665) (lf 7453340366678639755276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897477251082) (lf 864793392365174842) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855784546461073558) (lf 837769592691966006) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14430134467) (lf 134705744511008) (lf 14430134467) (lf 14430134467)) (node (lf 1729448235124916288) (lf 7453250300183650320406) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 2886000675) (lf 112159515082828) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 1116994970223116346) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 882796790993436704) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 936856480001851424) (lf 1204357)) (node (lf 15369281699) (lf 981902372551442443) (lf 15369281699) (lf 15369281699)) (node (lf 1597507) (lf 7896161332227578953792) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 6272631650169745866760) (lf 6510338129) (lf 6510338129))) (node (node (lf 9887797121270128132100) (lf 3440987) (lf 7674755355251759988778) (lf 9887797121270128132100)) (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 136347495825480) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243941) (lf 8191029985643268849676) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10182981059645083369476) (lf 94565516541963) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170915) (lf 94565516967980) (lf 12148170915) (lf 12148170915)) (node (lf 6375989323) (lf 1053967664647323748) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 855765297221861396) (lf 2040053) (lf 2040053))) (node (node (lf 1279039888305635348) (lf 918839886428602432) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 8486457137089800208438) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 65427317907527) (lf 1103490772168654896) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260685) (lf 765696601867157530) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 936838887815708708) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1117012562409111563) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 1035933474257371200) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 7674638242969750470664) (lf 15772475619) (lf 15772475619))) (node (node (lf 647199) (lf 3539301) (lf 8191264192615101841456) (lf 647199)) (node (lf 130303739076749) (lf 954848890426392604) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416455883) (lf 963886876006727764) (lf 120410416455883) (lf 120410416455883)) (node (lf 58830516477995) (lf 891789696731185164) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7822230220957683957892) (lf 981883680853491723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 8633941016587685855284) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 62127843434569) (lf 1103490769484300296) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023607) (lf 936830091722686484) (lf 2023607) (lf 2023607))) (node (node (lf 990895282651824268) (lf 1116998268757737483) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 9150620988537844842550) (lf 12953559221) (lf 12953559221)) (node (lf 135804116066455) (lf 1103509466014089296) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 855775192826708006) (lf 13221666949)) (node (lf 11879620745) (lf 136347495694347) (lf 11879620745) (lf 11879620745)) (node (lf 1026937276964839618) (lf 112157702848584) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 125909316706469) (lf 8560172030501967134728) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 3506547) (lf 1044949469739221048) (lf 1695919)) (node (lf 12819243183) (lf 810742498443296812) (lf 12819243183) (lf 12819243183)) (node (lf 42336231399437) (lf 981902374027870294) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7305676342096147333132) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026205551422750854) (lf 981884780365135883) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680295) (lf 981883682330198068) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 134700241190934) (lf 1728595) (lf 1728595)) (node (lf 134156258083004) (lf 882787994900365334) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 12819095703) (lf 7516782603) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893667069982) (lf 1116994970222919738) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066907) (lf 8559919828922833928200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 7453367395972985421850) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3211601) (lf 8191264187117543702566) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 1117021358502264843) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 119854284357704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 6272559594774731063308) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10134659219) (lf 864776894657298443) (lf 8560226106682844512324) (lf 10134659219)) (node (lf 1369155863667154988) (lf 954857684640268332) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 114912724033677) (lf 1026940569324912730) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 7453376395475658784780) (lf 974899) (lf 974899))) (node (node (lf 120407194837147) (lf 963872580610506763) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107989974220062870) (lf 7822284278442500816950) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8043744303020015894674) (lf 1103496268921569316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227907) (lf 891795194289520662) (lf 3227907) (lf 3227907))) (node (node (lf 15235063971) (lf 963886874261880843) (lf 15235063971) (lf 15235063971)) (node (lf 35738356228145) (lf 1116994970223247418) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332690034775) (lf 693629111553441800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 999890383049900064) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p37084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae63b882fca56f019403b52b585320bda959c6772563236446152af8f1a49d2956c61f0aa14aae92a81eea553019403b80070479480690080c2a54f0b548e052a58c4207ba951c0ed253d4a8642c886b91de21aa94fc09105b60382269c09309a54a1e30f860aa4070194943485b8186480c0a447a981861e943d488ed11c61e3442d9287a50e11da26bc09309ad4a7603882dd01c14a6e250854aa53301949435297880a2a8294ac00700ed4a4e1b091d4a5230a140098172a51f00f404f516385fa458c8e0528b8a2e0194213928aa51b0194945c49b08f14a2643e854ca50f002403c47af8f5e030a942c3fd061d4a0e310860aa50301940a4527f879e07a28a1c621228549f69158880a4f70a6c17b52798f4a030a8e2d1c5047d236647888d90e0d49ce0329272a4ef0e641eb51f3a456206203ed1f300f949d6032807ca4e7010403b527185a24752937c77503d549b620282fca4d718842a851d580ca483c45687fd047a004c00391d4a41f01943ca87c7241d480690082429093234c42451d78186475c0f7526981ee072c044839906c205cc0a392050f9d478600c80c323c21df2933c8ad1011499606f855aa4c70734043926290ab238c42a4861909a2182931c3d702e6212c930c8ad0fa546ae8d592408feb1fd4061525f8f4e030a8f1c3990186478c0b95143818615448a187a48f6f00fc032819700f21edc08d525da45a07a292dc065013601e492cd22b0f39051e07b8146a4af159c2ff85d484fb022413e483991e220e292ad2050fcd494e4698806a4a3221442687a2a49f026c926c809115a1e82925c08d01ca0adc90f477b8ef622128ddc0c3237601e244ec8f111391eb63d680c2911323c44445249862a0cea923c315073d4586400916105ed487690e91c0a48b238c3fc91c0a487094c1bc5241862a0ce23dbc7b711de1e3a91fc52901c148f619b8214a477038c3c35225862a489291cc27f246f030c8f08802a46b23b4400523387fa0bf2918c089018648048e0522f91c61fe2916c7e72457238c3c85229832e07a28f6c06923d9489e03380c32406053a912c33923420e7a41bc8f3106d482e401920b05f11e6e477879aa37b46f417c52238ca2472e38391cb11694886073921f80b202ba909c08900d207dc909921d84fe1fdc90dc8ef1005480690087f8a43301a4909521783860664061809d0feb1e9447687988f0f023402880ae8f0b21843bdc0c30f0e1eba03dc7f50ffa1dec3c2878d10be01ea8fec7a9018501ee8fe807aa42b238c42d521383ee08fa908c4270b4211fa907c077000a051a906c09b05ee1e6c905c8ef102d4826049852301c1481e90180c2a3ff47fc061520591c61f0a901c7c32403238c3d451ff8f5645540a3481d8f0a20728fec00908f147ee47687bea3f3019c8fbc04123eb01dc8f9c0c3237746ec3c651f191a61f428e8d1d10fe947be0e58146a3db00fc03b51eb88160bda8f4c8ed0fe9479e47787cc90af23b442b51e58186478e3e691e191de1e9a8efc7e303d5477604482cf081647628edc069081608f40f487f511da1f8a8ecc1e90186475e8dd87e2831f023c0c747c58f8a234c3fd51d5828e01dc8e9c7bf23a323b43c651cf8fca473647787b6a39723cc46b51c38122470a8a6c093229947260338146a38f1e143fe51c58ffa030c3c287aca3870b941494193811e064a8e0c1f70479064e0838192a37f0bdc8dec0c3102a46ee47687a4a373098420e51b7845a45928dac08f032546ce3a28159064a0dea8d0d1a1106d080e10182050e3945fe1e1917ea36305641be51af814a144a8d6c171033d46ae473882191e220828d3c725234d46a639784710b4d469e18d8348a34b07fc01c51a3877a04b48d1482b91e620aa8d1c71f063a0d228d0c8f3103d467e391831d026a0d228cec5630b09236e46d870691371f64445c8e911151e2644d88f30fad16a62ea889d0f1222542d4519b8baa46661cf9197914622cc41f5195910e464e479889aa32317548c7c707113e23a446d518d8b4e462e443889391e6224a8c4c3af07620ca4148518786761e2e413878b111e16128c2d1810e39208e4748822a3071ccc2d45181806600d4324517f8bf245ea8bec20905ce0a428bdc0a5037545e61e1875ea2ef0b94147517585c60a428b9c5f50dbe115c284455d8db617c426385088aa7154c066855ca2e315842c1516f803e00d4230516d875e0ecc04881fb05ca0a428b5c1fb05620a3a8b4c3e5075d44fe219913ea2cf024c295843309ad459639283bf068d458e3fa916191da20528afc3bb0765457629881e10b7a1872421c8ed1085456e1e0875ea2b301cc24587410911455e42e915591a61f128a9c3b9063a0d1a8a8c0d301b200e20ffc1fd03fe1c728a7c0730a5612228a6c52d09ad452e29a80e0a29304142bf51478a2e153a453c8ed114d4516293855aa28723b443e51418e6a1cec35d513f812614ac267513d8a4a44ee039842b091544e6292855aa26f01b4292848aa26b149424451338aee15e438d870d068e08d41118038a2631b8c386912f8bf20f243af512d8bf21d7a895c6cd22530b9c149512784020a3a892c4b30d8922de47888b6a2471a5c88e5121821e063288fc5710ae600e288ec20105c6094288dc5ff2233159c2e951178a86444a88ac5450a9232ca889c471094d) (ReplayFast.packedGroup 6 0xa4604882908527024414951278122449a14ac091052944ae048912a891701cc245415f80de057a058c08d016102be04680ae816b023405a46658e421992336c7210cd919a639086688cd71c8433545958e4616521a4c72506910d3e392834e868f1c941a347518e3e1d42890c08f22410636047818c8317023c0c54191811e0642246c0730919123e039848e891301cc24451538e4a454a8a7c433229d4476038911c902f140c3af48039006098c84042bd857a1d7a401c6f720fa1e96176923e836f0bec0db906d2162406c7ed81651ca611d43c8c1631e811e1e8b0827e88eb070c2088802836f06dc3c8878705a611d47da8eb11f7e3ea4042829d03ee205a23ac1cd08ea01a43d28e371dc2400c01e8405033201da92ec63b087901de92e807688eb021c16990551c623fec76a8399033200f414e84748deb1bd485152e39bce066c6ec47918f221e1a96fc08701ea065c0b94791836e0bec3c88fbf20aa38dc0e69003080a200c910c1631e6148763228038901f13fc2ab4803832e49748f648018db61d7a3fcc8d5101d1e460db82fb0f221e947058fa90186058c78c47a583ee022416981cd07320a14402880311c623bc3fc8845243a4b7c80a479185a63ed47fd81cd0732101492a81631e5d030e20281c703ee01a404482d3011a47b43c6879111da238c3d288010fce2064061827f03de07a49368299053615040ca8fb124423fa293bc5b91cc149560cb87cca43b01a492a47d38dbe1d7a0dbc1b70f0f3f2482d908905b2021c0fb8399050a200c4778845039a42a41aa92e524ed06de17d87d30f0e48720dac1b70eba06d290ed003080a3efc0e6806905a6422c20d835502c23cc45be819723b607a40f987e70fd240dc47188d304c61fe440d90a304861a9c17e51c1878a1b8c161423f80d2201411f88028f0f0b4c04481f70f0e47047588fa9053a205e13f880311de205c8ea51c183ee02241698399050a201447187f900d20b4c90e91c1053a4a461aa8eeea48b49140cc81971d154916760819b1e49475616991d48f0f07dc03482d30f0e3ea40e384051fa60d5492252538ff2238c97e478783ee022403482d307320a1440288e30ff21e1c40480f524a649561aa91c0a4a7058479e524f8c0243623c3c0e3032a1e1c14c921d900623bc40b880511c61fe403482d323820d5480a91d5880a0bda404c089039a0e6492981728fa70b4c82a8fb5011207341cc8ffb0f4e3b5414e81990502202445687a10fa64bb23d3c4050732073416980e30f4e0a643c381950f9b1efc0f447c38c4241fa3dfc0890fd21f9446988ef100e1f3494847a785a60e64202808922c20a0223ad24f05010bee8ea82fb20da42c47ed90931f0e0b440e581f7203611d477b819921820d6c8ed44759fb6406c0fb80f70396021c16880e321820d6c8ed92fb03ee0b44034806d04fe484c40288030cde238c47787c30f4e0524061859708ea145497842fb85f63f2482d90891ef6021c1cc82d903ee0a1440288e30f86051a17dc2fb0f7e48747df8f771dc2400c2028199039a051c92a81e8a43b0b4c04481f7243a4b8c7ab52ed813600140b9521d86c207dc044806905a64bb4758829d24394bb61b081f7011201a4169839925dd1efe16990551f6a3dc476a8089039a0e6407b829d0502202445687d325e605ca17dc2fb25da3efc3df8f76a56b1b8c28447bf839a038c16981470f7e23b43f18815256a400a97fc2fd0d4a098c85152eda5da3d5c1b081d103ee01a41698fa9080a491692292fd8112038c3f3880503d209fc97dc19505321e1a976c1f701120b4c971c399050a201447187f925c54ad620281e9032a4ad43c352e380d20b4c97191c0828f07340348361028d0bee7da81cd20aa0e6407182d325da06543c3921f0532200c47787e5102e3fec20282fb25f31dc40f752ed9ee203dc03381cd073202240b987cf11c61f0c9718146a3ab47549768fdaa5ef072c3c888e30fce10440f452f5806e00d411b9173027d4bc624790e8a5a74b4c28d86210f4a23b43f1887d03de0bd42a751d5a3aa416c82a8e311f6a3dc49719294a43f02240468285050207d414c921f20614b16402880311c623bc3e187a7258a052294ac1cd00ca0e6416981470f7e23b43c680650112483c4568809252a0a128eac2d923aa0d847ab8f7b1eee021c0e6839903ee0a1440188ef108a3d8496fc40507b9475616c91d51c164b7c7ab51d585b201a404392f1039a0b648ea52f383323fea248c07309214bc61cc81f725df0a149228804a58b181c0615253850a1f4692987d0909722b442551d59eee475471b526185b201a40e692c524ed1ff693087fca5db41b48588e531f0e430416892eb83964ba61ad91d4a5cf1fe44718846a5cb0ffc200900aa5c74b847b8835720c94b861b083551f014b7e0e891d490df213443747cb91da1f2a96ec0850542011c04d423f91c623bc3f887f9102e085c11f869f05f14b6e3b981eea5b314d494e52d782a2044291bd237050944a60489128a5ab01a411f52d38a36030a3d5c7ab018549a60349268a5a301a41b09200a59f03b4966c52501c14b2e07692c98a4e03823fac7f5013d4b1e18280e0a58b491442347bb91a61eea961c06523e94b0620281e8a57f022491352bd90ae1e323c2c06501161e1494552bba3ce21628b1c06522c5)) (q (ReplayFast.packedGroup 6 0x4bc480a401983ee0b3c14d88c704fe07dc1678805245e08f439887f10f72499c0348089009608fc00c48179ac6205c7cb52f186b64bbe95387c523dd0cd617680e08033012c00c8215042e047431883350886193c2b291caa59f06c40d9875ea58b1984232489991321f8294ac5010ebd49e68fd91eea10303dc0e1879d0f321e7c90287cb0fd247240b981e906a2203e1c983fd07f5181e7fd86071c62203c76a829d033241de01e809b11e723cc3ce480f80ca070c167808920ca102c92d903100b24b947979081053249e40219073101e065405780e720fa41dc93a928f8f1a1e4c3ca88690fd22074946c1ef0a820bf2407c40b00ca47740f485150fce203c940d22b24e9203e02c9077101d49e603282cf01124adc03b878d0f261e540ca88690fd2207405781ef05fa039c2a0907ca1030b3c04482f70f0e206400388f2a0ef129424d908120ee49c62c9926d8cc249ae2158464901f41f4073880ea16307d402090b08c0f3fec06186071daa0664478840b20c923c614e82cf011223c40038786a4c71b74163524d808e07d4401c09b249a09fa303cffb20ca102c92d903102ce3fec20580e3011a01b40e182cf1e5e065c07a81e90fca1fac8f3881d02ea0bf43038f7103be200a303c40b03d21f9c902806d00ce05248ee860720fe078c401525b81120a6c0fa8786a4ab3dc41c191eea4a70be43b982f6a4430afc3af521f886210bc38e42bf80b20afc28380b2857b0afc15e5213839e21a28e9d2b723a647ba908c2cf00820a6c0fa90b184fe2014479d22b256d0bee167829b00960a060fa833704fe08540dbc7f11009030e0db8351050223cc0618281036e0d4417d8fbf21263b8480181cd080a06641bb92111dc2400c2028fbf0332483481b90b10332101416881cd04861fec8f487e9102a07b43b888dea16319bc13190a30ce2426c29990b0a42338dc01e8076a41b0b44900c047054223c28fcc597091d0bee14081f705a2030c0db835105f63ac414e884584fe201491792a685f707dc1688845050a09fc1cc829d1ded030e14081b706a223cc17d8281036e0d440618fbf212638dc801840511a6471697292211eed42c62dc848e81870a0417d81b706a2030c7298fdb2036234c23a87918f223e1a061c1f705a20d4495387f724360a141cc8e0b1f52030c4698f1902c63d5a17dc281036e0d444798281036e0d4417d90b12006424c7df81c3080a0b440b0908b1e62065c8ed81e903e61f9c3f59037245e20c440e824325fe0e3a858c2d103ee42c47ed8fa9080a071c8b1d253254d42c60fb82d1254e1fdc90d828504fe0e6414c901b2476070c0ca91db218123ce8588fc921120b5c1cc81f7050a211640287a7a45e08f21bbc3770e2a0dfa140c1b706a23ed4836905520b60e6416b87a71daa0a74140880710924bb42028ffa8f4f3ed483681cd20aa0b5c1cc905b036e0d4404687a71c624a547b8806f1ff610141eb9163108e211479788312436015c07f8285050207c400981f5053200e49319031032a487c05b80e711e60cbc1c590648f4f3ed4836905520b61e9c7fd51638386495247ac1d325891e1e167878691e7008c97a48f1810a48323fac0850fe923be03491c491db01a490047858a3a1e12474c2d122c501ee035807a91c707148fc480985ae2022470c51b24d5237e169926c91bb147c90847b781ea1eda46dc08524b5235e03992ce91ab071494048d3838a49c2466c51925192326042928e918f0b54909407980ca01e20b9c08702e508f6034823c813f021404f428381120a0a13fc08904fd05d6043817482f7021c0bd447b80d611ea23cc06b08f1026e042809a896f022c25b447780d611da23fc06b08fd11f6035847c82ef021c0bb424180d20902122c0690489090e0348242829f019c0a7414980ce05220a5c06702950536033814c896b022c25a44b9811612e204ec0850139028604280a089c7151c271428581120a1225dc08b09750a06044828082f3021c0bc48c591d2236a45cc8e91189225e474889690cb23a4432482d91d220b2459c8e9117121ce47888728eff238c3bf483191c620c23f8c8e30fe11ee647187b890d323b493c477991da1de2427c8ed10d1075e42781d68f07213c3c14841909e2102414c84f1051204e42788128fbf213c3ef40fd916603f2451c8b3114522664598898911f22cc4474879916621e2433c8b310cd1f7645987dc8853235421448c191aa233245dc8d5118d21de46a8876915f235445d47b191e61ec2456c8f3119122ae47988c0909b21344574885909a221241ac8ad10691fce45687f290a7234c455483391a620ca3f4c8d30fd11df6477877c90a323bc42947ef91de1fba3bbc8f50eed1c1e47087068fc3237c38347b391ba1c1a3d8c8d70e0d10a6428842883af1f840eb40fd8f6203f23c1c7b301f900663c180188f031e0400c477f8efe00623bec77d00311de63bc801880ef019403b52ed8732073416b83d6a5cb01940e1803f032e01da953c069254d47be07b806723dd4b7e0e192dea33f0ee48cf517d812245f28bac09122e945de0489176a2d702448b5513580e644d28b0c0eb2271133e04984ce816f023405b40b3811a02ca333c7210ccd0d2e392834a869b1c941a6512380e2448a268c09309a1135604984d484a301c4128429781220a5a147c091051d) (q (ReplayFast.packedGroup 6 0x3ea2162c60703ee0b4400c829d04fe499c3d088070fd2022403482c5038606640f587ad100607a405085150816136429c8e4721ae03ac2aa40198c0e00647e98eb101860cd423a453fa45a49d219ac3350a7707243b38fea866b102c92d8fb100b207dc044878705320cd4705853b1e3214fc06580c901ce3fa490590f11fda4adc93a804309363f7c9388fe48a770b44034803f23da01dc3c687930f2a065443487e9103a02bc0f782fd01ce15047f4433583ee0224205878705320234168806900da038c91d819523ba476c28a835b1eae077c19a44759f52006630380c3058a0064983853b1bb211d47a6c1631d1536ce3c987950fd2207495c81ee8a773bbc98381df03ee102c98081c300a614ec0b092448a773bbc0fb808908161e1c14c930105a201a48ee81e90a2a1f9c3f1922f243219bc17686f1263a10743ad83bf263d006616286070186006499681c303ee0224908853b00ae3d348ef840b0f0e0a6429f80cb0192039c6d9920b21e24adc93a80430936058c7b48f8d1f2649c47cd4db382c63e5a29fc40b00ae0b4403480af016606540d881b323ba07a403b85150fce1fac021922b245e207493a921905fa11bc337853f251213fc2818db2a51343e489d9102a3bf058c7c04f4d8a76015c90881c325e240f47a680cb0192039c86b920b21b643c495b92750086126c8649271219d43c604482d100d24a227a6d2f1028214ec02b81c31e9a43c414c80af0166065427f92f7251a43227a6d2f10282070c04482d100d2435c8ef8299015e02cc0ca84d925ee4b4c95b927521b2010c24d90c9219e3d1e2158f2b8b6214c4244453ba422070c0fb808905a201a4997840b25e24b943c38f0d1e560a640378059264a039c7a5853b1e9a4a3c7a3453b83ee02243c382d100d24b4c310853b03dd4c96205808d015e02cc0ca91dd00ee4c9402184ff1e854cbe23a8f3ca65b391c0e192f11bf201bc0ef932d032e058c6f35309a6124a9a996c08d00d2477428a82ed01c21d9c0738e6b0a3639a200cc16701c60062993d3270f25493614f924c900700f4401532b862a0e72994c4e101394c9e3f490b4a6471dd40f45311807a4ada303cfb50c0e415285ad26f03d1231e07382d503ee01a401d8043216a13fc059829904fe231c402921b0cde48ac92f913d24ea11bc85c51f9807e070c04382d525ca4adc1fe878d23f2032c98e4781829245543c0530d8a4a155285fd0bf0a3201cc85c51f985aa01a495b878d263a21a406b90bea1e3039c0fb8069059e022413f88c7100a486c337922b240a497c95b92750a2a0014021846f0aae13fc7c690f123f22352946c043256d36ce6d9875ea5131e343c9879510d24c743f4881d07fa4a327a3c0cd24ea4c4424d8f47085616c4244524f88561182919c03708c514ee03482cf01121f8c991853b10d1482e06480cb059e129437b92750f1a48cc3ca51df838607dc03482cf011209fc46391df100a486c3378f972456481492f80f724ea235428a846f0b2e123c88151df859e022413f920b100a486c915925f0a7e49d289bc71f0ebd42fe28d92f503c642fa886c5a1029d442e43491de8acb21a494442fb90821c1a00cc051058a070c30381f700d20b3c04480c30032159414c829b015e02cc0ca84ff05f6098c88591fd11de4774337930d1e7a432489b80f5009a4432885c5150ab50bee81e816505f515960e181f700d20b3c044827f0f0e201c90d840b23e21fa492f8f3d032e03d40f581750ece493a00cc1f700a202340e18069059e02249938299053602bc05981950bf213640dc875b078e142400c88ef23ba19bc86b903d25a6098c86c930d0a6244ea00cc06903ee4c9c14c806d03860b3c28a801904c64c7c2b2851b26521f9c3f5922f103a4864337910b05fa102c89d930ca65307a40f582f50a7a326a2b2c16525fd006603481f7264e0a6c00c851b0ac94c9e0e182cf011209fc3c3921b0816497c79e8197059e022413f87872416201c20587e921ae15040f5510f832a04fa886c41f0efd442e88586f70ece443a885d10d03c6442a828c51b20a14c9628a8f4b0a363d340f18334a647032406582cf0fd61f8c919c81d24664c72990c2ed07f54c7e36b86390c8e08da828c7671cd515963b39050858b181c0fb80890aca0b1298ec1f723d248d498dc23d050a0d441c983fa8acb181c2b2901525e2058c7b047d182e61f4414252fb8bea1d7a2b2d2fb24223fcc02c860703ee01a4167808901863c9407a91ed007e1e343c78795245647a491a8779239a207411e921904fe0a14318873105320e6c98d811b0aca0e0c97882fd263a039c37c9026a63b3d840ef806f011a4bd48fe81cf20514c6e0ca816d015e21a407390270a3640a63b39028a63307fc11b5317a45601e298ac5332275159608d856502394c4e27f8f4aa62347b495b80431e854c3e330826e8acb49042b2904f8f62207a00ccf4b209e03d400c530da1b619c4867510da21a19c49829102a617037c1fd52ffa1ae4bc47cb42fba5e23da417d8f0c858b3b0414e82c4a5c7376497192ff1bcd4c263fd883307154c1e77792f11d354c1617693038a660382980c08924b61e1c14e8ecaa5ff011404d42c58f0e1dcc90542c1858a1d6c16052fb8c0e386480a92f102ca3d82905c2cf241609fa11fc23f1ec14bd628a8334847f) (ReplayFast.packedGroup 6 0x389c01682611cda23d41fe931d02c6231a47ac1c303be0b540f487e7245e4a9c90c83510ce249dc0af450183860b540fb808900d2023442280e10a023b52463c79905be231c97147d1a5e2391a11fc7d102ca0b5411f924d11e9358e31c866491eb097c404cf6925e240f211fc199047d201e78687a11e791f460b29307011a1f4403682df05aa07dc04480691012201c7b0884511ea1eb43d592670fd209fc0f48299250923d60f18f990a42146c7c9916125fd201e04687d100da0b7c16a81f7011201a49789015108a078c86c880704fe0a641f7830e908b0b54044806901c214543e683fd23b1202602887d105be0b540fb808900d2065476a80b10f7e0a6415d82b903c609fc90d925f1012358c7cc851b252a4bfa404d2f1202a065c0b38f3c900f201c8f880f711ea05d23e8c1c303963d823e6c2d503ee022403491fd0f5a48bc933931a8f7f01b4044808d24760384280c2990a2a48e20bbc0c305aa07dc0448069003205dc07480e501da382c7298e191bb23cbc734839903321efc3e882850a0207ac002921b0f32497c29c809c82ef030c16a801902ee3f6c7058fa910123ac44228f570f9a06746f3c1611e3121161b088091d62180630082d503ee0a7c42248099f52071c16a81f71fa610041aa91628f9b4934300c25f1f6106de07991c90f8e471c953417781860b5400c8177036e18047298e19073210243e6460185aa49346f382d5249a097c7f98f7b207906de04a82d503ee06649228e1920360e641428805240a051c0b08f6082ef030c16a81f7011201a400c81b71e5e20247298dd91c320e64934808d0f7e0a146fc81eb100e486c03791f124be05dc28a86011cd6078417080e09013202477b8ec11ef63bba404c0c300323dc40b088092182014416a81f71e8203d41708e3104fe0a6491d80b30bf206e41e1830e9c6338c44024f7190123e1c97890c0901307dc404926901ea3dc40b08f251ef63cf27b8cf611ef63e02718c7b90dea379e12f90449a830d5495341b78032030c16a81f7011201a40ca8e311e5e06dc6a08e531bb238641cc808d1daa065c14282b90576379c402921b00ae481492f80b1028e14546fc806f01c20784735851b252a39a20dbc2d503ee06dc77b8399050a20149179291254d06de797819505aa07dc044806924760a6413f88052436481492f81b72036065c7a081611ee106de036808d0a2a03840fb82d5032a48ec14c827f100a48bc02880b124963ed427f81f705aa09fc402922f04ca4a9c1aa903d21b64324326804f036d3ed67da81e1254e0d5486c851b21ad3ed697092a69ee33e1c3d090c09c63030c00c8e311bb20c0476a4e3185aa07dc7188ef7248a0e641428805240a051c0b08e9a9c6306547184f2f839a070c80d4ed5832a48ec0578e1900ae065c6f34e31860248ea141c35524c1030e7da80c31c620a0c76a92f31ff6070c99393109b1b18ac32947c381be1552141c01901ca02340618e311f6a41546c68ffb05063f9483682df0f860104021803f206241cc797924b057f0afc96747c3838601dc95b83fd0f1a1e4c8fd87cb0fd207ac3e18f7101ee23548f7817302ea17fc1a8839320fe078c1fd47c380de077c3d284750f8641f27f2c5010f1a4adc0028007101114061cc82d70f9648d47f2801305090a0e0e180e5032a065c9258f2f2062015c0fa8041015e02c495b829905720aec3c690b1246a229c06082d7050641b40b88d8d0ebe1d9c280907f250641f27f2c399039a05ca7bdc2d7073210043e640c3803241547da90651ff63dec76a80c30332070c0fa8047053e493404d905b0f3a1e7c79792050fe21fa40b0821524aa07a27bdc0191f6a41547fd906504be40c47f2900b1ef6416e0fa80f500960cdc37a87b50f7a1f2c3f992df04ea0852805cfe51ef607d40e180f50dea1ee420792fc9fcb065c7bdc1671e5d3cd60f18474836f07d413f81b7042d1f360e187cc9dcf108423b4281808a0a0271ec0f5066e012c37a87bd0fe60854463c299061d030e12f9030803300647e480872112416c16a80692152030c7f28e3d25e23dec0ef900b0386231c773803d03324adc03b878d0f1e1e4c1fe88690f361fa498e8515013a07ac06584d90a72155485e48c783be023446380e7217a47e40b18f34918f02340e181df00de021c16a8069217e42e497a88690f1a4adc93a88c7093642f285fc08d217e1e9485e50bf8386077c04382d500d247e485f8f350f5a03fc8e392a706a247162dc815ea29703fc0af50f1807e4ada3d2c1df00de1e927f2c019211242a482d8fc925e205947bd4f9b83d602743c3c79b0fc90a0614f82808deb012c19b811a8c0f487c23240198c0e00648458fbf0186400c37a87871c6d200e01e819900ed1e1e168840b25d6471237ad08b20063efc3c38fbf20060b4420581c3033207a43f5881d05fa483481b82630de91e1e8458ee101c60234168840b0f0e1e847bb81df00da070c043806902c23cc40cb81e90fc64bd443447a186b647ba3c3c1c30f8e47ec40e87e305ee07a414c8195033248ec770437386e60dac38e442988521eca23ac2ed2295110e31c86d6823f021c034803b00ae016402d92b71e6240dc84a878f01ea07cc19b91cd0fde1df408f844304310cd63dc879c858b1f1412140198c0e07dc00c829d01120b147e987870816)))) (q (q (ReplayFast.packedGroup 6 0x640618147057e05e47988fbf2116047c770803d256e1e348fd87a102c63dda140c2df061d047e14081791e62422c7df8d97011a039408f81b10366400c15c9273256e40dc021922121290ae60e1878d0f2647ec3f487a103d63ddc03781df0f4a11d484f862121410a067df8195023e1bd4770411f82f23cc48458fbf1b2e039408f924b015e02c481b829905760ae40f9804124e61e343c791fb0fde1e8410a8f77065e03fc97d813e82f3422c1e68fbf05de03d401f92b70f1a1e3c3e5879b239a1df4140811b023a0ccc3d38ee101360a8c405883723260e740b98179039e1ed62b185d28f4f3efc845803f256e1e3c8e6877d050240dc16f80e5056e400c94292e48efb00fc95b878f0fde06540cd8ee101ca047c92580af206e0a640f9923c8deb066480144038bfe07aa15fc14702ee3efc061801921260b648458355047e40dc15f826121450afe849908b06aa073415f8ee1007a4adc3c98833080618063a5838e857f0b641aa823f206e492c0ca9003080201dc0f480070f4e1f9a11fc1f324e6474411e414782ee030c00c81471c6e3efc11f8ee12116097c1329037214618047bb82bf008e07cc043806901ea0cdc0cd82810f6a1ef43dd87790fe61e7c20f8219013a192c32684d9212a0154231460184be40dc02381f304ca428c043806901ee0d6c3d087c10f8e1df48e3841f048219bc338909b0a7314cc245423fa1163efc11f8e3704be40dc84580e90a72180415f81f305be38f2300d003032e0afa29dc31b068d14e671b825f206e422c7bb80f70f421f048e6853b0dea14e229dce372006065c29cc1671e6108fe71b805101d23efc1fe8413060e400c76a923b0166070c0f485f90fce06e490287a102c23dda0a3c1772126006471b8fbf0186422c11f81470802400a0a3c35505b207cc11e87fb22aa051c7bb883307160cdc15fc1611e610a0607a86f4847f097c81b4177818600640bb823f05020afc758803d05be0f3416a81f7256e1e348f49235254e0a1413f8319073e0a7c41d88231fa60d6c7ab81df263a0ff47d4853b007a4adc3c988330fd201dc0f7819d067a1db41c842bf81ca0a046b48fd30a7218043c69273256e3ec4021803f24963f7c15f8f188c03039404682df23d24a9c1ad8fa91eae07243c885351fd514e6072808d05be14e43c69273256e49d47d8803b00860adc0598fdf09fe3fa425282611fd914e616a808900d247a443492a70a2a0d6c3c88f5685030a040e781c3205111060cc81e88503110414045018a3621a2140c7d1050200f401f8f4c85030b7c0fb82d50c0214e43c691e9254e0a143e881df00d20224434931d07fa4864398878f239a1e6c1cd850110060a040b18f24900b1dc454345019dde3b042808f4c8fa30b5429c87930fd24c1c3e88803033249ba29cd2b724ea14e4021803d1df24c1c40282611e09201624e84a51dfe3c0c21585b9226914e693992b7007a3b2a220c2df011a039416a8069011214e43c688690a2a1e440fb923504fe0a643c987e923f61f444028441100d201616f80e500ae02bc0ca928503d11f467b092eb20291e4603781df01c114e693992b724ea00ec021803f01ca14e492582b704c202cc2fc879103621f4487d8dbd24411f46252816305aa205c97f92eb09fe43223c8cf4f1e861294989453981ca023416f88091fe601bc0ef80e1108a14540ca87cd060e02ba11fc177047e006406185391fb63ac401e92b70f1a47a495383551fa514e67ed8539038e3ea229ccfdb1f52039416a81f71fa610041aa92a70fee1fec8e3921b0fd21e5413f81e9256e0a640ca803b015d08fe0bb80c3003208fc07285392036430497885010f211efe01e84a109c218c603c9259013914e679782d503ee0e643008284847f3cbc061817705aa07dc0448069047e180414283991dee00f495b878d0f1e1e4c434879b0fd2145480d8199013a07ac26c85390ab243b2140c7cb0501180616a808900d2201490d922b245e497c95b927524321454021803d08de19bc77c913b1dfd10a6170830e847f0064061817708520b5411f901b218214047a08057015e065420782d5011201a40f480770fce1f8c021922b245e21a4871927524321454237866f227643a2280c0f525ca00fc0cb92b70f1a1e3c8f491cd254e0e0c08d44738db61b5a220d2e5007e065c95b87930fd249ba214c2d503ee022403483991fca0a140ca88052436492c915922f24be49cc95b927524321454021846f0cde412489d904c850303d40cd877902ea027408e863108e615a42208428847f0a6415b90b1208905de061801902ee08fc70585011eae18047d481c91fd603a47e981df00da0b5412f8fb1050211d2300cfa901d23f4c0ef806d05be0b540fb808900d2097c7d8828101c2211428a819524be1efc90d8eb1053e09fa140c08d1d620a046f345018a0207147d4450181d201b416f82d503ee022403485011f523f4c1ad92a70fee1fec8e3921b22aa1fa43d6827f029a07ac3018feb04be078c7d88845053e02347584501832a14047588fd306b61802280c2d503ee48ec14c827f100a48bc953835b1fa508fe16f823f019203a407280ed1bb238647348199038614041fe90510f9914060e182d5011201a40f487e320a221a211fc23f1c32070c16a87d11bf2077c03782df0a0237640cc924d108a) (ReplayFast.packedGroup 6 0x4c1c06792b1259e3c7c2dd802d02be4a842e3890f12e6290418c8171073e20fc45180fd0df61bf439885d714f61b9c54092ff096624944fd86e3260103f695885bb259e3c7c067802d02be4c1c2e3890f12e60c6470292a1148205c41cf883f0fba20f43fc883b105a05041b280fd0346067c1778413084a0aa42b544258226083419b834f129d067e0478091011a3a94049801d083a3a9c3ad83c1077e249414d82791d424c7c54040fda5623c7c067802d02be4c1c2e38973063205042dd92cf121e4a845208171073e20ec4168365107e1f7407e819f084a045c2e28a1a884b011408980cf005a057c2e383fd011e253c1df834f072220cc3c992b7083a097c6ff40fda5623c7c067802d02be4c1c2e38973063205042dd92cf121e4a845208171073e20ec416836510460ff40ce80fd1e1e10944a783bf069e1074047839104be20cc6f08793262110960468091067a083414f8925060e0b0207ed2cf1e3e033c016815f260e171c487819d256225cc18c81410b764a845208171073e20ec4168367047220fc451888b1046210447c80930106024404781610ad2380470582d503ee3aac4a781351436158c2c4870701fa175421280490392147c8f04eab867a083414f82670ad70c1c4924569a59e4b9c78f890f033a4ac44b98319028216ec067802d02be4c1c9508a4102e20e7c41d882d06ce0d94411873d07fa020c00e802f007a4adc3c6879310660e44197833d065a04fc2b6871d0c5223142b4856b251138161fe802d019e057c0468091011e171c487897306323f348078fbd1d560e7c41d88231d76044c0b0841b1c0a00f495b83070f262494419829f067a0e4298dc5fd0ed1403e01680cf02be05c49508a409f9b0234047900f1f994c1e78f802d019e4c1c0af53138cfa1c72983c5c725c13c4e1e28f128b770f3401680cf02be16d42dd8768a6030f040468091060e0b1a97fc27907421b0c97ec8c1107920164028a60a5ef22bc3274f0f811a02440478ea51f3e06747874e3d8a3a38f297ac5631ef620ea950c093011e3e8e2ba86130bd93c4e11282c89d7702340478ebb1e253c7e3b6876b14b13aee9508f1f03363aea789cf131f454bce41a87949fe71c947f952eb8ab6143a973c02d003a1c94391813ea5c70f0c20b52e193824b4e3ba8a60a59f0234047816303694ac601680cf02be171c95889969d6706740cb8eb2a5731d7420e52b18eda261a789cf13033a3aaa950c19703323a12807cee90332403a94ac05b0165169e37d87010b4d082610382090e394a4604482cf0f594a3e28e842708fe4a8425d528d81da1562944c06903e61de2942c0f710b54a0e26884d70be2422293bc08b0a3e21a210ac1f3042949c6098834ea4df076c934c3a903154956299848ea49b0b6c155924583f60a3a91ec6af0d56325a91cc6a50d521a846484f938aea3e4a91bc62d0ca5488e030860693df488c4e1844913dd488e225844513ad488626e84db1d0d365e6cb8476a43b146424d8d9708f9484621b868d0915483601e84dd0139482e2e784b4a40f1a5c12851f9a3e21e7c04e51e385be0fea8efc09105ca03828eec0f301ee39da8edc10d2369216e033885aa3b3018401c51638c821d0c38e515fa5ce0f7a053c30b07821b8c05382c684ff0b3c0fa829b04fd43b60ec810702bd43a62d890e38a62123a839c52b20e543660e292070299430618d83c7069142fe0ed83a905ca0fea85ec3a922ed42e607280b2a1630f8c19183aca15317e405681bea14718ac32850a18ac2161284fc8ab1169426e3159222a12b04b41a45093826a0d22844c5750bcd41fe080818aa0fb039c2ac50738866122a836c64f08cf22cc465445f88be008c233505b80b613d42168460a0ab1c44333505190520ce2826c7190cd5412618e83b2a08b222445b864f0e02160a81ec56f0b2940de22b8594a06308b41a5502982b2406e3a285c0a02b1d141bd500b877e08b41a750039116160a7f9c3bf0ebd3fae18d834a9fd3115c3354fe5a34249227efc74502b20dea7edc28d22bd3ed62f884c70bc93e662f98f938302179a7c3c63d00713e06043808b1dfe158c44f8f7b9116161209cc1390b293dde31e863b00713dc62b785e49ed30eec3af4f6182760d3253bc7f91079292e53b8a4a9eaf045c0d14f4f90260a9a7a6c3a11e8720dc3eb4f41851a0eb2798c315074129de3b88a769e5f07ec1484f198116021478c4f05811602247824f25860e105278cc54709c93c36043808503ce0682782c62d0d8d3c0e1f6852f0de13bfe2b185d69def01a442f9215238e47f400792d49dab17e48bf83c301c202340dd4ecb8be217aa760c42b091139ae95886788f0f07a43c3809a9ca7016c05843e187320f8271ec427093a379a71bd1fb0f3138c6169840507ad389e02184a300f1386616984050f5a212c1eb4df98086125c6f3c4791b2f4af403c4d6980a202c2308c6110aea179247ac1d9020e062a463c6e30a2121162ef9120902f0d5c8e44809880a071c03b480783a20d848e447d18b6a057a221c6d908851ef60c5818f021e17923ddc78d00f11e9e323921c8efb1a34349871c8deb1d7c15d830e866717dc3af42bf886e10d438e42b981120b5c8f141b7878e0d1a0bcc08905ae0e6491b4177a3a24b520a3c2fb0739047e1b081b681871494245401982ee)) (q (ReplayFast.packedGroup 6 0x42a2828c3c7225941362f9875e8827104c924504186ca49221c0c07100de0fc41918380a0031dc45164f73a09a0d1a4ccc07100de0c6c1be437f8e6a01cc036802b003617242e3875106fe1da48008fff1cde44147b983eb0d72119487e84971331268e3ba89a2a01f18dc34d437f81b2035430e8735018e00ac00d875106fe156c80790338d721192807c06d1c9201cc86880d901ae432c24b89c50d6e1ae44f790058aba1bc21bfc0d9018e156c1bf4f89889241c24ccc9d10eea266244cc72f113246a27b9c95312b63dcc23886b712d53dce4ab895300e600ac00d86b912ce11947c4437f8e6a1d44039807100de00ac00d876706fe3dcc4a9895b12ae1adc35c896b12ce1194801c4711f1311248794f7380e23dcc1ab835b20dd3dce038806f1ee60d547c4500180e201bc7ff908321ba0d6c7ce4fff81b23fe6063855a9f9b01c403783eb06ed3ede3c9885d0936480a718c1c71c613df6347871c9ef30b44477407b80f64b527b5c7170e36082a7b2c29705220c8c7acc3bb075d3c462f981be9e1f152c98b888090db21544364ef9a2a2122a76fc4f51daf10b42674ed38bbe46d275dc3ff05f93aae1de912c9d4f173c0bd4ea380ce074c3d64ea188761c7274fc0c7018a10b402f80389d3b178489f46118be212fc3084e9988ba01743354e93835241fa529c10123691bf629786d1087613422e9c8ad103d029e394872b0e5a1bf437d876d0ed61dbc05388cf1146296452a8d11176a339c62189e907d617f4309861b0c3233ec37786e70baa174c0708d1502d612cc658917f15a205c45fa8323076e0eba053ca5914aa34445da8ce7188627a4309861b0c3233ec37786e701c2345436086c3096609cc65880a7163e09e45fa8a4d876e42c251bc31902e246420d0c789034128961db875e8adb15b43a2871c941b1124504c62d0c9d28160ac874513c91bfe37e86ff230d27a639f83eb0ed127962ba85e520e617024eac4492089261e2638510930b21e445e49658c5a41b43604921864204a41a649198c5e1b0248bc05b016d24267159061092e418a47dc77114c1225631686511007414445f4231811a0244370823105911dde0468091060e0894160417782ee01e233ec19f1309195e8488ef5053a42ba00cc0190ab3261c3b8899080333c7c00c8804812f0d5c8cd40198b8e006404b446b8be21dda04bca250ee228ba00cc965012e006423540258126023c2f985e880330f0c0ca8597112a1c7c1fe80fd01a603440678025018a024c0468031005a0074048802f011e06d40dd8ed5025a04bc2f9832d0afe1cd438e87510cfa059c2ac84910de2118435e80190a3e200c36485a10cae3b7c7698eed25e23a4a364c6c91d3a136c74c480393da17fc4f446c989ba137c7c746578106024403381450b42195c01e92b700ee1e348008ff905aa21a232bce4506b638ba235c097078606542cb889512ca0ff407e80d301a2033c012808d00620074048808f0e6a1d4497189090c3a23ec2358657036a3b5448c816708c21b240a289172102200c72e8e6f123b01249944917a00a40649788ffe8d933d946fe81c31005195e38f8093011a00b4017808f0bee06f43af89190b1e164c09d850b065a1c7436486570dc924261e1808d011e17cc0dd489581a200bc128889512071cdc3a840978e6a172404b4275884e478204bc751112a165c06980cf012e18744b280fd011e09d44818a09140a17fc0b8846b9fae3d641ad8fb684eb03f44b2809708d61d4444a859701a6033c30e83191e3e0ff4049808d0ac2245c48e8909146e05c413a87690eee0f3448c8759073e143441d843f200524762ff87711479246606980c50ab5245e07e808d012223ec48c891720ae0a7414f905d04c240ca48cc0911ef20a7414f8f7d04c23daa48bc09106b6423c14e829f215a098482048fb9de63a7c1ad8ed6912b034401786b704a111ae2cb80d3019e187418c808f123a23ec48b891902e2158c2ff8fd70baa3d641ab9198812f259478f80fd0126023c0cf873508d617a42f585fd0abe025c48e87711241025e3a8877701a60314049808d00620074048855508c2025c4818a0913ca271c04c85431dc63bec13c84471419025e3bb83fd112a1dc404b477781a60314049808d006200743bb88f781a60314049808d0dbe4baa44ac7330632024c048890913aa09d447b8a4d2352225446c862b0c5e291c2218a5291ef034c0628093011a00c400e86b30eef156c232850a84eb275447b80d3018a024c046808300620074048808f13da15542308099088a3ab477d8edd1d323be40e585170a8a09d4434877688d7067c4b2873306320234018801d01221d642f8846108d6275448e8909141227b422280990ac23a8476e827914a511ae2f8819f01fa1dc44908a17012f27dc2cb80d3018a02340418031003a024404784890aaa11844f084450a863f847c7909721e63bec0e580f700ce09d413b846b08da025c8f0496592ca1dc44b84e939d523a4c1ad8ea29d43024c04884430dae291c314844b1c171f84702c88f0b05284644787e0941b28442218a0c943717e428749739e3a3c440cc8e82929f194447cc8af104920b6189833a8b77084c750456b8c5a19422b4c62d04f21b0a212c4b30ba5067e049808f0bde067a209c827111e42821b2c8291121067e2b785ea81fb) (q (ReplayFast.packedGroup 6 0x294436e86d91236291410982a7102221e4273844713a51be64a386f90116233c782891914963d3c39d86e126e227d63598750919f251c0458085119e21e427285451e32274a37cc08b010a022436288d1119e204c43c86f90549251e4a386df13ea1dac4fc93738d7227ca4a3c94714d23d3e3b88a44928f0214044894726e627d436d8a7d123e3c141098f4f11a14dce37189f4a6e31dac491536f86460de24a3c9470ee2246c37189ea928f02140448213054e202c4568f050ee227ac36d8a509283251c3b889408df31be4272536d8ee2251a9b5c6b712054da63d480030022365a9b3c7190d354d9631c86d90ccd4d8e12191d1256d4d8638d837c901300fc404535f81ce02d29aec29b23a9289e29782e70daa1bc203dca2700f54d6e3099088a6b3017409f4d1d8d5a1a9c3588d1ca6af126c87b535587660aac8b652398d3e1ab43558c98991b324c91c8c8c9da7043c769447580da038c23a535383e60b6411e4d6981c635a29a8c56f0bcd4d3e0ee907e8c871c7490f864300714d362159134a697108c26d84b4a6931a0c29c5175840245d2027c04f093e1934227534783f209429a2c05b015d4d0e2fc81be8137067404d4e9380de3a4c24b849b1f1d4d062fa8594a67f1c3438485c0a67b124c737533b8ac6160a958c04525614ce62e6861ca66f17840c653358b82172a999c1c510b54a4613e926725214cc60e9932f8b42052204dc2a1013543de87b84a10946441a87bd0f3094a43da996c58108c14c960e28076a32300ac00d85f10b221182031c06302264642983c19d01394ac60ce8f9a866b011419a4ff98cca16b638b859480c70364063855b0b5a018c039806d1c8a390c2498e489c2f385470d84931c2d3a4e037806d1bea29d62498dfa8ef7126453a45ad81b23fe43bd84a10b5a01cc8684e6986c2234a6f0c78d256d28ce150809e8ef716b40318073218d16b624d806301b2031c039855b1d2513ce304884d0f9108ee3bd854e843307cc11e41a9912220a419f40639ffe01cc03680630b2637949838f3a80c701b42d6807100de018c10c8521035239247c19067093a074c2d090df256240fc80b8041256e1e3442b91fb029a23540068015047611fa0d4c5ad043213cc036849b1bca384c310806d00de37cc2d081d30a424c94734875f0352380c07b81490f92213430642198b5a01cc79d90d12026188403680731c8a08648094a1d814e1d32279ce690b5a01cc015801b0eb2164423084fb0be213cc6f0932d143a43448678fd10b9e28cc3109012a65b01b43ac802b003616442308e690be2378427984fb1c92391c70185cf146618847094a1d8eb200ac00d859108c239a42f88de109e617e427d875d0b5a17f4039806f004e126c24e8f3f1f06435c7ea90df027e16842e792b1068e287438d87150b8136c66dc84a11b614ca60fb88eea64f23e432a521985aa4862734c02b00361c8c3908464941739a426f8dda93c727bc4f1844714150e0639f8380a21f169c33b42198056006c232864b00e601c40378027093612947bf90d520c60714958903b008207cc939878f0f261fbc3f4821903d60cbc88753258056006c23286df08c14c7e80b849b20254c5e80e849b203d16b62d6837f14bb29743b58a54a60f126c79f52e790ba48548aa91fd001a052253ac4951cb516b62d680d9018e156c53a52cf8c6e199a828c72520a129d60368a751c91485e0439216a5270b6494952c58dc6456a2d6ca7501b2031c2d6855b1e7d16b62d6837f0b96164c0398a751ffe3a4e86885b3892e432a2d6ca7500e201bc0158027003600a42cb85c51d26125c24e8fff1b5643748338f83202e432c86f85b30b5a071423292b10c96196481f871d008249cc0f9878d0f1e47ec3f788d5029a086407b835106c20cbc7ea832d074e430a958c02b00364b127d3c01108fd3a4e0398fff21a106a606a8027003606a474983b9027d3afe2c8875e866b067419a4eaf9d5e3e9c0cd8ebe9d5f06740cb8eaea06f17d481b52a186c20b6486c52858dc602b42894a758a920dfc53a520383e63de28d4c4270969378e0e592849bc30354013818d1d5646d26e3cdc71bc6370c0cc8de09b8f371c6e4819b1bfd371e0ce81971b8d4546109865494eb1db45414335813a0cd408e4a67a3323912516c02b00361194039807100de284c5338a75145a11242388f8b06b641c26f3d15112c129ce2b08a638c562262513c017000e379a1bfc5c906fe27ce39a875086ff1ae41bf4587808601e422788510f1d0dfe35b85c72322044c1bf89d714c6289c8c58a0a86ff161c4ee91910b8e044c2c38a550056006c232869d14260dfc2a184490b16223444388af112627cc527c62b0c9d28ae2b091a893e728ac4f98561235211241bf853701b20354036864f141a169c539849b0aba187472e4587a322044c34e877113a2281c52185c7089228842b08587111a221c4578893141a46a452786e71491462e2b091a9231642828ccc49b0942431a8c8c06f00da05a28bfc5f11fe545462a4896ea25b2744858c77113b942be3c6885708ed42b62a587710a9942a6370915a9ce7126c24c8e72a1071b843af423ba4e61e3411d886893331ce44cc4df9884237e2401c803214542068f982f8a0df18ac8518731239541b6428844c8f8b09143e2814ea0bb1ce43a850578792) (ReplayFast.packedGroup 6 0x14d49a5517b8bf2526c1de945b282a0ecc1d7802905ca0fd48bd80e0a937185425f85e8a93314b430e530380e64c0aa4bc0370afd52562c493ad141145b635190a283570c7438f83bd068e0d24372916d03561d7aa49c2bf09215246225933b291f4eb432a548d88963812a45d37328cd52263b98ccaa30f0c4c2b19186a90f30bca42c77319cd26ae52a87731355520e61a877319f552066048773191151fe397947d8ac2382aa3dc0dd0aa915de2bb93cca8f315dc38e5477a2da0d1aa3ad1930ba951ce3ac81b8a8e317f42e0546f8e2a1d42a0fc3f1283d46261f29188a8db14b4268546b888a45c2a34c6a918955156a2a8b68a8a71db4a295467a8c24ee2a32c6370cd1518e39e9436a8c30f94971545f8ac61752a20c021006e1182534c61314d12dfe1c48b7ea5d72cec1c38b2c973f1cb43948b9e96af18f410f866a966f023404980c501a64baa595cb57166e0e1c595542ba8565102a2ec3290759516e047802f2829252e3b6894aa8b3151c2a48b44a84b1cd4a1b85350c3a033ca1254578a5e134aa2ac77116e9514e3b58b66a8a318bc361544f96961ac45b3544d8ee2327aa25c3af076202441945449819a1872194c329065600e20dec08f011a06f2a11c5f7284546261d880912311511e1f28416a88b0f343b453c7a78e1442a21c51101ce156aa20cbb707063112a12c1dd284950fe2e493b8a87b2ed43b98b82a3130f948c482e7076150ee395872d174950e61d6891f0e39473e08e91cf03d550de1f28768a86b1c84194863d0e3950ce1888338a8631acc481542f825e06fa9dbc55f0e0a4edc2ca542d87c64dbaa15c38507122e0aa14c69b284f14cc244542581b6078c8c45423825e1652a10c7210dbe3aaaa0fc73906460ef4a0ec3ad22ea4dbaa0dc32307e20eba9c1c32307e20eb226ac42d09a9323e9c186ab0d62323a9c1cd1f0d5e326a7a7c3b727063d3aa0cc057015d505e02b80e5015d50561d983af05ca0a42a07c82311660cf4a078652a82718f410f8666a8230e0c574540f887e044c2ca46438e86190a45cc355119622e433c540d86460ed2702ce051411502e2b0940988922834702ce05117946562229194a80f1a744f954059a1a1dd462451af8bf246baa01c76d0ede30f2a00c25104cd3176225844918b94ffe2248582a7fb01842325045889641129fdc113067d4fe62d08e8e9e9f0f947a75203a40639f29ebd3d711794fde39c8378830f061c1fa85e70e261da29fac3130e621ec2597c729165d3e1e336866708b63e1a9f9c31306714e8e411888b27460cf29f8c74b0ca14fbe189838306714fb602c80b6a6f717cc1de937a9d4310e475053eb8d3a1d429f4c33b27ae209a273c09909cd4f9e1098099054d4f96414833ca7c70c4c19e53e18a5e03829efc3b706460f8c1d753dd91f20cf29ecc8bd117e20a444793d906794f6e11482c2a7b31c142c453d7911e162a9eacc1d0eea32ca9e9c3f10e7e1da29e8c44b22e14f3e219852b09a13d3e7a787689e873d5c7a18a7c9f03045c7c0489b913642829e6c73d0e394ed61e093b4a7971aac3578b4ea7931aac3578ab0a78f135c2918512a5af049496b53c5806a135a9e1c6ab0d5a327209cc5f508b204e29e0c3c1226d4efe46588b314114ef68cb83a0a7774e243b8876b19994e26665876d19b54e1e9c39388a7734ee43b9876f0eea34629dcd3b90eda1dac62153b998a21dc46224b4396861db43b78b3a96872da43ba8b42a76f044c19d53b5860e0b2a9d9c57700714ec621d84d6a343468499553af8b124eb644788bca75714bc1738297006e135a9d4c37b274f0764083818ca74b239c410888906764e8e3828584a7070f949c153a1860e08a4165538b8e624e2a9cfc5790e39119e3168467141946562b18eff232a160a9cec57902b6406a9cdc7090ebd1b1e8d0924088cf119c363539988e219da9cbc11721414e562249170a7234e449c9c7730eea2d9a9c8cb3b0ee22d029c7d38f0eea1dcc68a538f98821dc46264147862a1cbc3158146846708cc335538d95ba045c66d538b918a232a9c4cccd0ede308a86cc06721b106a60d4858aa70f1dd43b68c2aa70b08041718296a7071da439d8a26a6af1dc43ba8b40a6971cd43b44d779aee37043108dbe9e9b0c547a681a2a60f1a7c40147d183c21f4215cc1cd057105e60e6817888d7067c2354ebb85a63aea1f0c2d707c1047e0e8811ea50b14dc9ab4475811a11d2519c04714651dee24e877a9d4f073c75349878be2261a2b6c7230ad908560208214a47b1a8491e481783a2205a46ec06b11b9236e01e88daa40f145c9a5517d83ba4cda8b4c045260d449e2fc9284a1270efc8495095878e42527c9c69f21453b4e175920694d317cc7c949df876e45a24a3c1dd1da508c61e28230928304b4860484583ba211248fc6d322f9233e17191269023427484b84971c711be64ef86f90db229a44a08947010a022c04486dd123e084c15388cf10214e0602c8236a6ff134c268856f085a16529bec62303d54dee0c093798bce1c6c1d94a7d810e022479849df8df229f44a086f913bd4dde29a937585ce03824efc947011602244ef8871115a1b124efc08b010a13944ef854314ad4dc63b68a56919f21e4273844713bd1be64a086f90ee2233a7a7c7150759294610982a6919f251c04580850112))))) (q (q (q (ReplayFast.packedGroup 6 0x1ace31b807300e21acaa70c2e704123d929d0c3c12741026e022809a87c307341f054af878e52baa40c5f329014eae36a93aa9fd31b7c7f4447583c611d24c3c6db130d4c761dc94e0945b28b403152a180d24a828ffc06723fd38660e38e18a5cf0b5498e450d80ce4b9a285c50d0eb2142aa97c35526a53aee16987ad103a3aea8b5c2e722d554b60e294daaa571284a94c04300f13ede3fd8793256e001c96a4d979f6e126c8aa88d5002a00146cb4de3810e378a029c0532349549ea61909486070c2c18180e0aa4b0f9420c830b2311548e176934aaa430f141128346aa3f045c924551d878a1d7aa8dc05f08c1546620b951787de0fb40705447876e511aa8ac08d01261442a89c08f012617aaa88c51f0b9e46a2a87d4bf299154360a8837caa1709541be55098e86093ca14550781c602caa82c63b08aa1992975d42b25d5540e33686670c7611825bfcb7f165554060da90ed02d153fe1bb82530cce53f638c871106f553ee8f3878ea9f305941bb54f78d2a1c72a7ac5630b1153ce00d802b08c153c616a807aa9df0204077492188ba2482a76c56f0ae646d2a3cc74528f10a8e13c82a28ba7174c36154eb88aa15c42ca539f8e824e7a843c08f01220eca81ad087206a0a8476c54dd812653721d7c1e3075d53a616d8292a9cf0b6c14754e584f20e72a3dc0c928f5538e0fd8294a9c30c741a454df83b646d2a6ec42d0071536e0798148a9b314cc2e054d785ca0a5a21cc439099d535603781df02164ecc0af50bb8b42378a85bd1b5037138fe71f90b7092e42eaa69d31f1c255346a3685ea82ff05fc2f354cf807e01e2a66c42b298544463e88168a213042c38e4e73a21239cc88854cb8932129472254c98e8a4e7a093c1270071531e18a8e0aa98b06b43af54c3863e0c8401c4921878e115449054bf864a52fa0a9c15302d153062ba949aa97f0c9c01c54bd8a4e1552490c13b12420d3418f8038a977158466e54b982760d3aa5bc7450af20c9c38e54b58e8a46c250dc0ad143552ce0ac8376a95f04b41a754ad8e360de2814d0290b95444e2a29112a9570cb438e536980d64da2947c5cf251d52863b381e106ed05760ae901aa93f040c082871ca93b1b743af46b38d661cdc34d549b8be617925bbc31506262ddaa4ac1f702f150862be85e6a6f30f241469421030217cc9bc876707615086a1086390dba0a3436b852f099e10b4114866a96a32d442a18b4ea9171d1c9dc4b7f96fe1d1c1c28b2a89df13bc3af5327a64e0ce26facf8f1bea126c7c55487a1da06e2a41c6a10d562dc2a40c1810bd551f61509076a8eb136c787546188561232a1ec62d0d8150963518d2899bf158c2b08cde912b0c4c44a541f97020d1a9dfc76f0ed62be2616c5630ac230b261bc44b186d4e46593821316e92d965b2933a937b26f43b98a82a5231ccc657517ba9420aa2827c6a326d6340a657c62d04260c4ca554c41877a0fd40be83ae986f11246304c198896112462a4c1588a216523f6c8850fd904e6a308138970308741158038967f18946bf4b399a1a1dc46914b1da4a2152a57bd3bf29452bce167929082734ee42e3813894d351d440f47e18e660c4c3f049af8896112462f413982720ef48c48181284904e609c89af291630f43b98d0a935f522c09c87710eea311a2d4c5670b5104e62e38138835729a445e413982721c7ca4583bd035617dca5941ab95ee04e40d589af163929a6447933a935f29a457b81ab283e18b44d78773209e2c7a534c71f027252d24d5c44b135526be5798b3b185e308c5c18213167126ae2248c56827306ac9c7941f287a2bdc9c889af0ee62c7c10993ef104a22bc91b81390b86332c224948082732bdc9c881ab135e1dcc58f821314b2507ca1e938f0c5a26aca43904f167204e466549af8356507c57b938f15e6310c4d78a690b86526ca418563167d26be57b939103562bcc10989af283e50f44d5938f185e2ce4611813929592cfea578c0896730c4c31685610e661ecc45794070ad52bde1de831d167e06ac59c8af729061dcc9c78ccb0ac63104a404b65a75a48da59cc31d077a06ac59c8c23167f04ec1a44b3983560ef457b948318860c749c7856329292bde1de818116c906ae2e481aa827317dc0c0856f22f617ac09c949e835706aca5b9477195e507c2e3877516722bdc60c8b3f186e084ca039490967318b459c8563280e527259cc775182a2e046168b3908960c4c399947c835732bc0d554b7995e1c7ca5ad48b077a17cca59c6e50ebd52763ba9409291a3002a3bc77523471dc461441aba91606aa657c7750ee230a48d18caf0b8e30c2657c7710eea507c5c493910626527461c8563271e18b43998e0b0892303a620d40728112d9618e9476963b310458e8b650426507c5d993ef104e223c65785c719ca4f446644a1194221622a58c7ab10a61822a0ec3232839526e6118b531736084ca4d86ad18c952be3569408a92b30241a486ad0892044ca4a504f976a33ec5b38ce704260c4c2b38733209e4fbaa56c62d170630d46178c43167630242b3873304260c4c35694ab8f6222d42b554a9a696516c30e40ab81564d0aa53c3130e662312a52c20d068d528e31686c2a943204c45f549f89860ca2a4ec71f1d5617e41de818122f61c6c76584f90375526e9f788f90ad522561098894a8b7) (ReplayFast.packedGroup 6 0x35746c3835b1ac135761ab83551ab9566eacd8ce8ab3f07cc120559d8ed62b12acdc7751865261627489850ca95666381833886070c0c20c5597a57a24d2acac62b2b27472c32755919b6e563e030957cab1b07ccac5c2d125a95626636876b18dd561e27f8e52ab0b18ac9fa55838e421c7c3928b6f022e2b5a5d1c71f27712dfe38f87252b052cae5bf8b2b17460e0c615558396ba1c7c3918cc1022e2b1aac0cad3022e3332abfc05524d555f6390872324d555ee3b88c8aaaf31c8438f872319a6336c3568c6e99af1c8438f872319a6336c34f8cd6aaef1dcc6244ccf8e421c8cabb86a50d56333aabbc7210e4633443508cd481fb1c3c3ab908701f955d618a8279074155ce1d58845287155c639183c9066555be2f688f50b8155b62d8914e9e4b0f041f58f24a4670084919556b80ae02daab4c2290dc2199aa87d50f0071559e39e861b0ed10ebe0ee83ae8c8752fc32153998d4e4e62ab2c06500ce01ac6fb55638396070c6f641ed8c4207b2aabc065059e1eaa900c40505a64802aa2c7590eb606eaa98d53124e54b5e2b7832303124b5aa83c7230bde1d7a8e7c0f3038a473a163c7590eba0b1a436c423096e21b4227405180a2541a8c6d1710ac24632212c56708493e86aab954503363e82ab0c2a1245e494e40c9252aabf1b7c336555d820204142f3555b8bee1652aacc7570eaa06e2aabc19d2a895556392871ca95b1c4ca5655538ce242c2aa8c4010505553e378954d8a6a1da2aa5c2e7052d5526292848e9f4b093c1344d65aa2e1da26a6c4470c9d352e6a68d65033a352a6a6c19b032e3532756cead0336065c75e4ead9d5a06747d24f179e2e3a22aa3cf1503323c8278bcf2303323c5aaa2ceb9032e3aa27d6c19d03363eb2aa1c7e91035550607b8148aa7f0f0c0dd553d84120a3a7a8c52d0bc23b5a7a4cf5109363d22a9dc52d1dad54e62e6818caa6f19848045535841245daa98d1f305ed475e16991d6a9e7042c0af546f8316495e00f9256a6a30c641cf531b95be492457552c983ba062a955c36f08354a2604480871d49496e7408e7b24b639fa92bc03508c548b601b8035065a487a8ddc1c5255647228c8c089059e0a6c8df5179859e0bf2886c199008e0272860c52b08661242858cef708f2005e008801711dd297652e85eb0bce19a4840c42d28d927f631b89fca0ab0f04792482d822e20b2819c5ef26b5406e09a834ea01b420403c4fcb9f9652fca5a500980c208da507c22d28de0d1c3ad8a0ea003530c01c812306910d361dc834c9fff0d1c3ad86669f971904242869a9f8f0efc7adc3eb082d3d4e09d90c094bb1c5c2f385eb087651b252ac52d099d292636d91369473156c260851094270fa420d4a0fa0aa1d42500c3bf0a7527f635a866693df0184a6e49e389e241f24d1c6132981263e8cb85d4929701948dd404f89b6013a4a1c35b254d24f6075806d03c64b2249cc09105c6038249ac51d084e11da499c0f5038605d2497c1d3221924a67e38f530b423f2a493d00d201216847ad438192c20e04359ca4914a9180e2f7935087032584800896114ba0dfc2e489f31ffe24a41c090b106fe25842ff8fff01b2035c015801b0d72119435b86f1126624bc2a48a2d1bcd0e064b08a5d06fe17244f985fd1ffe24a406c80d700e201bc1be871b06220e044e585ff0ac2273435986b70d721bc44ed89d70aba1cbc31589ef1c150e061c08fcd12c22974493837f0b9227cc2fe8fff12521da44d1837f12c2180c2ff86051ffe0f3406c80d701aa01cc037806d0056006c35b86b90de2119435e89331bea45c449785a1110e152480d8837131e1f3499549338892278c2ae8a38925f01cc037806d1bea168487949298bfa27cc06c80d700e601c403789fd138a17fc500892f12ae0df438d86b30d6e1ae450986f11252283a497c9c513fa036406b80730056006c35b86b9141e28b423286f1125311c42a4855d13c643ca493c927126a17244a149278b02249c4f985ca924f24bc4b08581127224a4493802b0036250c1bf85ff127a3ffc81989329287252c4b0493380e601c4037806d06fe24cca9848639112218a359c0d901ae00ac00d919108ca53cc2f286b3098e1bc2499c0d901ae111422489331286157435986f0925325847e68928a1ff0f3498d49298eea24a283dc35b23a529764b0876d14b93e2636a84d09eeb05c492b4f6f83d248b403c4e93892e43fa6f7c5f722f1297639a896114ab1dc45414a498eda2582521c575148525864b08a5c9487184c2e04a21a0c616848344a078e321c441be49d1862a1ec23ddc04125121eea4b0c9d112c2281c2e38a2092c32584039807100de01b46f78f6f093a3a4c7ba4a0793a225841bf807300e216842e48a070d661ae45248a5520f5281e50389d100e601c4015801b148611947c4501b80e601b40388e2f01b2031c015801b20ba156c35c907908ca1284838496186fe17f4039807100de54d4a9b89610e7241741be869d0d6e1ae438d83111492290c4e8901b0c56288439784710b364acaa9bd53506b6018c4e85535aa6a27ca52ac6a714a954d606c80c700e601bc036802b00361ae474989d10ab63e546fb84a11f1617242324e9381b2031c2ad89d10d6e292435c802b00363a4c23884650b862882a99c5a11b2d3d061dd8f40aa6337d41ad85a120e1)) (q (ReplayFast.packedGroup 6 0x4bc83f519ba80650124b9cfa112e516de2db85af0e3946269a38270a25f16fc38e5015a97e40520bfc5f302fd3d2e8978f4b09be3a32897c4e109b63a2a386c71f0e461c3481450f780ae04fa824c05f027d100e0e5915523e21fa40a4840302e93ffe09f8d2c9f0f016cabe4f1790b61434596c01508ed2b965968ae504262eba757c10d0315397e0b8919a82e703dc3ce87990f3e48143e587e923de49fc0b94e218936124c72f4d83804235ee01b8464936b18bc0b892fe922b04ec7104805900a360c4da478b8f160cf2402c805137635ec48a8eaf00322014018869d13c21aa453c824f0c6e1d0ca148f1387d652ca757c9151676023c71ac3b72311245640289bb0dc202349d0490192022452710c3c70bee06f270fc12d0379360e40286af0d6229aa4dac80513c21aac4ec49a98dbe360a4cfd1a70eed240648089b51352267c4bb8dcf84f2373a6e8c08d01223c4a6e7c093011a024404780991dc23a9425981711319360e2fa84572a2935ee3b5880493831db452349bb8ede1dac4dd4805900a034c01889c10b8e122253dc6e3225d1dde62487770031270634e94071af6360c4e08a7b0e860fac6664a7ba80e29ec06980d1150e1a7c5388b3b0de1360ea0392d29af7501c6bd92e09b0302642744d7b9af6330420e4d7b87820edc00c4d778c5e159c9fa42758d3a127487b416f8a3a09d20b6c16d02de4782660cd77198135e67578f16988b02340488c451af2372c14d8dd09af30a7414f8e209aef0f946bac307003135ce06880cf00320fea6b8c71526cd35b673d864d1d0d3586048808f07e250326aec69d20b9356e0cc81ea9a97164c2324cc19982415400c4cc18122023c6604ccd849e1a6c38c837899830edc1d84c498122023c1dc904891bb237495d8ea6988b373c70f82a11c6930ae2ba85ec973b1b7c7c34b998e221c547ff4b8da0e6030c2874b7f806e00d41964b438dbe199259fc225295d1b062b384b3294e232c36045ad8bea115c2d68fe8967b00d42bd8ecb25921792181c3c906052cee0488093088508ce370845d046529de16480e5016124b631e82211fd104661d5871c81fb044c39180fd066e04641c28389125a29dc59f8b3b17421c8c3908b3b173a1aac3918b3b171a2cf45cd4b3f8eae1c8c60f8f5b173129de49680fd02320e241c28b3f1ac203f408c8385125a2cfc53b876b175129de49680fd02320e1408b8b3f2b3a1d5c20b83e3125a0c1c1e680fd066e04641c28b3f05de044c3aa81bf2ab202540b5876b161e29dc5f54b3f82262cec547c76d0ed62ed2496c757083a03f408c8389070a0cdc0898d610eae1074390870f125a52d45478d4b049e360c6bd8d7f0dee48f4623492d8eda2e0a08cc0fd066e044c3aa87210eae1c7c39187530e4a24b408c841d189230ac08b8c45155206fc6088449167e01645a18db520b6119401b93811436117a5a1c7570e3e1074608854918a12cfe59f8d6c823303f419b81190e461c7c6668c6f19b655e459ec5491b7e09846bf411985de24b407e833702261d5438487570e3e045c08c825304be05a459e8b7f186606fcaac8417060e02540b590ed079a2c44a168bed14ef0aa453b9246967b044c12f816904c2094c3aa87210e161c243ab871f0e461c942dc85b50d362cf40df82b700b24e0401b8465168635dca418c8a96871c8438f8b43192634746914b438e3e48e464f84492b1e1dec72b4b3d8e3e560c5698ab315b61a8c6bb411981fa0cdc08b8119125a044c3aa8757198206e45bf8b43167933063ab871f19822cec7ad8c3299831c7c59e8bab21da330259ecd7f1ada2cf466081650b6a34cc6c08d31839201da660c1691ab609641ad8d78967b1c7c3128bb6925b044c59e892d167656925a1c11316762dfa496cb3d01fa0cdc4968b4302261d5439087570e3e1c8c6a58cc119da2dfc63b81bf089201646ae8d31093635d42058d7124d635ca6bac7210e4636749358d9e9abb1c2438781652a15352e384870f236205645a6c25502d12d0e6bd840b1ad92cf607e83830e3e1dd45db40fd81fa1c9438f945496771c2438791b102b209640b440fd81fa1d5c20e95a2951f1c2438791b102b22a3612e8168925b35d42058da081fb1dbc49680fd16862a343928b3b0e422cf41328b350d5e35da546c0e900da1d5c20b82df060e09941f78a8d011e03840b294d8951b1d5408987210eae1c940dc923b1a962a3c54693c91aed2d0e3928b4281fb24b4089872502d203f45a1c76d16b103f603787210e4a16e40ac815701fa2d0c16f8d5d2b2256849e58b4cab431c8439286af0d622db2ac8c7252b422d2cac88d76ab435644a41cd47290636faac8c7210e3e1aec18686ed01c1357639295a096871d5c38f8725082e2d0a496c1132b4a24b42da8168925b1c3c3ab8725125a105c7ef8b2904b205946ae492d81d201b439282df03c65644496861901c15646384870f2b2209648d8559181d201b4ac855a7855e48eaac8c3e50c325644a8b55a58e3e1c8c2e552598c4207240f74d319a62102c69c48c9a4b22322ac7c4a3094a12746da958f1b7136ee24d84a11b75568e392871f168556863b58b40a9b30364384870d1e6a5362ac8c753260200625a4cb5b0a922d226ddd5911b75520e24d8dba96d7520c5b586a516d9361e07981d3029135863b58c309abb) (q (ReplayFast.packedGroup 6 0x45548fe800d23910b8e1ab8e79080207141718e7d03e60b648af823c85c703ac1ab8e7908020f3410681410c9a3a1c12c825d1d02106c423846f0e320814a7e834b15c62ca414d82131cfe2e1417193650521211e1698357080208340e28299058247541398819102a206c902883110861fa48f7838b07ae3d340f4446f9d220d5c20081c500d657742378b8516fa1ab435788df071e20cc40d446f86ae10041e681c50282093c2378e7f119e0e4c1918e3106f6211c42487391062206c1c788df0d4a3474606446f80d60a6c8c88aef08de2bd2aeec20d26ca199c8ba84fd1cfe155c28a91908c9b0d5c73c8401079a0504aee94fd04ba10fc73c8401079a08347488669092a193460595df84b2106aaeec25908362df412e84951d21576e12c8e80858b0b140a655d985da4d24299803101c14c164028671260a3a22122c39902f5004e0e8806706c21f148fe9227245e004c12247c5801a003c3e255d78b623a3a6b6c1c5038e1a5673a82f986de3a120fac0890d2e3a2403586851d22033406480cb018a07d46e180eb2b923a3473c8e810a321bdc167829b2b6646f20fac1f5041a1a5c74486851d2219bc0668041093a01e471e878d0f1e1e5474592350d2a1fbc40e8e81059e0a6c13f821705f21af46b686f7085a3a3427584d08d2b03b474686950a32574e34b8e888d2b39e40768e8d0192010433780891a921a5c744921d0b2e574c16b8e850d1e1a548848e752bab1684ada510986de057c0849108aba7019447188691cea070c0e38e771d0a0dbc87655d183ea0b5496a55cf81da3a3428b85190a363a2c7448e8f086616f4a13558fa3a201e2407d5b51d0909f6167829b2a62203c13e539d8b2e1684ac7474185d23524019810d273a1c74a64874104a14e7601a803305d21a3c12885390ece4e72ae6d123223a3a24337868508fa572e24e8e90a287146c8a155c980da03a407055c786a20dbc8f78e748f9b0d441c983f11d0a10041ed453f8f9a3a3c73c81c91d0647a4954835100ca14fc742836f1cfa49d43c987970fd22214ae38869001e08f2ae3c1c9019a032406392a31d1a1884ad8d2db11c114fe0e48843255205441a8806501921004ad895c31d0203b474686210a7e07baad8c0870176000c73b83d71ede0e4c955c19503151f369558e831cf2125c24d84711d0e3a3407687cd2b8e3a2a955ce8f25520194955849b1d1a3a0c0768e792b923a040e48e8b011649dcae182d12b623a12955d2ab1d055726955849709363a1c74695c789d6154a955c159255239e40e488a7019a032406393692b8a3a3407692a31d0239f420592ab180957160e493678c42183295ed28b09364af28b1c0ed1d1a39e406680c91d0e4884a9584a10f1a1e5c4278885240e152c2e686210c3a3a3a3e6c075019a03246a48e8101de1f3474485b92a92122401a843502be458c9b1836d05a239f23e6c07501de3a042058065011614742138df92b823a1c7488f790f1a1e4c42b87e908fe11e42cb95c31d0a1f348768e7726ce070c747862303dd570e0e382d310d13de6740807501de4adc93980071cf64b4c7bc82571cf9570624e8479257b4af493a55bf81120b5c8fe55bba54e39fa954c1651b86030428a815906a24aa474685190a2e3a247458ec121823a1c33786972a5656ec73e52a982ca370c060851502b205546a493631d1256dc290851d1d1e3a2c954861d1cfa1cfc2ee836d05d61c7436895bd8d1e553a9b1c3511a923b04aa484891d0e19bc3a182bf00860db49b18e7ca55302fc06083512b6e3a1473c8e8308020f7c423922b245e4aa2addd1d104851f361b78e7d02b2055403781650ece39e46e18e8f0f9a148428f8e892b73453c74547cd9d1e072429492a306a256e43e68e8aa5470b4416a8e81254639faadcc08b039201a493b87ad0f1a471c95447cd8a520bb41a8809301c203b474082d11bc219bc51386f11cfe1af44f487ccab6f1484adac7671d1d4abe957823cab5b10cc89a51d9a43e476201dc0711a9249cc95b8e7b007607e40218039243e3a1aacec06b0a2e022cace95a31d1e099474095792b6656b48fe559d80d6145c04582651d0255e4ace91fd2b670714ac855b186de39f2aced215126a56b4ace8e8eab5b56b4ad7c2631cf556b691795aca40743a4337868b240556b612e8e831cfa54bcad5c7671d09568e04584991d22099474095791cf2146403595a2aaf30b44abc55a985a2146403585350a5e3a3c745808b1cf2568e0e4862110d21f8c74195a1881607baacec5a12b23059473a558f82be39d29fccf3527f1529e29094a71d1d560e009823caaf3097473e55598dee1542a85c15506f54ca60449328a5a701846a481c10392071c0e281c31d1e3a1473a8e770a4e16d4037808f020e187487687650bbe0dac0ff92d291df3edc3f492e903d239d40ca8de106aa3a144778089010e39fc73b810724dd23be43488ef0f1a001c95b4de1848623b48f480031bc153661318dc2a94f147428c8e8b1d1a024c49e542d9cee070c73c54059d1e4f2e0e48e7882ef000c0078176a55f47a495753c9a4ea370a9d0c40b1cf14d9e0ef8d49092e126c24e8e871d1a3a442da85270fa2187400f80350212042c3b2871d0cb2118c2758ecaa62716d474752d3a43e00e295dcfe5248d49fe1d183c922ed47863409312a363) (ReplayFast.packedGroup 6 0x145c24f90e92b6619bc12480e9253a572494f8e7d059a4ca473f42499d1a3a0437b8c5e802707041248e7d102e3a340098e7905c63a3c0f081e303ba39d47428e7723ba0b641b0808723fe14f440d42e3902e3a3473c86210a36092473e806903820b8c73a81df03b23a1473b82d9010e1eac3f4928e85c7205c746851b1cf20b8c74482491cfa03743e381db1d0a0b641b08de30cde123c83985971d16022c86c47c79d06092473e894b1b863d341688e8104be39ec0f98e77102e3a3473c86210a360b8c74481c101ba0d6c3d087c70f92471c42682410cde123c83985971d16173c3044f4d9cee021c8ee88171d1a146c1248e7d038249ec8ff494b8026205c74682e31d12037425084a51d0e3a44341913a8027205c74680130a2e3a2c28d8e8f05c655b4744481b9e9a46ea009c8171d1a252c73c881b1b86004c74281df1cea078c747862103b6477473b82491cfa3a0c1ad87a123761f1c20591c71d02097cacf8e7a8027205c746894b002639e41248e7d00d2070416c87ab0fd2378c73a81e11d1e1884947cf4d03dd378e1248e7d0026070416c92d080270b8c74482491cfa0374045808701763a2c73b843303b2076c73a8e850026165c244481b9cf2205c74681c110363a3c31092750f261e5c3f488852b6131563b988e0929719bc73c82e31d12205c74682491cfa0374245848f20e610ac21a85971d16142c045922102ae39d49508e8503b6078c73b85ed1d1e173c62a42e3902e3a341718e751cf214640ec8e77010e07041248e7d00d2077c74282d910d221f40f08e8f0c42378c6e1849b0a9613643d5885301ba182c2e685cf1d16252c76b80431d0d378e17195908c9b124c77342e3902e3a3428c82491cfa070417185a11d1e078c0ee8e851cee477416c8361010e47fa171c8171d1a14641718e8503b639dc6f182491cfa0b4474082e31d0a205c7468e790a32365c6e182491cfa097c73d8e8306b61932171c8171d1a39e428c8d971b86092473e82d9002619c474882631cf60b8c74151d58a424754744527b86b63a0a8eac51f1d1610cc9a44e3184120a5a57ace87108f13ac2ab481b849239f40e081e103c639d49498e848d17128c24e8e871d121a5c89e42498d163a0412c8dc304923a0cace8e311d0a3a3c3c987e91cf2100492c8e8d102f0374064855a8d171a2c7414249849247ec42381c103be076c9978e7523ba3a240a48af51da51a2e9d0824923f60704345881b0fd239e40f7881723aa3a2240bce7901ba03249978e85102e3a3c31092a4902f07840ee8e7523ba205a8eac8470d2e037406d8251006e122a345c2ef108e47549478e8926ba39ec138868b223a39fc167927aa6bb07e4769528fa3aa370c718922b00ca09248fd88470382036c9978e8505a60bdc9478257268e3a44337959d1d1e14848fe80112b814a3e17788471cf609c414d8e7f0d0a44728eac24923f6211c06d82551cf239ec9478e7f0402448c744806b265e3a148ea829905221b54745808b0a3a570a997c1c103be076c0f18e7523ba4cbc7474249908e1e3440a8e311b86096412a8e791d063a0473d8249223a39fc947c2cf053647aa124c25d1d2209647408e831cf2102c06d866f04921a5c744935d11be0bfc8bc8e85053239fc0ef81db03c60a4436a8e751cee3a3c35e8e8b0b424a3a9aec0dd01921bdc952c55b1d1938c67188e9104ae4a92718c84701b649d4939849d1cf63a2434b9346908f211c5be81551ce90f5e1ff82d32a620f5c14c829b2bb9211e12783510382096412a81551cf23a0c73d8e75108e1f1c8f7814d1cee165c0ed92551d0a0b8c74448479d0239ec1a8884b103a0fe474288471c624d74aeece7f0726233aaedc1dd0ed156760f093f996fa39d296cce8f2ada3a2a956c5a108f94a969398e7aa2bf0d5c7414f4d88023a0a5bec14102d12ca67608e8695eb080473f81f91cf600bc0148af50d2e07d49fc8e8895eb165c01b848d2baa3a22577c1df02bd2b8e40280ed0a524a7249cc2531cf51bce28c8041094a01e43cb88850a6a3a3c37992ac906b14dc12e825b04ae1a146e18e831d0239ec02088351d12126c03c878d0f261e5491a884310ae47ec3f4881d127214d473c8e8f0392102c95249399d020bac37886bd04fe39fc88e8a2706a23a2c49a89391cea0dbc74283ff05a60f6417b83930532233a49cc0710b4247bc7478e7703ba03bc49c483580821a1429b8533227620d474386bd094201e43c69235109e09fc73f8a271d163d2c49ec517084612da41ac2eb0a661bc2326ce7900da20d433786711d225674745893d01d23a04168840b043219343fd493d8a5e024c17680e103b639dc9778a271cfd20d60f98e79038a01b412087fb22aa19340a691c9081616848ee8e811d1e023c0748f3488df0b8c7428e79038a03ac2378e7d106a1fec8aa814d0b424514747483583e6086412082d10ce23a04300c2651d2111be73c81c505d2096412e8e811d22102c402893d1d1e16840a687c7106a1802171c2e31d1a0f6e0358e79038a14642378e7d06ae10043268ae30f8e481442588350fce56fc1c581e907b6021c3d582d32bb50f6e0d187d7106e3cc41ed4ae39cf20714035814d2392168400691dd1d1e1eac04781dd05a63a0407492d88c9b39e40e287e90c4a07ba237c35703e60b6411e87fb245e)))) (q (q (ReplayFast.packedGroup 6 0x3a241af87fd25a909162e684d71d1507d6083942c834b09140d28e8503ea39f403481071cee021c0858109018203c401a80331a921d8c3b3871d1d1e073c1ee8e8b0a3e173c3d587af23e2214c4378ea70c1e0e4c2cb83e1052e39fc994866f0de10f8635e863f097612342138e8887bb1b447be43638a663a22122c2451d1a07d473e851500d2041c73b8087018214d42978e8f1d16073c2e787ab10a64a1a122c0cd034a3a1401687a4834b07d473e8069020e39dc0438109018203c401983cd039a1a648f881a50a2a14cc29a852f0f5e3a247478e8b10de173c753842707321a4425d41a58d3247c40838e77079a07d473e810b021200cc6a481a50cde1df4744835f048a39fa1afc1cd018203c401a81f707324ca490c817b0a3a1fdc2e68e8b2436135c35e8284848b1b9c23741a58d3247c40838e77039a0f340fa8e7d02160424078803500661d042df81a51d163d94237914d1cfe173412241a5806a16fc0838e77018207340fa8e7d00d2042408587410d3221248f883cd01e200cc6a48f5908de39fc3b0839905720f8438e817b07ba0d8c1af86290ba223143ec840903493d660348d490d7a1d8438e86d31eb116fe0838e77010e03040e681f51cfa01a401a810902161d043d7886f0d3247c41e680f100663524747912f1d16173c75383991cfe11bc36986bd0e3a12ec2138e890b7e1232897ce771eca3df626b84d10be2179a7b2c0690d7a1b547acd4951cfd1d066a487411d1e148428f8e891d163cae2468f7d225d1d066a485bd1d123cac28e8e8a8b7b16f42464699806a042408581071cee073404380c103ea39f403487ab0a2a1d0474787fb079a00cc6a486991d1214747458f2b0cde486473f86d508dd3cae3788f0f8da238f63b0871c8d33352434c47419a92148474486998efa14e2348c6bd1cfe11be14b8f59052107d60a881f486171a4434c871c83eb35240858109006612e412840c1859a07d4019830b01821b9c12843719d1a03ac6e1849d24e9030619383510e823a240fa86bd0616030405e80f1006a007c013802d0066352446e8e81059e0b4c73f8e850da61b541b783710e3a3a2c73a8e83223e043c2138e771c7a370c12e82551cf64d94ae387c110d611bc23284b724423a3271ed1c923a64554020879315c739ec93a82572b952376009825304b2096c73d8dc31d2208145718e8c8e830c2c46e83271c7a3a141b780350d2e12342bc8741022138f619381f5061600d46a482d71cfe1a5c36994c9091924e61d48e76925f009c01680eb2599237618580331da50e8e49c814e83eb0c2c16680f1006607d429485330a6a14bc7468e891d1e3a2c1d1825106a21a3c46e8e750b4224bc49cd15712692376019830b059a0e8c1288d49020e042c1ba836f1d0a5384795468f8936568c6e143a38dda07d618582cd004e00b4019801301c20e8c14b8e7f059e3a0437881f512710e8e01682cd004e0c2c01a801f1a920ca41d186f109731a3ca7b43a3806a00b4013801f06520e4c18582cd01e200cc085857d021e39d426b8e771d160e8c33786971d120ed446e95b4876b3d648ba83b4874709441f88f6528190c2e16680f1006a007c013802d002639f416c82d105aa3a147408e7f22863a348dd95c91cf2370c185839306520ea41d18e7709724d5473d87670de2010474787630c4238f42be84d71d1649cca7d8ea69c7b19bc0608d490e3a1df48f08e891d22126c71e8f0f1d16136437e44b99cfa0b6474295b51cfa0b5473f86d51d161af416c8e8506160ea473b83932376009c73c91431d1a030405e80f10c42173c75387d510de213425d84b90c12109c91085971d823a22185ce7d05a23a04009802d059a46ecae48dc305b23a140138e7901c2450c74682d51cfe030401a80331a920a5c8bb86d306160fec19394c90ece43643738e8f0216123473a95331d1146ee73e852f1d1614d4747802722863a3416a8e7f05b23a1406080bd059a03c401986e9052e0e4c1d48e770b9e3a9c3ea884d0c16188473c5143802614a495150d98ec61b4c38e4f7d8a5e1b449414f4d8392450a7a5d1e90f1a49ca6f1c1c51cf11a2e73c8e8100ea03bc74181c506a2004c205920f10961f346f191c922aa1e4c93a92730d1639ec751c2571d21378e0e280f1000a47749558076840b010403a801304b63a4440284a51bc601e494e878d0f260c2442188a70fd24fe47418e791a92081474281c70802496474787611d460d443e683df119e3cae16b8e7e9d470bac3e880330212042c7be8250840b0bac0098d4906de1d9c74787630a360724310860d0b2e4424102868f04a1378e29986f31d11350612d8e90929739fc742878d23d2206e6a08e828c0314cc00982e12b92201430047c9900a3a42027c2d1038a07cc96a87f70ff6471c4288853009e3a3c28d8ea30c424ca40458e7f1d161b548a791670b2e1734304404f8a6616c4874956d1e8e12243418e8b1d0e107c0278e908f8f0b8491f417982f2096c73e417984ca370c337851900d6004c29a82e10de21d9c35e8e850a7a4a7c0708e7f011e07dc0bc8e768a7b0b640378e7503a24ba4741450d81120a6c8de42e38a1a11da124cf2b04923a448b082651d0210cc745808b1d1a145c73c95b3240656ba124cf2b08663a2c2158e87006214c473c806d00264584746850b1e96) (q (ReplayFast.packedGroup 6 0x237c17f8e7f1d0a0a641009123217a571c73b42199cf218841248e8e80a7013c73e8e7902ca39d40e28e830816095473d800d1d22201403683db1d0a014c3108e8f01023cd2029c4990a3207bc3f69558809f5644168800d1d2239e40e2804f1d12146424c9552809f39e40e282d100d2003474886f7009e014c3d6881d05f20bf2029c5170a364b62027c08b1d1614ac2198e79001a3a44402806d000e35248a7907322b216bc3378053009e39ea006ce7902ca39d403381c50b3e3a34132825d04c63a0473e8e7b1d0655e4205835b04321fec91791c722aa1fa440c91c92b420bf400685410f59167e34e83708a1b14bc17095c8872b3a24ad48e7c85f3102c74141f18a5e3a2c29a8e8f0d1e109c04581f100d614540038013047207e41008e7b1cfe0b3c14d93cb0a1a1eb48fe8af30dee499c90a827f08ee11e435f939d0b3e16642d08e6b1cea0e5417c45bf83a6075434a45bd8a6612e412d87c88973004c102929c88df1f44747420581da3a3412982051cf509f60f8827d1cfd102631c866a87c3289c0458e8a87af1a0c89d93490de21aec21b86d90cd50dc674181f51d023a4429482c5018a031c06580eb1cf2370c1b88e7d07c239fc1eb84090392071c407440985a2102c2048e87008636cc95b440985a20d4411f8e7b03f60194205800700c2537401c8e8b0856022c744851d237e1eb414c884b0f9a0a3a1ebce811d0639e46e18e7d07ae39d416880650816001c00987d102be3a3c2cb85b90b8e47540e48e8911de4da433784970d763a1c330826687c307d47408e831d220b1473c80eb1b8614a41b88e7d07ae39d416880650816001c009808907c20d443e8815f1d1e171c8ea81c9232247d44778e7b008619bc74386610d750f860fa8e8108164a9c47487fb10661dac1c743d786b6234a1b8ce811cf2102c065868504ae1bc473d86bd24e6496c3c6911d10860d446b6868b07ae1a521afc42b26910b16294855a83eb14a40d2c0ed0ab505ee032911d268e39fc73d808905ae47da0a7c1c924ed030620281ee804f03b43e340079a9200d40a78e89004e39dc086810f000e1454290851d1d1e3a2c2f08f0f09ad001e0bd81f5000e069473a80c101e24ccc73c417b800e0b1473e81a51cea030407882ed05ce3a1473f81d106c24afa003c1a51cea378c0038e8502f656d2003c14f1d12069473a82c51cfa019c060836106be07d48fe922b245e0dc433884711d224d4c00394d91cf50dc606082c511da39f21afc35f01120b9c73f435f858a39f40d28e7500ce03048fe922f05ce56ea162c2eb004e39dc087810d034a39d406080f10066352473c81c5097207d4128835123fd09363378fa683eb009c73b8035006602240458e7f03ea3a2a122c6d52a9505ee0138e77006a00cc0bd8089011639fc74582e703eb14bc36a82970312135a0bdc1a51cea03040e9814f1d121684078885a802f3bdc00b847e804f05ec1228e7d034a39d40e58087029e3a2406080f1004e00b400982e103ea03840768e8d0a3242ec8ff82c51d1d07d60d28e750396021c0a78e8900ce030428a852f0a6a14a43d78e8b1d1e3a3443084270b421a3c23b417b834a39d41228e7d24f63a040bd82451cfa053c74481a51cea07d4742824d294e370c4698e78849b3a040fa8e85034a39d40e58087029e3a2406080f12baa489a0fac17b048a39f4126814f1d12069473a8027005a004c28a851901c23a340758dc31cd239e20bdc2451cfa069473a81cb029e3a2406080f1006a037c17682e71d0a39fc1b0839903ea09340bd851d0b9a3a2c37584d68617149c30e4245810e069473a81cb0182019c122830b0f564554078803305d609441a891c88617053c74481a51cea009c01680330026145429085191d1e3a3417592cb04a20384075868b1b8509161858e8d048a0ba40d28e750396021c0a78e8900ce0304013802d00261a142948e9101c20dc43c695b710d10c2e122866f034a39d40e58087029e3a2403380c10a321ebc43086851d22126495695b4849b069473a8087039603c406091fe848b3a140a78e89034a39d4013802d00260bac12285150a32038474680eb16f909160d28e750396021c03380c101e21eac8aa82452391053e126835f034a39d493d814e858b0d84ad5424d806a122c0d28e75018203c428a85310a563a3c74581d30116216c01a85970919053e0a785311d1e069473a851503a603c4060852b1d16022c8ff414f834a39d406080350026122424585970cde0c2c746814f1b8624bc73c81c5049a0b1473e414f806a12242cb848b034a39d407885b11d1e074c0a791550cde03047db835f8d2e39f2185c0350912575c01a848b0cde12242bc8597034a39d406080f11a92074c28d9227010e1f1473b8e7d021a0c2a003c079000e08f20bbc17711d909160d2915f1ce907d63e7922f03ee0d8411e41a5818203c401a8d49020e04240858e77010e06940fa82ed05ce0bac7428e7f1cfa0e64034835f048a3a242de8e8f1e563a2c753851f23c909160d282eb1cfa0bb474282e71cfe091440d428586aa3a0a122c1a505d639f403481071cee0bb474282e71cfe0e640fb81f501be021c06080f1006a1fdc917921b23ce47f4142817b0a3a1af4122435f834a0bac73e82e71cfe07dc1768e8501be041c73b810b021203046a4866f0efa) (ReplayFast.packedGroup 6 0x1e347bc8e7880db013c74480070026057c014800d1b8603b4746849b00da3a1493a878d0ece14fa036c04f1d12001c009815f25520d440068dc311ba39f416c823f1cf601ec338806c80f700a40068dc305b239e40e380ed1d1a126c0bb406d84c23a42027c007002600346e1815f255200a40668ec1009e03bc8b195b8809f001c009815f00520334063800d1b86352407693631d0244d4aa492a305a619043a1804f1cf900a603d8e89005201b4298940480db01ec744806d1cfa00a40fb8e7503a23a14009807323be39fc0bc878d23d2250c74141f783ee01ec744807300da39f4003801302be0d440bc878d23d24a9c73f809126e905e60fb81791d1a01ec744800d1b8654ac59441f7805201ec74481f71cea074caeb41f780f602fe2dc8e88805300a473f809100f63a24039801326ea01ec1b1402982f23a3405f807b1d1200a40368e7d05a200346e1806501124ca48fe866f245654ac98a8e8682f302fc03d8e8900e600a40368e7d05a200346e18065002614941b8880501c20b9c73f808902f247f4994922b0cde389c89e8e8682f301ec74480730a4a004c1b8880501c20bb40bc8e84817f07c403d8e89000e004c95491c480f7001c009807b017e07c40fb85972552057a03dc0070026086403d8351050a39d40af85b528090a166f1821880fb148c423407b80da39f403e8e8d042a00346e1802905a2086403d84971d0e08fc73d92d31cf108660368e7d00fa3a3410a802905a200346e18007002607c40fb859702be0d446f041f783e201bc10c851d0a423a2c0fb8e8e843301f4746802900da39f41688017042b19c41b841f780fa3a34293800d1b86004c90481f7092e2bd20fbc07d1d1a01b473e800d1b860dc417386711cfe48643ff91e910c21e3494c847a83e339d40068b7c80fb11a4014806d1cfa0b440068dc300260e5424d851900f619bc0f88e7f01220b9c070806f1cea378c1f0807c83e301b40148469072a07c474282ed03ee085473a8791011e50b210ac1d32b6907de0368e7d011214640068dc3093600a4168807d80ca01f20f8c06d1cfa07dc0068dc3093600a40368e7d05a24abc03682851cf901b6175806c82f3071c73c406d80da3a3403883710026201491f406d80e200a40068dc300ca004c41a8e91100a1bdc25280e10a2a01b42998e8903e214d429782511d1e3a2c1a885bf011605e473a836f1d063aec74241798b420e8c49a800510c21e5c124406d9d22574c337800d1b861294297806c80533a04014807302f20864748801304c2096c73d8e7d042a1e348f495d11cfe14cc94f4215801a49cc6e14029805208542ad40299d1205e474680291d16003495e8dc284ab126c93a40299d123a3428c800d1b86126c10a81790026024c94e8e7d00520954a788e7e84ab05e40068dc300260b6c94f830f00de0aac73a8e831cf60d6c12a4029842a004c049929d1cfa3a240bc800d1b860b84070802905f239fc36a829707ca14f474242f98a3200346e1849b29e10856744817904323a44130825b1cf6085473e4249893601e210ac00d1b860104003801306e214d47468e8f243a126c9ce835104a905e610c8e91001a370c0038013049239f41308e831cf601041ed82f91d1219d433984bb06e210a47468299093614640bc82ff00f23a3c3c6878f10ae47a442787ef2a5e085474283310a1a14bc745808b084e24d43dd85990b424e743d9870706a223043c192a709711436170866f0026352437886bd0dba4b9c3af82ad1cfd0be617c91391d190be6299800d1b86086474882611cf601041248e7d1d0619bc009913b1d0e128403c878d23d254bc74282df05f10f6e337801307b60c1425d8e890a660be225dc21906e23a341fe800d1b863a441308e7b0082126c0bc80791d1e1e4c3f492591cf10f6e3ae8759001a370c10c8e9104c239ec0208e83049239f41ed80df0a2a0dc4746830f05320b2413985331d1219d4339849b02f201e417f8e8f0a5e1e343c78e8b10ae213c3f7808b084e24d410a87bb0b32168419887b30e0e23043c184b9a946173c25d43db8ab63a343ae8759001a370c10c8e9104c239ec02082491cfa19bc00983db1d1201cc89d929f1d0e0b24250830f00f20b7c4a543db8ab63a343ae8759001a370c10c8e9104c239ec020866f0026126c0bc80791d1e10a43c682c910ae4a7c513806f1d1639d42d0893485ff07cc0208079042e1fcc3ca42f980e60384018848a8493350410cc00d1b86004c40282191cfa01c425c82531cf60be4744802704910be600685bd1b85086610c8805002619c474482e12605086610c800d00de05a212ad59f0082563a124c6f31d19090624e807a843320140068dc30026009c1708e8d01c21294299852f1d1201b6745928b10c21e5c00693c8809f4424742400d809e3a0412f8e7b04b239f40f980e9001a3a444028e7900da001c00982192b92145412480bd22860b647468e850c02143429a93051d123a2c7478499084e188423c885d10be214c8e3824106a24e743064249801a3a444028013009e3a0410c95c90a2a096473e8e7900da009c30085351d1a3a2474784990ce207248584219809e0b84740404f809e3a34029c0eb0589013e73c804f1cfa3a0c20581651cea071410c80531d1108660068e910dee39e410c81ef0fce1fac902881d22f2))) (q (ReplayFast.packedGroup 6 0x35326f1c08104cd37861e483c115521dcc56e48998ace17fc44c4dc382e246b4311945e9b6707740c74d97878235ee2e393b89adb1dcc5fa4d63812a14426adc035004604fa088c15b0221352e0b88563131f263c9a8422780c249b210dc21b044e00e217bc2f72a8607ba6a4d16f20913506820919c879f0f3c9a84d1d9d5e46140c54cd78d7255a2599cbe7153a045c5994ccfa4ae2bd216bc2d905ae414a1b2c365067932362ba861326b61cf43b493cd03b63aba4f2c9e50b6a23d48444c518aea184c819873d11de23d42e089e5182b1b9c9e74b7d8e2a1c3c38d8e3096931db43b58ce6967b04245774b318e2a1c6c594c2092a952bd633985ea95e704340c84ae38ee232e2533c5c5284d297606e80df01a60ca4a5f83fa9437049409980388c8705443214a0f8386356a41ac7a51069278e24c8e2093bf130c59e49af8112555a4a5c51d235124f626d893c8c9b146432642158dc608524a1c5f5182924e66678cd6926700f403c492f8a46278a47cc197126523be2f78f7091db1b646b148e9810a4a220c9c1d90325237635c8a0e91a7039cac348ab8d5a413a0c3c617030d13ce27994da84fb178413e486f80ba4692430c5c520b5217e0e5954090bb21843cb92b6900f48149179583100d212e02d842d09ea118a424c71326c1211e53390d086eb18ac9e8869f275a0dd241ac1390dc63aaa40ec71b0e2650dc2ef89de90370edca92480f87861bca3f9c7f32729200e123837c8fff092c12786f0876b4e9c1da47fd8e7e506c19183f127511fee12783768fef1b8c7b44395843e0e523f9d2f711191fbe31586a30ced1fb637083c1060e4f6a3f5c1170b151f566bd82368f9f194447c87c6870f1f3c5a08b75070e2cc23e7c7cf17120e245e147cf87060e1462847cd82120cb23e4c05f1a950afe5bf82be8f8f0c5419e47c58d7241723ddc2670f670ba412847ad8ee22c023d4c05102d10b6e1f582da8f4b1b6c75544098db210223cac6130be228123c8c6130f0715d47da4741842622dc41095990ca11c1e4d78c6d088e328a379c30d08391afe28c8d968d4307140f546998c561cbc3834695862a4c9a348c3bf082d1a3e35088028d171cbc44988ab221d19d603994cc8ce7062c0c881dd0bc919c672d84dd1cb119063648f8c8c7f025414e90348c1f00f402380491c49183615f84888c0300cc01b9441173a11922e8c05f0c0d16fe35b905c8353045c0d445bd80b6181a2cfc5130be2135c28545998e761da229fd3210ed114f628f920a8a57092428c90ae82df022c0b7450d84f25142082c105276512eeaef837687cf092c1f394b289731b0c97e839c88fb1b749e0447b82020632237c057016111a615f848c87ff4bac1ff445996922d621f0c6d7059214bc76f4029805234741f086af0d52346a1f0cd1d07c2348a1ffd42b16d10f863258d1d28490f7e01b83db85ce0a3a1ecc049033247e40ba43a3a2f619421cacf770cd10dd6225864e86e311649a04363877e0d3a1a6c31b066704c41a54331879206e217fd0c521220e647ec42f9878a089429d42db877e0c6c50092430829057630d815c8557024c03882eb27c10a161db841684fb0774a4c425584b6106a126c7212105090e82e93f704b61052120c2d5265108fe0769144847b0c54109957504f229440cd833c8433045c820858a842b17c4102c7252a3908061e38f6083ef4d9452e41f1a90e05a20e8c6af0ca905ee288817981ce02ba0bbc3bd0e460cca05fc6e3143502e6370822913f901ee7aa81991d2d01b60ce9200809f0f0c20c403b86aa0f7a004c51b09ba173c0ba87d523e221bc3cf84b500120272014cc8d247a48e464f401780b65372009c4f52529001e00381f0801b0c741a64007800e013c73e806d001a0b641f88e84801b013c73e801723d2001c1a892a71cfe01b401d8745002639e40068dc300ca08f4007886926de070c49c40138052573c009406d809e39f400b91e9000e0d449538e7f114e00a40098e7901da3a3401d8597001a370c9268e7b047e4d4cae780bd1d0a1d9c9b38e8e800f001c0278e7c800f00ec05f801710ae00a40098e7901da3a3401d8597001a370c003849b0a3224d423e8e8b0cde289c73f82d526d20724237404f805200346e182050025005e3c68029002603b4746803b001a370c2dc82551d11004e01d80bf002e1e3474080131cfa0b44006803b0b2e00a42da8e8f017201ea00bce81002639f401d859726260b4429093cb001a370c0328017042a3a3424d87a900060922009c03b017e00346e180130f1a49cc571401390ae00ec0ac8e810b2e00346e1804f1d1e148400982cf2b9a39fa009c00d1b863a0491a80290196004c0368e8500f619bc8c48257223a094413e8e7a80f7148442b800d1b86019423f8011279621a2036c52110ae00a4065800d1b8601940ea8869049a05ea027c0070fa100ee01480c7018a00346e18007002635240af83512552013c744806d1d0201ec73e836f06ea0db47428e8305a60ffc01d878d0f261e544218833103a0e3c17b82fd02ee39ec0fc91d91d0e37e43528ea282ef0a641ff82d306a200a4065829b1cfe0804147839307b101ee036804f1d1200a4006807b01730854077407b80da3a04168800d1b86013c74480070026057c9548351005237e41218de104823a1c8f480b91d22) (q (ReplayFast.packedGroup 6 0x11f43af927f137b2a843b98ab0933f117c4cf87670dce26de01486bb1b7a35ac6e08db70b9e31ec60c8c62933f0a2c8ad875f24fe37843b78aa09333117474c8594931f02dc48b80570b29262605b891700b210224b7c2e101ca0c3a4b5c3bd2099259e109930692c331bc61b8c9292b7325c2718c5a8f4f006c3d349578246254e00d941e8fe717c440046fb803608745c086450d911ace7a785e48ce30fac971439580360e5230fc01b26f63e64144857c8c0b0ea40c74127803604dc09345a78ce237521bfc49720e90806317939881b3010499240c788421132038c3c3083901be09d82010e36556a031ce131c961884724401b80c6006c06c80c700e201bc4b0876d0ee2156c541837f1f9a188c30f896f1ec60d6c7fe4591892e408a2acc27915ed12ae224862b0fe50aa604c82a880c7018c89644838bf61d7a236c5ef20790f5628c847687031b84ab840d7911a1a7c31592f680e707240f5401b87aa1dbc00d89bc805704ec1e3955b0e360d2200dc3d50036266439c806f00e22124015877313b900ae1c08062803727cc35c86b701ae25ac4a9896701b2031c039802b0036171c2e4895b08ca255c2ad8de72005035e4f986b70d72035c23685c70b9228b2236c77307a9035e06c80d7018e00ac00d89db13ba275c2e385c9139611944e2896106fe156c2ff8375139a40144e1438180e601bc1c0947106fd0f564db877112c10e7e315869f0c9d08f645a88bf106e204c414823c828b1c741d5953c812f424c1b1899f0642172404b8b810d66258204bc097028a09de3b58edf0d5e075e3b68c88828b025c1df85c921261c6c4a183631cee3e34015820d028a079413b86ad1972111c0eb42778b8a172472f8c7683cb322c3568d1883af17242a18b2715ba0264274887b10260aa4177841c828b156473b85c906c6424c38d89431f1a025c01585c5041a0efc8d3899f1776343465b8ced1646324c56b85910a8602640a284e910e221ec8c988131eea0a9c6808279082e17bc69086f31d0639e4a8b414595ae10fc24a85950bde34042b38f750bfe227c51b88970b4d025e73b83630456424c38d89431f1a02dc20f85c50b9208341908311077e469c2ac919f09061bec1cf8bbb14da29bc6868cb719da2c8c6498ad70132001c0a2843f0b2a17bc0c88d010ace05c42ff85a9012e3aa20a2c0990a8613a443a887b10ca204c25584a705520a9c01f90f108da0b3c13b922b1cd205b430283d503ca05140eb439fa1261c6c4a183631cee3e342e485c5041a0efc8d3898f073e2b1c5888c7719522624674498f95d22edc5cb8a9913122e4a1cfc5591cee17241b190930e36250c7c6802b041a0efc4cf8e5f0622105c37983cd1d06545c5f1839f19562b2c58b8cfd1313111c04c854313090e7e1cf81710d332624569439f8ace0e7c4c788410bfe1a643768d129cbf17242ac90930622267c1df8c8b1566105c37983cd1d06545c5f18c810bfe35362b38e5e97c7185430146fb8df6164432888bd10f22f8c5c9873318ed2f8e6a68733158e2c446548be319d135365748bb7172e2a645f1c0990a86111c274459197761ccc67644838b8a0efc8d384830eda50ea241c02b077e267c24186f30a5e5462241d0930e3600ac38c899f077e2f8c6a68591087a120c733c6f32a313536849871b128639dc3918be3077e1d7c37386e497c7424c38d87190b8a2f8c2c88bfba4aa10f25f1d19f21261c6c73b89431f1a171419083110ce617ac3b5876d1a1632246888cfb169232c42b38d4c93c7278c7388e93220d2df61df841c933f0efc09a899e95db1b5c173953c953f0b945be49898ee22b722acd0930b920c8438d813506c6467c2ac85952ab64d042f781911cee08b411580b713122fec5ef8be3153e2bb422380991d5a001a4f1d28513c6399a2acc1351cee15624c9c77117fd26263b68f888ab304d41b180611f12467c2ac909306423de44c98f970072402c4c44f978b92467c22a876d17f5264e09a836300c210fc7c4919f0ab2424c2e4820d06421c6c7bc876d15da264c01c8bdf12863e345f18a9f0a8602647b289849f1b0efc09a91a70bee17143d4c1b9037e43b43d44f89a33e17247becbf70ed62fd27bcc31f21253dc636f84570bea3fe2793cf71033606647934f71800e065c7614f6597fe1ab45ef4c8f991e34849e18d2a9ec31d5c20e4f5985363b12795c46508c21b7c9674f178ed6325a788cc39188617fc61843658fd6045c1b24f0f9e1e303c3b58c109e1f1dbc3b98c9e9def3c0488184df21e50b8e78b801105c53ac6042808b1d613bce80c8ef303323f5a4ddc9bb25c13b7e3b68d0a9d77145c26e854b24a2027a475c8af11d62872755d11f0b293a9ea3c950e9843159c6104e9b8ed62f82364c71d0afb15f42bd80388c831b243208e9b09c23e5a751d359209219aa748caa70ee22a92747c5051ca537aeab18dff038a37aa746c3bb051a498a745c8cf23860de2744c52f1f113a1e04893769d0b021c9094e8383b60e9c7574e81a3561d3273fc72325f539f609081b49cf70dbc3d94e7981a6132c79a85e89ceb39d40da4af3836a06fc2f994de81ab3abc57980d50be2277ca614e77878a08941a74e759e22064a734c089059e47f2713c3e5009d388628793450a11284608b8561089628426a6cd4d0c56472a6a6c6a30c56) (ReplayFast.packedGroup 6 0xcfc38193f085b70f349234147945a1fec1cd814705b631fc5ee8c910ac61eb458185c7118a31d44f98c89172217fc399869d12ca2d3c6578c9b136e2ac40b88d4b022e16a41ab8d40936f0f0c2fc8a4892cb2f7463f83bf082e0f341f78d4b137a2ac23d6c71f078229ec5588c890b8e31d420b85ff079a0fac6a58b9085b71fec1cd814712ca256c16d88c50f5a2a62462c9f30b8e0fac4f494a92942096c50947ad880e1eb44e18319118a26dc08b8771233a2c044e288908f5b158c4f9869d0b8e0f0c2fc92e314920fac46289c30f5a1dc46399291190d271610993e4918b1dc45a542db828e0e6c3fd896512b61cd41df82db0032105c1f78407137a2a642e38417079a158c4e188c50dd2267a462c3190ee22abc63988c5190d26f61df89bc918b1ccc0b8862d118a20ec9a849c38ee22e3a4dec5f9212a04b48ed81b8936f1dc455749658d561fea4adc77117a91aae1e086aa8ff71b2c3fd487999361b9c64b47fb981e1dd464447498e760fac4f48ccd22ba1fea355c307083916eeabd8c9e89c71dac0eb439789c61c720a3cacb028e2a82104c5611c09051e4b08147145a06ae259844b26762234460943c828f25840a381ab18d631749b58c9b15d232520d5c9d72b12051c0d589b70896082463f8c9b193e158c316876f181e0e5c3a48b651c160834188831522ca2d3a1cbc4b308962592104c9c5028e26dc10486ab2af50826225820909662592104c76b193906ae5ed8bd717a62f745ef85630d5652320a3cacb145a2a844b0844b028e06ac0b5808f0ac6082499d8887232617542fe934b0dd2076c0c783c3133d08264b0844b0412051c0d586e702d60e5c64b8c0f2676223444388af106e293c1e78a10872f258422581ab0dce276a104c6e704122f3a0d5c6e713ae562401489b70356112c63f89bd192d06ae59a844b073e06ac4e24147959629b40a342ad8066525a104cbd70b762f420a3c6e713ae56240a380290d76157c22f89b708963f8c271820918fe0e5c15689c289c71ba421c414787364dac565814710f231b44e3877318061ba4271487987362584225887918fe325c99d888d115e501c527487995320e6c4ee89608d971dcc3b88c088b77112c5e98b1717b9138e00d875d1ccd0e6e10482e583ae327a104c7710ed6322a0a3c14707361c7c39a852f099e10ec38e831126d608245e78c5f18a6316462d869f0c560b9457e877318021b2c3af8ff307862d14555847d8426045c3e742e598be11f454142098a5e133c01180370e3e024c2718c6317a231b46338c690c5608242dd887905ca300a43cc77318d916ee57f8c670ebe1dcc60183c31fe62ab405b8b47046e02640b885ba84131c7c36e847d040a1d7c1e4820889c712b44ad8c7b18fe31f460c839f117a21e42718c788413365c104495b895a158c4b0844b12b6325c3158e0b26761cc44468b91115e3574527495b88964cec44688af10ee0e7c4ad8c848737275c3738147139a562436a86bb0052117c2b18ab317ba327c64b8c910e0e1ca43158fe321320e6cac94ab38d7600a422f89b708963f8c591817115652cd63b58c98956736dc55986cb0ebd2c8e2258b1797b22ba60d5839e828f051c5368acb98be1dc462b4a6d94da2a8663f8a998ee231e2536c6e712c22774516cc6d0ee231924eec7350896277464b933b111a22bc9f58a4e94231a7482e8b9093bb4cec44688af073e1dc464249dba80e1dcc60689bd8356293a4cfc01b1ccd258664884078ee2320a172c01b0eb6399a104c2e518f6318c63f8c711832158410442e593ba28b42b1844b04122f7464b8ab1169e31d418a872f142108264ed899f0d3e25843b983151669051e0a389d70dce117c4e680290d7626dcac4844b2132270c7f1820907320ab63b390e684132f7c3b68bd4828f09cc37382e50e3e1cd410486eb0d9a1b4c147875f0e3a11f41028d97055a0f241888a9908be29b44ee89bd028e28b42b1844b15422f746078171080e3f12550c99f0d3e25824cfc7731819258631595930ee61cbc60242e593ae0b944cf89cd0dce1aec014845f12c226dc0ca8aa117a22bfc0b880991fc63fb475a84db26be3fba550c5630896439c7f1817115420e5a4b0c45f00521aec4db95890ac6112c8738fe3072e2acc3668960872f2f7464f8c97072e1ca4aca4ab38ed61dcc55983c318212a863b58bde933f275c4cf89d70dce2b2c35d802908be2a844db4acb9bc20f243b58ab09543562436e844b12c336dc3af42e584e60f344b082e50e3e1cd4a9a86dd08fa0814373875f1b2e051c54ccc5f15071dcc6004147828e29b663f8773180d051e4ee8147145b31b43b98c02828f158c0a3877317ba325c5a78c750e5e18ac18a8a10828f2f1459a8c0d028e30124eecc910ee6302a172c96113ba1b9c4e682e5051e081c01486bb0ece43646b58dbd0b9e37024eec9d7133f267c1e086e7139a117cac486bb005226dc2258fe302e22f744edc7731789267e22f949d0dce1ba401486bb1b7a36dc26f84db1aa641f46df496185ca267c3a986dd2a7a1cec39a91410eca25844ebcc610ed6317a4b0c961139b31fc4e2c76b19012586014845f138625844e289cb8ed631b24e2c44b136d270e88090fb0b9e3f8a4dbcc930ed632424cfc2e508be267c14782070ece1b9c86c871f136d267e145899f0e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc05c814113960504358876d199505063b581d7035209dc11681410d3a09dc0d486b128ca4b3c36f94410ede1d2c9df94af1836313448b8aa70132454c14a8bcb04f23b621b3c22d295d050613b81a90eda1ac40a88bb5045a1a74a32843f0e5a0efc3a38805068e0d3c5cc871b0622044c02f858b0cea221c6b8882b0472105c1e6876706ce050499a41a98352522a64ac3cd082d06a627186b10352324e3b68b66835306a4358827702a21a743b6874b1926083409c8bb5163e34545fa93f304f2209440f87f9106e0a8c99582ef079a013a649c73b0e42519496787590dbe0f0c09c922d1e56546c02d81be83531ac43b681a916cd2d0e916846083531a740a882770d621d2c3b68637192608345a18ad1196211140d44b43968610fc0d48ad099271a74a3292cf087e1b7c6a4891719260c4c9f4811715a1324e5738a97172a026408b800699230c543c54c6b862a0d925e9c6af0eda2f4a62fc44519692d360f0876882bb1c8432f8c5e82a309dc402869d02ba18e436c936511da55a4a0986390e421cfc635949f02a22d345ee4c6b8db218e43908c6a99030334187415d82ba32440ae873f0d3a553c640824b29f132461f587470ede1daca348f0e99031cfcaa7824b05c209ba63fc7470b9531f62298b4298f30fe4a85415d84ee1a7439f824f02ba0f9c3a382770c6e1a7463c86649533110c37484ce8cdb1cfc1bc43e78c6e403c215942882bb171433682770e421d1c4028a99045e087c32f8acb0e362734215902902ba18641f3948a9533056433682770e8e201463e845b08a62a641f593b898fb09dc3a3869d18f20564a81805f00aa05a2336c66d0eb63d6ca45466d84ee1a7433686650e3218ec4028c690e7e056c1bd83eb291531ee22b8b4298f31d6c7ad93b8897712ec0b44c778ae631a263ac8050d3a19a433687170c7618f43ac8a1b0b2931ce173924498e315f42f24c6f860e01c2635cc6913de2aac217832315d90f9e402869d07ce0384040830d17be0da41374c69845e087c01c459f8b3e41440574c6787d2318e0aa837698bf163438e40c38186142a62ed181293d316e1e1942e98b311b4a37860298af15bc2f78c5395ea04042f54c37a98223d46154c198e4615bc38e4c11887e45c25f1c3f701c104f609e8be2981f10aca1345bd8a1216f42874c0d83c60382605c101032130263578146980f1db46884c058a6a27a2601c76d15a129a6534924897c704a401c4bdf861a106a142c3e305092f76193950c860714d41814bdb8dde1bb40704b8f8e7e0fc45c787fc97b31dac76f4bd7879a12e23c5c561022e1e2a1a6c22b06992f4e64186b11a151b1e363932a97a30c645ddc27917752f3e30e853e949b0f941db873f13d255cc526468f86261a3a5e2c7231bdd2eee259856702e24ef42eb41a18342175a5cec73d0c261da20a3c1470b920e6a5c9c3eb004e106a534c17114d1025e09a8096972322d445694a2971f1beca0e4b818e6a1d9caa780db29510bee30982fa86130c0418480e0969f18640704b47968e282e50584dd09b63baa505d0c909c23bba2d3c5a71416136c2708dd8968f3bc486b84df21952d161679052966b0fac6b98a109647537cab391b4962f084c34a4b018e6a548c580853e9607076c0dc4b0181ba1bc2359c81d0d6529b61868a6c8ff71dac644432b908a06341959438828f051ca2387fa95ff039405a401b80363aaa57ec01b1d0d2ba600d95188d93006c364457d803615f2565c01b1d4d21be00d886e8437006c10d4a1b8036286a321c01b0c85297600d8a5c8c03006c300410580360412559c01b1f952ac600d95d8955b006c90440178036005a555c01b23b127be00d89ee804f006c0134a9980364052181c01b06052a0e00d8f7694db006c9634a4980363592516c01b28b9284600d951693cb006ca9349dd803640024edc01b29b9275e00d94c29243006c49049cd803652fa4e3c01b17010ca600d8328938b006ca2549c380362e724dec01b253d259600d8ed492c3006c79a48c580364b2a43cc01b2265038600d80e08073006c01c47b18036447a1d7c31d07720fd41d7934a8aef19142bb4397872e1b5a3d6c32307e23f7a3c8c31d2a4111f62568d62880f18ac70542fb8e7a27920a3ca2d028e21e42f8839b118a1fec3d687b1080e32445588b030f22326c31689f30d3a0bec23e8b4e85f717c43d68b03193609e41df8fc7082e2e441e683190b8e0e7417d8c748f231e4436d86e90dce31d48bf8965192e15845a7843f0c561cbca634407828e0e6c43c87fb0f6223144f9869d080e1dc44b049658db6131c2f894430ab925862f887ad16022abc4b28c8712c218b41df847d1695259636d86e722fe32145a5862b08f91ec60a3839b10f21fec2f887ad118a0f0c4db896519222c0c64d89f3082e1a741f585c7172231d418c85610e661ec46578b4e85f7158439982fa92cb0e6c0a388790be21fec3d689b707862314203877112c32c04643862d04f2105c1e683eb171e0c6425c47b18c5a158439987b1295e22d4106856a92b7084c3e74879945a0e6c2e38961073627cc34e8acb10f2256c63a4879889615849e8948d111a22bc43c839f0ee232143738c868f7b1ef42f44879a91a293c43c495b8ee231ca462c95b17b91eb637193c08b53084c08b919d111a22444578829067a) (ReplayFast.packedGroup 6 0x51a13ac27513c5168e1ad8e1089fb128424b8f9489930e444198793256d0c0602f8061069d0036006830113e512f60b3834e86030efc37989cb11ba4dac3a786ab04f60c043728b7d04c2459429d871b0e320c7c3bb8417226e277474185fb097a17642648a48897b32ac2f6427b877e14a413d430193960efc37986ab015e142c0498235097a2ba203dc0431d8d00361fe807b065e0e444178831106647ec3f3879313e60efc00682650839003646e845f09fa17c427d869d11ba272c2328031006e117c18083bf0de602bc9b594610e4a1d3c90f800d063603542d144fd91ba0efc22f88c309fa44da461c8dd1396119421683bf0de6117c18080af0d3a10bc01a8031006e4daca3087250e9e487c006831b01aa2bd42d1c847069e058c20b83cd0f66168c98892731d9a126c76445a3887e0ff46f587a125f2340431185a28f4337b470887a11bfd211e1df91b88b47168c6768d008b674c448788006835306a44614137908e04dc2d98e4886e3164c22883708e8b07cc3a2958a9187393486f849b21a922de3b88ce28e571c6421e413d827a0d222cdc44927ae283203dc07b0b9515662a18cb880f70efc03d8a012372417213dc1a5083908066888ce708e2322209bd1990926390a03dc3bf00f6058c20b8ab3069101ee4f9869d288e4dac03d8137155e2b3c5498abb1586332454d413793e61a7446e81470ee2168a03dd36b13e61a74a2383bf116e340468b9523269604dc92a86f10a52034c06685150a5e23740a389cb0d5608d48e180af11d2166c2ac811302ce1074779956529a609840e4807b22ca07bc461871b06221c643f182010bda10f421d872b087e09ec57b455986920d3c38d83110e3208342f6843d087e15645b2872b17e12d96a048b65297515665838cc50ab22f9268bc3bf0eee1bcc4b084169a032ed46888ce719122fd46658cc98e660c6431784710ac24aca45bc8dd116e511c1df8147082e04dc6644ced99da33445dc8bf91a9633fa676ca09116a464c6768cdf281133b665f8be71eea330a664c3bf0de645144e586ab015e166c664862519d922de4f99447077e548c9a5813724aa1bc429480cd11ba051c4e586ab015e166c20e8ef304ca1884a69459b8b36405a2d1cad5158a502c55f459b9faa0664778407b911201ec77981d303de1f8c45389c30c16168c2cd919d116e3312664c3bf0d22332420e4ced82ce1074709823f263e405c7a384a12021333617086f099934c741a78137249625ca643cc8711ba4dac34e85c7077e107413091650a760c446648bc119e6349468f8cd90e6618ac22485612b2533263b88ce51992343c2558d0899371124a479394990f321c3b88c9a995f34ac3b88d16995743a421e4c9da7ae0e7a100cbe917e608045ea492d8b5a26a422b85f50dbe53ac9e38059003624b405780cd01ce135c8b94c758ade31d421685ea985b26a42d68fe9024a04cc54148d98dc21c8482648b78c5a22dc46c856b062252925cccc2d1731326622b846c98fb31a44fe437186e20d2263ac56f29a2180a62ccd970ebd309689389db017d14ae210852a978f46049e64af195e230942868bc6969f1b7c4fe461b8c362d3a16ec2dd04a101be116806e966b14cc90843718e360dc24abc31d12ad060e01681828c3f0f9459a4025804a187a598c70f1661140601785009387146cae243dd8e2e0f723c8cc4d1385025e1df809680df1e4448a806e8c0b076c30249df8be2277a626c63b18f92cf60438eb0953f0e9454f4ab386d62cf24a1c571128505b6043816c8e8b0b44ab0463f8e8a2aca0b7c06b02dd0f5e29983d6880703dc2014173839a05ca295c49b0a551806177863e8a030084300443b8392140201dc2d9007500260e7800887bb10ec1ee474b894a36ea0f6c1c903d9080639782008b171ad42c540978e96025a490c6b528c91e4648a89208ccf1b7c3334301aa421e44112830723822a7c20d42c985960b2418082969843037462c4c1f8dda2ba22b9c71b0ae615c44e3834a98370efc5d346198c32267a601c3c729712f4e2ad850a97973dac01c4ba78dda267a006c31d0e4a181c2e8822b00190dc618f813d06e2275a5cccc21183d08d64eb823489c707c42fc84e2965f04bc2fb8330954f105c20e86ed061a2cd20f8c3c303e1254e1e692e289c70f0ca8086f3016508d64ee803312a501be09d806f2ab608d42714a2d856e42e24abc3b912ae4c724e5c22b02620d8a4e2c3e50b3126d63b58c0290570c4c5bc41df83c2077c3b44183877600d400f8a2d138a0a1c0c180e08f534624137472b959a2c646848cf7136a341a380c61711dd1a963968b2e836f1ca435241379d06076c83f8348824f04dc115821d024d04de1e381b7069e04dc4eb4127878e049c4eb83488d63017401c46a98e02194a352c72b0e5a2e9a0ebc11727d1050635481411e2e1a940eb46a982821aa43588c0689c7088c3d841418282138a3bdc6e31cfd0cae0ee832a8b1718dc63d414197a602e43a393b9288e2f4c0a0858b077e1d2e116901a8b171a745e981410c6e31ec358815104ee1db458f8ad1176a34546588bf5289e026413c83850b1608bca7180b71db1162e39d869d0c6e31ec3918c75259e245c3ad8ed9082e1634a9a42778bee0f0c2e2812f0f5109d613a877b1cae127c73141a9a996392424e90d08283)) (q (ReplayFast.packedGroup 6 0x92602082488b83283460f4437886e170257bc57d15ed2ade2228449156d0f7e3d383df00710586467917729ce05841bb4ccf81d6099a664cde301c132de39f83f704960de243cc21d0afa21e44e34cab8f4e32ac38e8037229105860b0826699571e9c01c8ea10dae317e375828e8ae715cc00d95552302317a5c7d1530772312418d8725171d309e0bc850895e32bc46134ca58012522a647c0092771321ea0a8c8f08f50ece1d98c8708f5164670b931709421642647c0db0522321e1d681db0765320606f825098c317d440044d589aa333a62fc72515560d2a4c3c607130e117a615d17d0ce529ce56c8ad5157e29cc5624c218caa48dc8b686ad1a4927764ee8654930f119438883de8abb261c0bc855c94731d743ad8a390a251dde500848f091a037c06680370eed135626a908118424dfa60fc15f02d11ea651680b300a21ea260dd4e704cd2f06214877705d6099a5d9c321037e19d40dc80b3019246d21dfc707077d19463158677213e19423d4c0cb0f511cae38d872a96cb08b420444fd8c8a0f7e1ef861086ff04dc27e837e95ef133421e42058dba548438c871b0b8e08142fd84cd17f5211e423827094ef29dc1614a9b95ee2d9466949dda46e323a1b1c22b24e10b7613882dd04d90d1e1b1834f068e04c438d87150e322a6a1b1c22b045a0874392836316fa1c6438886450692174406189dc96fb0f6c2394b65888a112465b4af7888e11246524abba22a2aea54dc72506c61b6c5764a0d81b603243bb49cb81b61ecc35d87a891af037c6404675863a275c1ef8674918700d42f78879899a2bd23d9c0db01920c3a3bbc30f28011a4639286130afa30ac26686d113ae4f3233ac71913ae18462628472890b112c66d44818ee233f2006c2c105961b747184009999200344a08008801b003459f8008801b00345be44679996345458f827908cd0036006909500110036348800d09010efe62f8cd082af33142228cac801b0d1418e8321001200341df8305061a08ac0b481571cea038451686110bf242da240d4af00110c066858449199508fe83a8f8f06b6432a118c44708923282111cb9b175e166c5d940d597722f042cd8ba0801300342e380088187023404980c501a62f4a004cfc700121ecc240800901aa02440468c4900320b1c43c40098012025c24083bf1536088c061834f0692492c19083010a1610cc4e340c38902025c0048a9b044603540614223803a02340498c490032142c118926a818741cc1828307282e030c116822b24d6142c40b88d6818741cc1df91650cea0c0406140d5801200341df80d5068e08741158c1e81ab003400484851396275a004c0090e7a0032004c3bf0902025c3bb8c1b00120d1c1a4805d236e1aec006821d020a1c942e885c1082a08fc5574009877e0c7c4e582350cea08b435d8415063a0c844e583bf046a19d41a280d503ea492c11681470d7600a44e5800d077e0ff413a82230c3239cc0048f491186283497281c91d6a3eb403b4675877e19d457b83050d76318243ccc4900321b8c59b44819f8e12042e3800c890300341df877710f2120410e822b16ca307e39285b7086e27725b2c00d068a16e40b444818eee00341df834f22ca0c7c09889dd0902267a43ccb6516fa0c142a9809710f231841168c1e90f32d945be8777001a0efc13086bb069e459443c87150c3217060b185c098c34594136831f04a1307e22f8aae96cb0efc3bb8b7d061a307a3d9c675045a1aec3d4826f05d2106a33ad16504ce0c7c3d9841a87170dfc09b84bd06b60e2c6434301860219d2004cde91ce2377c7078dc71cda03d40044a0da05a126c8124a01941a280424b84a121d528368728e4f0936438248acd791b8e125c7568007122a066478a49159e42125c7914371806a1192006c00d141a0efc5b2834e801b04b4006402b922a0dc40154a0d941a003255dcc9f18c2151c6454a758bee17e422f4a0d825a2832500ce5109263952006c0970019211e34282668f43348471544fd86b612f66fa84fd09791a466248018897b29d46fb413d93ae04f21c8c5f50a2100361df800d097a32ac00643638126131411a427b8dba4ed2006cb7d108e003468b85ca801b00342e5407b8812276c221400d908e0d8c0b1825b060e272c18680af22a6459418f94e714021ddc1908719001a0ff4197874704f64dac46e86911d0649544b0839100f6051a1c8c45f13b611ca03dc37f026e01ec1c88e171a3e2aec3d0862106b637ea423c5cb108e27ca690d0630936419a68fce5d267a399268bc7510e2a4592680c05f08c928361df8a0d082d321e1ad8aba87174c241c588330f264c4476e84a11dc51e866f5882f106247ec3f381ef0f412a4e8178ed1053e414a17ec2fd23e64ada006c5cb001a27ca1bfc37f152500360068c870b9533b63b5876d1a291a1e224948e8c1b1a1c3064cc9877e12f4655c3bf16cb097c20e4af78dbe114c7b94abb87164c244178df124f23802364c72518920c74364400d98fe0032557c275028d2a6e29281a4801b00342e544c9964e1dc4590422393de10b4111846480f7132401e804100f52a4e7198e2d092638ba506c349156605a22d9c39125e616ca4f1c505058d0dfe1bf84a1093641c21bfc37f20f1230e01f803d000d17666ea8ddb0926375a20ac26f0f661052006c8dd001a) (q (ReplayFast.packedGroup 6 0x8b498e831d0e4a02d49e6873d0c2604a421b864882531cf4115821d063a312439286fb03121a4205ac2ab020a001498e8113063a54848a9822b045a08746248c8f13e61cd492a869d04ae098c22f81470d92154c4ab812302c619145c780b4820b00148a9821d18924c741158129020a0c74a9083b9190e0ecc3928577279a04f436784828253001498e9153043a08ac18e95210772321c0b0812907661c942fd86cd0ebd04a618e8c490e4a04a43d887a70e6a1c720b0c2ab000a454c18e9521263a0ee49f6822d194a00243fe812308be05840c6816713950aae8cf8004844711c432842059716099a09ac099130900160048d7b000903563ba8cca816b0dfc111877101a9001605a8c8f02ce495446e8147026a117c2a98591001200144f9869d02260814135cad7271e2b6c2cd8c28840b154c22f840f026d001605a8123026a04c400295210dba0c7c6e88039191e237422f8204800b02d4ab5830113e61cd42a9816702c60014135831b06f60df41fc825704b641fc29d80ef0eba1d9c15585e884d7002405a81350602237492a89f30aa6051c22f81670b2200140b1869d0e6a55ac09181310e4a0cbc1908b8b04d60dfc1a286fb12b225c44b4895512ba0dd44b6426b826e28341358b8b20fe099c1c5840123c61dda190c45f097a04dc0048725063e191c38e855f081e2b5c56d8b8918521c1c625835d06a6101a002c30111ba051c4f9855324aa02d409a845f02ce16440b184bd038a04dc39a812302623294392832f18160c841a8831b06f60df41c688cf04ae096c4178831106614ec8fd88190f261d6c0a691c923de32ac0028767256e24a46228e01059e47aa190c0b518160c0446e81470aa6495409a845f02ce16440b181370e6a55ac0048725065e2f3c375830f064249149a38c3286432f0413380372292080a180c0b5026a172a0b0c161028d09ae88e8c1a8413121465c4161953600a435d8efd15023f8c0cc9020816b329400487251cee058405a831b0e7e32dc1a68feb206202dc1048397077e27cc92a826304ae154caa781470c0e2f7409b83f9031617642c8420982c202d418d873f069a3fac10e91a70eba0824669820d1cee02dc8188ca500121c940a384690c0e20444f9869d04c2098c2a9813701de164448a8e9115722ad45004209a06239dc65285c9121e15ca05ac161001239dc05a8301072e09ac4f992550d3a051c22f8553041208341308263026e16cc3298c21116a22f4456888f06422bc48b88adb18610c863b98775081a0804859420984d6058473b80b506020e5c0a389f30d3a00241a5834f0e360c843ae8af5095a16cc10486538e0e119e3b8823084134e3c2338adb1852082461844678ee61dd42338bf48b672b5c26ac7730eea342a1dfc20d23362f3432988bd270e223c8b8959a84d732940b080b506020e5c73b826a872f15bc2f784d508d90c061169031069e1c6c38c83210eb61d743358af5085a14bc26840b582c2002473b8ca5065e0e5c1df8aa913e61cd492a94570d3a117c0a38553179e334c05a8301120221e41068263026e24542d98ab915462ad455b8e5a90f339dc004834b063e1cac5e087bd80fe275a1dfce7702c230721cbc161001239dc65285c91551058647883bf234e1d747f5816113e6095c3de4161877e39dc0b083970b951ef61a6873f06362f741bc887907f21d9c04987bc91e30efc73b8161072e3fac1a680b70e7e00246698c8f13e64954131845f028e24541808e909023117c0a386bb00522a6c5408f451fc6066c77e4397a34e1d741a6873f06360e5c4fd8c18872f0c6c1cb43bf932e290456089f324aa117c1df881100fe098c1a5834f0e361c6418f83210eba544c57b8038902349542a98a41132e117c0a380091cee04dc0b485910b8243b49f685d9922a103c74843bf958229040a3899708be27cc2a9869d24aa1cd435e8e77194a00241978cd3179e02d41df820d043a09841318c5f026e24542c88ab9156a38fc4088a010b6623c42ec4ab58a92151455a43bf9cee00245608735179e02d46698a41028e265c22f89f30d3a0d2c188830115ae2b6c78883be95b71dc46118c2f095630fa56bcc3d0ee2311a180c45f0ee61dd41808bd115a1170673b800906960c7c19085c0958f39dc004834b0e2a0c7c5c58bcf0852099a560ca41132e39dc652826b828e2a6c22f86bb005209ac7a28efd150206748104a8195b62b1c56084ab15ad29064cb88dd0b95265e004943e872f39dc392834b06920874115875b0eba265c62f839713f71c5c32284630b29265e38987110b2a495c4ed89258dae1bac922490f9502243c4cb892513f6373c5204a018816100471f8281140130ce207838a983b002465288dd15532aa43b98d1e94e72a642168442877f29cc1df8bd0979f03240668bce95732b2455f8ab929222b525e3c579178d2f467569547000d2f369ea844b270d194e32992370c56349a5c5c2eb04a123be3b088ee95532bec5548b8b183a30cc5e68c3b17a2313a68fcd2b19722f0c67a8b2715ba34145e88bfe84d74fb457f923b016a02dc13580cb0042094268bc3fb2a9d2ece0de8bb280df01bc35d4cfd8046008437586e9051e133c36b4cd3831e076caed417f8c2e05fa5b2d3c700ae05e40578509019a4ec20b0c22d1fd62d9402f9153026a048ca20816100f5) (ReplayFast.packedGroup 6 0x1ad4127892129660f9a1bfd49f1d450dd678f80e086bb1ad47d2434d809e0a2e1f5841a84f7184c4f4407b84f6013c31c807b0812115459d845d139a15b41f5873f13d22a641bd830103c22bf213dc04f1676102431c807b08ba11544e6873f183101ee0278671009e09ec2fd8f2500f509ee3a3804f0db210244fe85cb262a15d43099028842b0f0c82640b980aa099a027c04f000a0d4a027ca8f01721c8410a86e12916013c2fb915a809f09ec027948b042a1b843f682e7052e51045ab427b81720854a4583071c4d013e10a86e1017255c43a393b9000a02e410a9379069a18e4370840907920f841458b3b0e420c1c13d916f01520cb401c842f21b2013a1a6c0b9069a0856199800506ba02e4a4594530ed60c4c09c872d042a1d343b68ced11ce2fd441c827912a60e721aec74727721b6405c8721078641345e2835c84571bb4115436797de4cec5f3434d879223621a4c76b04290ca63b58b1e8403045c37f93a50e99064630994628173522c0c886e1276a1fb405c83071ad2447413341918322001419981f78ed6324c5478385143a239c4da8821070a1d1c41693ba83231dac0c8876d19610646002833303220d4c50e4191936a239c41088e5000a1daca458191065217bc0fb834d0eda33b4547835316ce2c7c6888201013218bc9fa93b7122e4c54776432991ce21cc47280050eda33b45478b67163e33ec25984e7087e24842e28d111aee2d220fbc56f0bde067c31b86b50e7624840fb8c1908aa1174741810d065230ac2cc4191a9160014390863908120d240c8944122de0d9c39e8613031250dc1964367a91617ec03dc6d90e42289403d434d8bde314430986b2869331fc0c8c19129161b64a8383b70692132c2b7840926ca18e439083630b2605a41a688f5021238f4301436384ca020430f841a8323522c0c8835da88e01ea0c8c4090e421b6475f800503220d4e3b6876b151e0e145b34191a9160edc2048a7313120b9c1478033032226d42c98972869f232498842f785a6101417b434d82d223d43e8860286971d7416543498bde15bc31c870111de17ac7578c18868f14a4710434399aa32fc2388c6c80f71b642048639288245bc3758cfd051e01ea1a0ca7708de032c14b43338d3a4d940a0432183a613ca145c28b07c105760ae846c81b71cfc06d83f92a9d0c6e1fc8be286030324a2442f98ed632c2135cb910ad508d638a871b29363c0c3b4422d8dd61ba4070422b8c362922112c059145908763b88cd4842b1db458f420b8e7a15d4309876905da1bc4299852f2add06f61d08eff02c309cc098c4ad088504b668987711a51049e4c98bf68247048c5d5872f177d048e398873319e100ae64c892c80132b8c6594005800a4dac6474005991e171c002802b1282082a002cc8f00564c7408988dd001227cc0a3869d000a467c135931d02261dcc2d987751996166c68a4005991e00ac98e83af2296454c4f982610d3a23740a392550e6a044c106831d2a420ee4624800500121c943d287f318c252a44ab86450e3a1d9c2af81230b660c048d186870b09048e0918585111a22bc26a84490ca9048e0918773174233541128cbe82472af46628cbd19a22c240f382f5124d00ae0918941024604b40048c8f0e4a001409185f9078e200446e8a7b0056051c92a81bd069e0d24093820d0e360ccc261872b1d9610fc0b585b3184222d445e8837115a223c0988af1272a04f66178771186104c609893950eea5212098c77317420f3c5f34123845a323c09882f90e720c6c74588dd000a1c944f98161132e0d34091816306fa091c12b853b0eb61d7459b813d13be00e20b0cc8f13e61ce418d82f911ba001439291a71fd61d6c3ae821d04562cdc2b9860702c20c82098c22d191e237400280090e6a2c0419989df08d6185430b8343042a0d043e48131046a1d6c68b80cb228a167a1a1cc8f11ba1c9410e822b0afa19244eb871c8683323c0028009045a0ccc23589df06961ef42e0433397022c02116c005045a0be427e8c8f0e720c6c36d88dd0e4a27cc4cb834d068e261c3ae951506423fac091816310060f7a190c25717ba271a180cc2f187e0aae3978222845b001464788dd001227cc34e8147045a0f14a90877b042a0c442d982ab17322b6c6188f1114c6312a155c7730eea34445da8ccb040218ac3988cdf256508b60028725045a31841a3422d991e1cd400286db0e4a1d7459b822d0e361c641a183410cea2bb403f84c7158d08b664785c90e6a237400280090e4a08b41158332845b261c116855d179d08b60578a38844b1cc4111420b877214ec11582f9063a1cfc1f8941b171e041c1bd41898aea4f320c2c73f18f104f6303813d00720586750817b0b7904f601b824716ca082a09dc617030a5082094c15f15de2d32082c45b0cd501be01080ae800b0014037831d212901be0028b3f000a250464785c700dd02d6a9186f080df323c46e8005078e1c9403786e5209a1cd44f98009179e52bc09683630166098ca80406f80de171c647406f800a2cfc0028941000a425438a83c706c604b4a5780b500de002422f85cb24aa27cc13181050be62f3c0599500820b0c7c38c812d078e387c5d98af713c902d61b3800480df17240028c03045608942fb813b1ea60f1c03787a9037d001600291530456312410e81050afa)))) (q (q (ReplayFast.packedGroup 6 0x1c7c82e869d055616642fd8671078a051c22483bf16b22c3456185d917d117ee58f8ce716ce12f464442ab8ee2192c1558671078a051c224859b16b62c3c5f58ac50bb3084c63542ab964a33bc64b84bd16e10876002864b0b96417434e8147043a2d4c6638b071976084c155421d8d3a001410e877116aa32fc1a18b0b0e5e170610986508b5303542cfc24f18ce0fac5ef8bda88cf00142e5905d0d3a119c2d4859f0b82293c45e888f22e22d6c3b88b588b83172c82e869d000a4dac5b887710b3116a638387711355167e233864b0b96417434e936b000a19c40a3859f149e166c45e888f0fd62b143b88ac28b3f192c0a385990ee22c9425e8cee88cf167c325870708ce051a2cfc64b0b96417434e936b028e167c52788bd10ce16a46658ca1222632ea2d4c7711946445c65f459f99aa1dc4663459b88e21cbc8b8888d11761fba06ac59b0076035436587730ee2112461140d58c96035422481468b3700ec23493b88b3332145b18ce3163612f61098c9a888f1b2c3b9844688d31ce432587510b7e171c0a3869d08d21dcc3b88c3f185e0efc611446981aa11a452788bd111e45c46738775186111a662587751a21035606a8c28878f1cfc2344155a0ea3f849779096807750fc792803b02aa50fc1f58c050ffe07360b18376807705540928133287e12f4391803b078a13f41ef89cd039900ee0aa943f0b9206141a883fd071e20bc42184bd0e46192c1f589e9078a1b9c9a7803a839b091c1e3403b8aa6156401486bb21de3fbc97681cd00764294467908489771c8c39f8f5b07d630144f483c504a61d743ff8379295a4dfc6338eaf0bd618720aad43f0b8a0fac60289e90aee18740aa84ba8b2315c42424559957634642ac8c9e8afb0c8c1f88f40872317d46138390897b19c4a1f41858afa061425e80052916192c00e802f046e034c0628093011a00c4338832908ca2f4a2bec185291617140cf80d3019e157630e89e8830b00140c2405d80ba08da129c3eb180a559c2b64185830a157412984bd0e8e1dac3b69453277626d467d85a9163d094ea45827b030a1574a4584bd050a1db43b5874728a64eec5a489b5163e2fd41098c90830b12f42e2855d291615dca2383eb180a27a430e841b18ce05540c2824704a61ffc25d8327065204cc1ef457787d630142b9c9e90c2e15b6536841a8abb19c4a45407b8aea01ec30989a3182a40a229dc325048e52d226ac4d516cd04462bc811089e71c3c1be44d58712310a25ecf252915111e2248447182512ae01e900c890b11442628bfa89070fe4631446b8e8e1aea234c3f126dd106602a84648693011c7cd40a7800a0d24053438d978a17e41e1812f25c62c0c1c640a786a6029a11ad3c5236907fe0ff886f065a3a82053c0a70786105c05382350e4611a441a8bc507de0e362fc83c3025e0e340dc850729da4d0211ac0a718de08d2181c5f90dc64c041e1939b258a1c3c1819131015a415ca9f8101090611ac20c4483a9be1d9c7da430387ca31041819436839f073c7aa81d31fad073e0e581cf1f0908d624283e507de029c23485f907861d1c32584bd081a13543a986db046a13e424184f30b9508d636d875307ca0fbc2fc83c3268654fc09091b50956185425f83d9293608d438985d089e7268c3768b2323b62f1a26ac3ef081a145418683e51ae617e41e183fd032a1d7c6d78d6f045a44a412d826504c2364c6c28d3b1afa022416a804111c6357c03b81c9038636b46b3861921d912f603880a6890706e40898482895712fc294850a890b4b8c0534483943a239c3b58821014e04e46498741263511ae9cd876903ba0b8446291b50bc2143a055c12b015511a650e88e728a61d043b584690d562c12234c76b143a239c3a080a7208a31bc05382771615029e0028353014d1176206841a814f522c05383498d5e07463258146814f00140e883490e4617d496280a728a61dac3b68a8f112a2c7a1a4c6ab08b9029e355845d28a633b40e885f50e461b6c512834904261db4053445d88ba11a43b58b0b04022a2a234c74111ce287222ec64b0ed628745aa88e713aa051a0e8c64b000a074417cc76d05f10746604835303a110de18a882a868348cc80441d1828e0ca4106844711d60742164c34105910e8e12582e104cd0dd622585888653522c0278bd90d56013c604876d000a103c19486ef288e0e8c12783eb180a319c20d830d06e90e8e22e80a78ed62fd405383531d010ca617c840f000a10dc4da832907d6084c04c876b1a2218ac1d182ef083510de21b845d84260ca221bc76b1a222ed41a9868e881f0014a29440d861a0c1466080e08463192c118440799da32ba200c56f11850e562f78c7486c300841ca42d986c20b621eec52f07b90f86322861087b3271455343cf800a4c621e3c3eb0cd90f1652693de877f1ab42554395805e0e521dcc11725e90b6616c8806876b070c1ec43b38ee22db2118c447028d055e118815686bb2dfc750426d8d6a0d74127826d01d210a2027c04f291501ee2f9807a875f276c63843a187ee092ca59439d86022bf21cbc73f06460fc46b0936f06f60ed4191856f25ae3064a1a863b150611741c5434180ae0d021c5ca1b08d90d362b089d08417184c9e9820a80f7184c502404f80f6013c1a683eb0e7e0b841c5954e871b17dc62d438b8e86) (ReplayFast.packedGroup 6 0x110602a80e31da202147fa80e920b2027c833851900d603340658d8509ba109c131902f008e28cc15087990fea213cae182cf096e417c82986bd0de22a7c3b186b523c2487c345409f81ce03ac7688e2b262203ac7158ff501ce3b440769059019a032c0628d850f1a1e3c915884f0f3611043a287771e5a1e44834809f0df64184251906b0d064d2483986f1083e419435e84df0a3e12da37dc593227a10ac9a6835f00be1a4c3468f2b0b5e1bea04fce2b00ca00f40429063121201ec24e859300be570c734906b20be414c04f902f14664b7426c8195033245bc9378fb2813f1acc33084d90bf60a6404f47919c5600f43c890631212127402f906b0aa61364519809f205e0a6414e86610f2b17ec82947919e8e16c483085a9094641aa3bdc19503323ecc0809336888303ac7fa80e71da203b43a287771e5a11043c890650ef641a42d885a904dd1e4607680e71da23fd407587450eee3cb42208433269209ba3bdcff50e8a03b482c80e71da203ac71587771e5a1e4c3f4878d00ca03240a782d3059e417c829877b03d206540cc8fb3020249a23bdc0ed20b210447fa47778f261fa40ce90b48e8b07240e38741a0d21c4e3b3905e8883418c3c987e90f1a47ec0758e2b00ca3fd40738ed101da4164389851d00f6419422085970b6a3db442f81491f6603c48be8767032a1cae960905e88831d9c13e905f1f66101422047138f1a0214ae1905f0ece41a4277870782c63db2380c9331c551beea4f886e8ddf118c3e484d90ddb45a479646e59c56419c3d084a122764182370c71f10691b3e9b58cc68d9731346348790859708a4365955f0e421b8416595690e221d449dc42cb87820c1c16546cb8d561b2a366d38d16e90b2e3af850505951b2e35c93b882c3547c40f9193106e3bfc0b08f30826309cc09885d68d933014666841a8d67198422f46af80762caa348c5e114a91a3e2938c0c85570aac5b7468b8b1a119212ac76725c5094e129825488cf29b466442558db22cec233825484a72cec1294687807227344014675968e402433090db09ba3bd22ddc2e50ed6199c2dd438b87860e2a172c66705c919b68d092488ccf4dcc0a346558d721d42329c2790ba64922328c6370d6a191e333804e8c7f07f43e6463b8cde1d12149c139052518467238e4b0b9e380a2fdc1fb000a08da2ecc2131b1916a634192548b33145c26d929a874f0e9c1964577874e476a277d1fb10ae16842908b2d266113b627684ee86e3007c1b8453b9d42133a26ac0cb0f8512ee7018fd509363f42242c06500d6391222dce13069e3ae21d0c033003e08da03dd0630a4241a201dc3a100f600ec3e289ba87430e841278f1300760e8412787430d6a403c03d80d30062122201dc3a126d600ea1d0c07b08b62cec1d0445b88b600ee03d803b138229c222dc07b01a60314049808d006200b400e802f00761f142e385c9148e29944ec8ef914521194535855b0a9211c42858ef713e10e8606980d10de101ee002807a82f705ec2a9438b8e4216621c4cf271f563c9c7598f1a84671c5c11987b0839b115c2e5407b839a4ee4792807a839b1f140e6426d84da500cabb43278e3e29ea136c3891a45073603d803b1e4a16ca088c327022101ee13681cd00f61fea136c76d039b116c0e6807b1915073603d845b289901ee136807b07161354136807b02a20e2c01d8d0b16ce167c68889e90ce2094c2fe8ad119ce07342388ccb0d16221c9cb438996da0e24623426d8eda01ea105c4850c7a31ea03dc38b08b62dd425d838b08b600ec69185770b5209ec2ba861320520e8429d826d0f2a1eb4147807b20e6110c10545a98716116c2bb8cf52772336c4f486710b3e17f49c6918b1a5115de2e2838b08b600ec69181cd277112ee22d838b09764ee47ad875b04a6095225dc03b1a4512166268a1b1ee1006e31c801b0d6a31ea00dc5c500351006616804e839b3d6c3ad82550e7e511c3388c0507d6073212ac9e907d611a412a85a887171dac2bb401b8c72115c2fa8c2d16ae08bc3d8801b090a286a0e6c40107161ffc0e684ba8aef1dc422d8577277109b635a826d049e08bc31f457784a600ec68685771eb60fac4f4846904aa1d6c2d4c1e129fe284a1cbc6b50c6e3134a84438b8dbe115c2b78b5728460e2c1cb89de8b37010c03b445b8f8a00ec22d85b2880315bc2f786d90c7230642008999139916662fc87d28ae7342c2a28c8288b730141f5905d0b8e15cc12a445388a6116c4e642db82d60b6a260c171248d0d1e06684c1068d119e1f5846717be08b21f1d3dd1f25090e19183e3076e090a12ac9e9180a0fac12a861c8abb1d6c20e4469980a1572233c61713d1095612a94a087d30f0c1f48416888f18ac4ad439f8ac24ebc1cf43c588920e7a111c6a304450616224859a807700ec1e280d3018a024c0468031003a192c0c285c70b92156c232850b1e4a119a0c2c18500762a1c01d818511f50f162cc85c70076358401d80c501a616642ad8185078a024c0468031003a001432585a90bb21194285844708d117662e485988b53252452c8a79145e27844c8862b062a226451e819f142e1124a3f4599830a4b8401d43c58b7e4b82155cb750d3e2dca10ec2130f15035631587ce80770354129803a81570f0c055403b81aa3c9406a803b000a192c2d4821d0b96)) (q (ReplayFast.packedGroup 6 0x3b4404f90670286418c28c85af03f640bc51987a3110a153437b809a83f70ed407490590b5e027c83381470cc207ec83544cf82ce3cb21dac00b048a050c8318ff504ff3b44715809f20ce14642d780bd0fce220413f9061076a152c50784d909ba12d67d98f5120c90ed604f862520cd0de60649169013a252c372427f8a32138485642458b5e038c7159275048a1e32124c5970b6a1afc7b642458016050c7fa80e520b2027c83390630a3201ac2d78713079a1014ae1841b1335053e7fa80e31c56027c83390630a3201ac2d780cd0196010c6fc80790cde1e34915884f0ece1bc482f86bd038e56fc49e90530daa41920a1c00b019a36140a781431da2038c072826e82873614066800b029e3d1c2d88ff502861d84a494143a0c2027c83384e1012a41ac00580c91b0a1df434982450a160c044f986e70ece17342ef814106f23ecc65494f3172e0ed40a18f6c848b177418041fb8dee0b920a7c5b10c1a438a005c09f20ce41a400580118c423fd2005d0690016418c0088ed11fea0214035809f20ce146c2d780cd0392053c7a6843b23fa497c43e80bd2436152c71584d909ba1384074906520c2416402a86f704fe41aa0a7c09f20ce146c2d7814f1c5603a482c82d3059e417c8298249110221fc90a886b0f3607ec832842709ba24d429e84b50b423ecc2e68f6d0752064a0fdc09f20ce032c36a8439146640bc0fd8f2f048a0a641d486ed014110e626c84e11d1210b483042498b5e027c8338d850a96556426c84dd20d6133c832414f8392027c833851b0b5e033405e88811152152c26c84dd09c241948308ed70b9a182a05ec5af0c110046005906320d2004483280e31c56027c83390690b5e053c05e9060829f146c0219474817b41947fa81c901ca41640718e2b013e419c2d780cd019602f482982cf0f0a19bc3788443028d02f602d90651fea039482c80e3013e419c05e814f05664c3c2fd414f9c56092481740bd839201ac04f90670a3616bc3c687930f2e053c3f488850aa20bcc0f740119fea0724072905900d6027c833851b0b5e00443c687972456215c4428e690872152c829841f09b23a22008cff50392039482c806b013e419c28d85af1b0a02f42a5955909b241ac2679053059e39a400892150871133e7448a270d023a82008c0e520b201ac06680110842497c830921b00b609fa21cc5af013e419c07290590a36152c26c86fd1fea07240718e2b019a03246c28477119a165c2d0866f1eda289c82989af10a6182c2e68439099e1c7401a873f02bd02f67fa80e31c56027c83385af0f22039482c80cd1b0a0b4c167905f20a61b5405e84d10ec63a8205ec0e31c56027c34690668017027c83390690a36002c3029065086602f476880e301ca38ac82c82cf0eee414c4408e8924561a3627a87a4817b41a4005860520ca027c833851b0b5e02f43ce87a3245622143bb905901d21c0205ed069001618148328433018a02f471580e920b23fd416790531d121b5426c9167146645a42f8902f1e5a55740fd86b08c1348ac49940bd8c0a419405e809f20ce146c2d780cd0d1a1e343cb88a7110a152c26c84e1227e182483046ed83323eca346c5af1265181604f90670a3616bc3a2888110fe48ac435879b0c0a416407280e90e023b42302c09f20ce361416982cf20be414c3d38ed109ba28cc81781fb0c0a4184030868d0dda3fd2302d207123a17342e781950c0a3eca346c0cd018a10ac01c848b22b21a34a4f47a78b5e038c93a8e2a8f4b54ac83047458b5e027c833854b09ba136c768906101ca1d1482c400b813e419c834851b0b5e002c76880e301ca38ac82c87a52ab21ddc835906506be166483047a59c563fd404f90670b5e1e423bbc5af013e419c2a584d90eed1e46032888110fa48ac21d800300f11dde89f85af013e419c6c2955920d61a0c37e81892181002e04f906720d2146c2d780cd010a002c7b6806703a621a43d7887d109a152c26c84e109ba4184832913f0c13173430485971d81002e0058ff48e8b55641af906a8017021404f906720d2146c2d780cb0e8a165c3bb884f08760194000800b1c5603a482c914f20ca137475d84b705320a8414e86bd205e3cbc82947778b5e027c83380cd10fa152c2708ec120c11d1683481c9010a027c833851b0b5e1d1443494b110fa17342a584d909ba1e423a2c5af0b722722372cf2d0ef641922d7c09f20ce03346c287450dca41ac252849f1c56418407480e308563b047a390591da23fd424585970b7216bc83486f70c4207247b680670f4a0b4c167905f20a61df41d287768f4b027c833851b010a08eca5884d909ba17343c8d13f20c91dde16790530dce2cc2372c745013e419c066835f0b521a0c2cb85b10dca41cc83480e901c6282c82c8ed11fea1bec3cc88a713851d1604f90670f42418c249849920c2026e04d906a8ddf497c220c1c50e81026e074905900d6027c83385191fea038c768808501361e64ae1905f08821bba3a0c1651ed911067fa81c9088109fe2168e8909a2118c82986bd0cc209fc817409b80aa1bec26c84dd20ca10b404d84610b263cb237dca3304c640ba220c05501c63b440428ff501d2416404f90670a3201ac2209065085a059c0b28f2d1eda03cc04d879d0f324814ae193310e811bbe3b3906881371bbc04d8661205d) (q (ReplayFast.packedGroup 6 0x426c84df28f613545569064813f059c1cd809b801641840008075121244e4833400b8016005e00082c48017002c00b816701361e8433385ca802f026c831859702ce38ac00b81631fea3db435f855320cd005e2cb809b20c638ac04f906702c63db47fa8e2b09fe3b442759065002e127428e842709b2028423f9311038a1e348fd884f11aa053425b80f901f61cc43178e6a814338ac01e885c813f165c04d90631fea1afc383409b80be002c6c2926b0136027c08193150c6e4e7ca4f87370b95027e00290488137002c02f842b08c249ac2fc88f70242002c02f926b085600e4541800b00be49ac0ca809b1f6636147a3816702c641a47158f6d1fea100c04f822703fa16dca3085cb0e6e0f9a04fc79324e640ba04dc00b00be49ac0478101150610ac23086df013617e40d38c7d1719026e02f926b0856118436f80051d45011e28592b52475002e00584d90b8a011a005c00b20ce164c83080750b0217140b38e2b008654ac3c78851018e11348318423229e419203ac4a102ce38aa023c59320c2002c833858100ea418c0b3914f1c56419425080432a56136c211804680eb164c830800b20ce16040008493084204bc0b3846f1c563b44021952b09c2011e836878e8017002c2a94017ab2e24ca005c4d90b2641840b38e2b0b0200047fa800b22722422005c04300f21e343c791fb10a2031c2269063083e005429284890b2e16e446a8f6c8003000476880e31c5601940729059002e41a47fa81c9013e419c31080750a36002c2d780c90136414c023829924ea0bdc3c687930f2e417c3f488850aee07bc4708fb305e63a1204dc0650392146c9408e68808f000476880e31c5601940729059002e41a47fa81c9013e419c310851b00161c6438a871b01963614103828f028a0e947d9905f010e10148eb4001802e41a47fa809f20ce188428d85af010a02942a5887f10fa220c3cd87e9013607b404e8001008e00f421d902f1c56097c82c82f10141026e05e8f2d1fea01d406481950332026a052c09f20ce13840529060817b027c833801720d23fd4310851b0b5e01140ce814320c2029458e809c814b01d404f9067019a136426e8ed720c901d62e680a500ea3ecc05e8ed103323fd205ec01700161c6c2e680750bce17c43ae87590c0617b47d980a5032a03147fa81971e5a040c02b956b21ee0d1418e89d7063e13341644075814a065404f9067002e41a428d800b01920434741818b20be0eac0ea905300ea3b4407180e51c5641647fa89af0c4210143f481ee80eb002c05281951d06417c08680c903160eac829801720d2075404f90670a3601d482c80e91c56019405e95be80eb002c05281951d06417c00b906903aa027c8338ff50c4201d406040a5814a3fd20a1c4e1163a2472052c01720d2072404f90670c4207ac03ac01720d2072404f90670c42146c3f18049914e182a00bc00b0b5e027c83380491fea07ec00b906104fe38aca9480430f1a1e3c3e5879b02863ecc03a891d1ede0b8c768407580920c0403a8ed11fea050c7d981971e5a015c0058103002e418413f814f0b5e027c71595290f1a213c0529067018a173490390650866275c53390f68287005c83085af013e09fc71595290f1a213c052800b20ce0324086818d22fa050a03ac01720c216bc04f827f1c5654a43c6884f014a3fd400590670192066403a8fb320ca04340c685cd240d09fe7fa80e31da209fc0ce84ce814b005c8308ff50b5e027c83380a506f203a407190591da2551427091af0ece417c20d840518010de60528fb3032a005c830800b00923fd40fd85af013e419c715952900861efc3c68f6f1da21f2c171c0e520b21014180905f0b9a2acc0ba80f71ed902960ca801720c2002c0248ff503f61c6438a871b0b5e027c83380cb1b0a0b8c71580652a521efc9158ed101ca053c05180a520b2051474e905320ca145c73442e3832a09fe00b9061001601247fa81fb013e419c07480e320b23b4448e879f0fd21d9c3954017802e02047154249a0b23fd482f841b252d07ee0e381c520be2acc7b64075833a07ea00bcff506f23db40e2807500ca002c04f90671e8e418c28c827f01ca4164124922b1cd2414c10382e30116021c8328fb3021a005a171c71300ea3fd47a3906304fe039482c809f20ce146403295c30f1a0b8a1bcc07500ca3fd4024800b0b5e027c83380c9156604240af905f064a058c796803f1e8e01e4831878d0a3209fc072801720b20916832808b2b85050e2e6920720c901261bc80490b62418a024c24520c2038c7688049013e419c27085970c9a2164435879b02850de62cb824520c2027c8338e2b0b62418c021852a848b027c83382450a323d1c83142e39c5609262d79274848b1d9c7fa905f0b2e16bc0e382451c5603a482c82d30b6216d483182e31ed9091604f90670b62092483141fb8ef63cb20a1c0e31da23fd48b48f2d019202741bc81950332173404dc47b1f65002e005814320c6091476883b501364184035809f20ce146427087131fea03a482c80850b5e027c83382d3038e570c2b287990dee1bec83541d183a2113a04dc3b51fea03a482c82451da2021404f90670286418c28c806b0016015404d84d909ba4194216953b0d2211842e68fb30b26070c79688f923e21eac21c8b4481370ed40749059048a) (ReplayFast.packedGroup 6 0x1f043cd80f90aa901167fa809b20d2072402484f120ce026c27c84f7002a41846c2806f032a0144022878d2a5638ac62c923a80a30144039409b80a255b4831406f9fea41a40a1862103d501467fa804909e2419c26c800b1e5a005483080f51f66021c0e181970236052404d80510126000416680e103c6417c16b82d320b21b54157806f052105260058f2d1fea03d47d981970386021c04d8051009213c483384f709b2005483080930002449c0dc83bd02360b3407081e320be0b5c0a2c6d52251046e249851900d615943b8910a81eb012427c84f71b0a531402880010126026c0ee80e10bc245f46d9801f015e0fcc0c1409b809213c4833801520c2124c28c8ff509b241a4310854b1102026c90a811b1c55014602484f120ce005483084930a323fd426c800b1e5a14b425f90690286072431081eb0a9606540cb887d1f6613bc9d38f6c80933fd400a906100163cb400080fb20ce014406e85150a5a41a40a181c90c4207ac0ca81971ad202c47d98e2b003e54ac0c6878d0b9a0122028c0fb20ce3fd400a906100163cb40a280510b2e16c42da90631eda14642498ee70143455ca96405180e6028471580511ad2065407d90670a3201ac0a2800b1e5a09f47d9833101ea17cc30e84d303c6417c15c86d520a5028607d90670a320054830842100d602840a285fd1fea002c796804d095a54ac6fc878d10ae1f2c326872f04fa3ecc04380f50386065c3db817525be1de488c8567062a18cc8c741459fea03ec833801520c241a40e48621028607ac0f781951ad238ac250809b18a9050e3f1804500e6005483087e7245654ac715921520d2046e063864c81430054830849300e7453c83140458b2e0054830885723f6193483185b100fa41a200ac00b1e5a00547688143002206747fa401580b6000427a80b1252a10b4230838110950046022807304de01cc82c80451c56053c008806100163cb400a80f51f6603cc7b686610142236c14c829d0f290286030808f1b0a1e84050842b044e1234876858d0c8501ce0228e2b0022419c03984a504c241aa039c04500e638aa008c011008b002c796814d0029004600890771c5500460a28e2b00163cb400a80f31eda03d47d981d9029e419c022809500022a4c4de92b70f1e1e6c9069065002214b40a44015a0ce002c7968045023638ac00a906511e6483200ac11b1c56053c00a914f0f4201ce7fa9067029e1894039411b829e10fc833800b1e5a01547fa81651eda047483185190236419421681b1002a05ca0d8c1c5008a4ac48e784d9265905ce04990670c4241a4296827d1f6605cc0ccc5430a8e0b920b9c06700163cb40228001013a485c0b982cd181a417a08dc51900ce011404284dd084e027419a879d0f321ee4902877f109e046ca968317096e16742d286351c1504760a78ff502ca3db40e2906700163cb47a3811d20d2453c310906509ba4ac20a7d06720c21efc48e8e2b0f3e1fa40b28ff51eda1894350414d81e61d0208ec00b1e5a01142d885b920d23db403e80f30f821e6c8e6891d013a047483084d90b020154927407d80163cb42cb85b91b0e3db2008c001002201f43d041459c5640bca3e9058802b004400a9067028713ac07d4015828638ac2e280148287050c8318597028a3db42da8149a0d23fd40058f2d033a188403941458d7e3fd200ad05b1da2050c21690630a32165c02a846109b2002c79681651fea3db48b481c5002a1e620a1c42d0a6e165c0058f2d0f42015443085c508c23b447fa816509b245a47b6879d240a54b2008d56d20d2453c0008143227e1734008807d20cd00462cb800b1e5a146c2dc8f6d00220c820a1d14f0b2e136427a8ed1028616e47b6414380163cb40e994db0f821e6c8b48ff4825f002c796819d1eda071409784d922d24ac43cf87e9264504be7b6812f00024c34a5e8a20825f07140058f2d033a0004a9687c1240a1e6c3f3916909b252f49be906880f7002c79684f101f23b443ce879f0f36021490287e9025e3ecc03d81652b5a3db42cb952c825f002c796819d03864c8c507407b80163cb403d81dd0bc20c2c2cb85b52a5a3db203dd06300d6002c796800120d201ec0e480c724be536c1668f6d03b22ab207dc5230002155a07cc00b1e5a136427880e3a2d23b42064c2e105da1cac82c406d9eda03cc998401380163cb4000806d080a0bdc76881ef0532004c12287e2818f16843a040c189b21374230805b1da102f6a95927d0b31027eab6906880e724cc04f879320d21fa403940a18b721e8200ac85723f611dc00a8148813f00f4499878f0f261e6c3f4809d241a283c26c84b481374a04440407592c2417a005cff502ce01d4005809b013d002e0059061000213642378ed109c20284833409f813e171c0b38e2b0016418439a81470c9627d42c392550842418a052d4bd09b2074203ac1671c56002c8308195014a419c03a87bf1da101d603a81950362069c0d98fb3010e070c1728167000236147158065008654ac7b7878d0f260ff43f481eb0a8221a416682f30dea4162052c001017a3ecc05280c10f1a213c8a285530ab624bc834852520ca418c26c95108183002c83081671c56010c04d8078814b002c83081671c56010c0ca80a4817b002c83081671c56010c0ca81a7014b3b44050809d0f3a48ac04d89328143))))) (q (q (q (ReplayFast.packedGroup 6 0xf493a8ec5094a234c81f41d9803e00b401981d88023056c1068033005a00d450d810101e200ec1a885970f92059c8b7872109b252dc32c827103c637cc7098e0302961f043cd910d0022374a0f1c4d90202056c078803b06a2165c02081e3256e1e343c791fb0f36052c7ae8f55221a3a5a0f1c20d0e4252dc32c827100231414008941683b31c84229865f159507563098c3714850746402808d0122023c17f86571221070e374873d14921bac30d41bd9aaa1d7a0dbc0cb24c906ce7fb8eb709be3fea0d8c661244506a635c8ce0832f123424780371901063634f86a305c9060e1dd941b27064f4c0ee839c82eb492404d41738eea339a0b0c7731a2105669648e832695053e03083ce829b056431f94d50e3905263b88012828710bc345412f821a0e9a004c2f90011048e4d4820a823b06dc091411b80660d8208cd45316e9041e0ed857681f70cac6d940f98c96277207ac1170ac605c453490ff2575038e11482cb009d032601d83fe81830fac9fb40bf9696514c5b480bf0d722d845b380c116c6514c5b485c716b21724063c3bf00250306a29936b16d102fea2989f316d102f6109862d04f2174c92040b1908a0462052d4472771026e04d8f7c814335b45e4409f8b92004a04dc5c717d217244f98bd500261d3c35b809b17e6223445786b917e20f145fa409b97aa004c9ca865517e101f609581630d0d01ee0a386bb035101e67f4804e80eb1da4559871c80e705c40b0406f800a5152036c27906321cc4317850d117212e2032c5e32241014644f883b0379013639090a8809300ec1c34045805e024400e8093046e1b7436b4017806e008c11b401596d60aaa009c013160e52243558c2280274eeca448c2300260a145f2803b19961b3c00287c516a6331418a896680272e6c0028b5327761cd436787510e62319435c8cc50426171c1118cba8023365c126400b8752535a000cff500163cb400080130392005c83380110c423b440269061008a1364729819503d61f9c902801520c601240364015802e419c0088ed1009a4184000804509b2394c02d80b307920054832842b0182118c2fb824c808b0144033804480a3004c00b90670c420054832851f0392022c028843b04761f8c96d4051809a41840288f6d00ca01bc024c01720c601240b287a08093005483284272456485400b906700163cb41ea8049299e38aa037c42b0b72509a032c01700223b44026906100b6023400990670c4207242fe801520ca002c79680010fce22040f581ef228e06540cb82f3015e3a3c7d99059055e0adc08393a7075e3dac2f24051802e004c83386210392019402892050fce4b6a028c00b1e5a03cc026906100a2004a032c00b1e5a03cc0269061002e004c8338621002a419428f854f11024814028d52d2662165c6079062809b005c00990670c420054832851f0392022c0058f2d0846136c05e8e2b009a127c249906b20c605941318f6d01e616a42cb85c710b60b341eb404d800a01342a58881110621543f4844d03d6045c5a5404580ca01147b64049818e004a022c1651c55004e834801520ca0114831806b0a3a0124028906700221e8424984991da21104830906b04ca098c82c902f002611d482f4013802a419404580130a92237cae1881480a341a40009144809341a40058f2d000201440248e2b007e01e43c7879b00de149c2aa84d909fe038a037c00b1e5a41a40248e2b007e01e43c687cb23f60054832804520c61474035808b00223b440398f6d01e607148e4886900de07740f18fb320be0f4c96f4073a0d20044768808d008a418c0058f2d009238ac01f80790f1a00040f0806f038e01d2037c08d002a419428e806b0116000443482cd0a6a0382024c0510002015403780111da201240ca8e53015e0b2c0a3404980de0044768805108820124022906300e63ecc0ee8535011a0054832851d00d6022c00080e1059a1eac3f480c880e70234000816500aa002c0b580731ca602cc1988b2f14ea45bc2e58a8319ad01ce0058f2d1eda03cc00a90650a3a01ac282807308ea417c12482b92b4e414a039c16b002a419428e806b001602fc0dc83bd00163cb47b680f30002361423a905f0572414c3b0814705ce2bf41ed916b2a7a16b430b82ac8023002c796819d002101be000805102ca149c2aa84ff00e501460378527002a419402290630a3a109c83080510fca1f043c7800b1e5a0134035808b000201e4715844124be0b340b28f6d01e6472403d808d01c21a3c0ee905f1f660f44914407b80de002c7969061009a0054832804520c6109c028878f00f238ac0b28073825e3b42037c01520ca0114831851d084e4184028878f00de11e4035808b20ce54a426d8e2b0dde19bc0058f2d009a005483282cd0a6a1bc435e81470c9621b2037c01520ca0114831842710b20146428800b1e5a013400a906500020144052906680a3214426d81d080930114831801520ca002c79685970b6a24d40508f6c808b43a49b580490b6214c424484350046000400580451e8e172c236955b22ba1874058816903ba3b444b9811c809343a42d885310912002c4a1936b0b950116298855a802b0054024809e802b01147688ff500163cb40ce8011002a418402680fb09b201ec71589090c6101267fa80451da2002c796819d0022148c000914f00fa) (ReplayFast.packedGroup 6 0x20c2e4800a8007025c00780051256000c489800b010a02243ed87f914a24dcc4d8400f8ee61dd452b400380161724002800f0006025c043808b010a027c49f892b11fa02fc051856303ce068204fc0a90016003c04b80ad0076171c04f80bb022e3e040fd8982815b02a40078097016202ec7c080ad134e0e0c4af40bb9406004c4d081eb0f123c32058c5c7001502b604380851eae3e043ec895f104620b204fc5c70305020e0018097010e021447f892b1eae2682007c00f012e00149c9892a801f020c0058097010e021419780a9001e25d41dd81d913423d5c08b87d9111642842e389a4801f1dd4005800f0152025c0438085135a02b441387dd1eae027a056c383105a027a007c08300161c7c0018735001e026c4b183bb28364e0c1f883230afa4f4c05882872b7a4fda007c083012e003c19786f900161c7c04b83bb1ed202b43ba8950815b506c2ed93d28153000c4838003012e1dd447f40838006020c0548775120d02a600585c90152021c0428005017e3d0c00940a98eea020a051c005126d020e0058003012e021c04288ff000a24ac53e883f0fba3d5c2e489a08007000c005c097137e1dcc5424003812e001400583bd0e3e000c2fb80ac8007020c001800b0dc21dd4043808b146a004c4e9919513d5020e002800b0e3e020a001c00b0e3e000c4d3800501071be44b540038006244c0058139000a021c0458085011224ac37c817713423bfc44f88a111161fe452889b10b8e1ae44d28c1111d9009601d908e8017000c04380890016009404181451f863e7c4748087011224bc4b78fc11f7218844d6891b05ea295a041c0250016000c0a287670112021c7de88e912de3e7c7dc8405014500960058003028a002c041852f0e3e00942f0827d03ba251c8ed82350da24f32012c08501124d2ca9181db07f600ec76c400b800a000c38f800b004a022c0438003001625bc7d48fc90146102c7e940a393721dc44d64083800a1c7c012c1ad035e02b2005c7350e3e022c04280891dc22cf4894800b2696251c895891f15d9002e042808b01123b8459e80a3217d000e38f808b010a022400180a9001600940418ee1167a4d2ca9194df020e00cc08790d9052d020e29780250152000c38f808311d21cd4193934b020e14ea041c00b01524eaa012c00b0152000c0438085011200940ee8b3d27563a92012c0a9001614d430e85c3000a0092005c6e100060214045808301123b84144828d167a002c0be80a90b8e52a2056c6f90ebd020e05480030a5e020c2698e8d051a23a40be830881530f240c040a380763bba001c3c90e3e00140ad8003000a05d405683c90e3e021c0458089004a17dcab8949d056a515c7df4025810e022c0128a350142004c05f8eff232e29f2012c0a3004a1dd44d34025810e022c0128efe81471dd44d04025804a1dd44954025914a210453e800f8eea25d2001c175014602b41e482990e3e003c00180bb0106021c045808903560094a2b8fbf05660abc0548fb11f92192c10b87f124a502a6041871f02ea00940bf85b2804b028c05483c90be6061c4b58025056a18541d883f301c105fe04183c9014606ac056808701160224a2b8fbf056a55c40bf41ab851a0ec41fa822c82ff021c045808928ae3efc7d482af1f9210444ce89a7134206ac4d94175835e0f2438f817f0ebd025e043808b010a05d40f181ef147e025c50c8eff114a1f7c0fe8995000a0f944a68f5725c624320fec08b010e05d40f181ef147e025c50c8eff114a210453e80051299025e0f1817503de28fc045809722361714518409782ea078c0f78097129a22944208a7d288e26520f7c00503dd07ee7f28a7c83df021c04285c70b9207bc49f8a1f139e280c2b09447130629f441d883f11161f749ff946b1eae28ec4f3838b120907be2e485c703d6229442081ef14fa511c0fd41ef83d6227c44b888b127624c449b85670bfe4ffc51581ef128907ee0f5889f112e222c4be897f12f2158c2ff93ff1456262c0f7d431149507ae043808b1dfe446c4ff41e382ea297c51a85c71446159c043808b000a175c05f88a5108229f4a23809a83b31be4a8341818e3e41340bfc0050df105d60438085000a05d40ec894d02fe265453e883d107e1fe443b87dd030224347ab81a30df22864089846d03c61c8c2f7915b1245078e21f808b010a02245288a6f09ce115c4fc4181800a25340bf899514fa20f446088770ff20214044818114de2944782892314fe0c0c4fc8f19150906061e180050e42056a0bfc005076e0f9440e81911462078c486818129023e640bf83b115fa1b5440d41e3929a021c04286f92a0e286408b889b1ead07660ec800526d9076600286f90e3e08540ec8771121507662e48087010a078c0d181d90fb1078e08b8771142907664458087010a068c3eb883714fa171ca23897d214225fa0bac005010e021452f80bf02ea241c0ec891b07821be4a8380130b8e045c7ab889b1445076600280bf02ea241c39a81d90b92021c0428013022e3d5c9d187d883b3084c32a8a4482eb1c7c00283c302b71be4826414b82ea02fa080c0a717b103c601d8351211a3f5493090c2808b2cec022402d867202fa008c033005a00d450d916f06e2076439080110202056c078803b06a2165c7b38faf02ce52dc0a58e230cb245548e990430f26)) (q (ReplayFast.packedGroup 6 0x352007d03501063d64772400b8022038c005802d001e30141f589e90ffe16d41bb400f80f20044017804f009a002c1c580050282003c390807b22e607da03dc52f014d01e6162804f003200b4007800b002200bc1c586df000a03ac03d807902ea021c35a81530d95021e043804d001e0044390804f0016033405380eb061a00bc06586df07164d1c117826f257219840bd40878022002c06680cb0ca21bc203dc0eb061a004431e86371716099c00886370c7a2e2c075830d0cb609ba016c04f00160044017838b00f605040168c2d010d01ee008815100f501e6390800500f200ac10f949f0b1e52aa043c141000a07da03dc00b009a036c234404f80160044017838b001e1c8402683b707ca50dc07d8e34801700441299447019e00440278409087e18e403c802f071600140269453070a1dac03d8087086e2e845bc81170015033e0028011005e0e2c373804f066618e403c80cf081210fc27e85390dbe0414323876b05ca004400294530dd218e4017838b001e1b7c0ba804d19a61d34473888906ce0d8c0808cc3157e05c407889728203080499d8ac881e305e425d40cf8e5a1ca45cf86a504022a52027c011043e00bc27e80111676013c63b8c7f002200bc02784fd167615e4634404f80222cec31c800f0e42001438e832d009e070c0408102809f003c008802f0e4218e4002871d065a527c81b8c7e805f033c0278c0507d600bc946841a809f00440279447019e050401640cf809a0044027944718e6003c39080050db218e44928a9904a60d72017c04d288e0504008804f043e001401793ed001e334c639874707fa00ec60283eb0ffe000426980f10cea0022017d44725c60fbc1f58d730022013c11783c3288e003c0268071044a097c0178759019e2a0c0908e7502d1033e0388261043e08bc0678721000a2d0c33240cf8e4200145e285f70f62198c32e8595293e52aa03dd453070a2a5a007c763288e003c38880cf00f503a6132841a80f70044026804f18e629cc03d841a819f0044007873d0e221d1c20d81cd00f71b6447682610cd5003e39f800506a60014026873d0e761cfc0a087270e9a23943a3876d0ed6514c2038a8f001e2d246bb8cfa805f06ec52981be8023040433886ab02020a2c602803b02ba051c00281f500220ca400b834104be122c09b401193d20fac39f804d00220c9406791b308d100460ae8747050a0044602802309160b840fa83eb0e7e00ecaa7807b247601540748a391eb5004617081f5005e27a41f58c050e7e0574092804d19a6553c27e83df0a72273406784692b9204440088aae819f07841bd402f93d20fac602815d024a0134002802f0122007404980cf1ac208dc23483290b6a060ca7e84731999060e01d81d082bb0404092804d0e910496080846b009a0fac3428c67296611a2053c00506ba135a026cf1f014e01341f58bde814f029c30b8615142215b2053c9e9009b029c0268bd8805b0834016404d809a1d1c09285ca829b0fac36441258e4209ec0c88b9d07de053409285f107160bec31b8c8c824b0494027414d8e7a268c7d181d51d5e2cd40c441258e7a1c84002835d0a5e134437e86e7031214e431f8a42805b0014016404d8bde067c2b78721000a10040c19447009a1984236812518a604ec1f783eb2362180c3b281fe8277098420d404d8bde048c2a98401030615bc09d804d08da059c62993cf04ea16ea09dc8ed009b1c842f784010cc628942c9865f08aa060c026819f000a31a409d815d04a624940a684cb0ad905762c98457041a00140a083951d5e057439f802d86a600140168a1c830715bc39082150cc6508a0c0d477002505fe397834c828b074c0a2417d916e33ba0a4c149185105de2b8925c820b0414027415182a20a14a454151872e103c0a888e7104200ec0bb804f041a490474d4177881e00ec0a888e71042013c106924102ee22243b58be717d651ac1724177881e18dc3a1815111ce208401d8079041a05dc0be8339067e0c440898c1902fe1b9c015417f82a2239c410820d00760cfc920874327da1dac54e8cd31f4105f6207803b02a2239c410863700f20834920817d0e421d0c110823328661c720bec15111ce227459d89a91302263433e897b084a1dbc2fe89e912ed05de0a888e71042103c31b8079007608349fd85f70c6e53ac35a950882a3054401d8a1c829b18e4117821f0e420fbc11687670ec602040b4814d29aa01d20bac72106fd040e08181528007000c3c0415b80064b0a0a2c00310b504e60018e188263000c4344107800647f205dc003244d02c6a2c8b50815b026c3b68126815320dc8c9817102623cc2051caef02d1027e109894f27dd025e0ed81dd2695022e044937319fd022604b8cfb0eea172404f80a302922a843b886ad0112022c25e8b128147027c2e48aa1000a2d7c6618c39162a1124455821322a222f444787eb159219c45d6831326d6171c6818cdf20dd027e04b8c39000a2d7c7928bad06262a842e48cc308924dac681862b0e62171c66f8e0a812f17240a48aa10ee2022c1df936b19f1022e3b885c719b902260028771017d00b63b688e7104200b2043c03b070a2eb2042c7711869020e81a8601053e40e2028c6830d7500b605f8b770059003e3b58c06801705c4a7a888b00a1000e00193710ed6000e002800f0006) (q (ReplayFast.packedGroup 6 0x2ffa0e6c04f16f5072e0278bc28387013c58841c18ade002a0dfc323016106f69208b33067d06ee3c1800a836311b40054153878617e40a941af8bca002a0d6c4450b7506ae1ca846c83430f0c97186f307de08b20cfc67f0d1202c20c9d0cd2192173c7e74151828605420c8cadf022e2c2a0c4ce070b9e39620a7c7590695000e001814e830f000c62e4185800606c20c1c003057d01d6001807482ff000c276417b8006488a0bcc003293905760018b2882af000c2de400d800600320a9c0031001054600183ce828f000c962414180060dca093c00310dd04960018e308207000c68e410180061fda07ec0030ba103de0018aaa81b7000c91640d78006181a06ac003279903460018a24819f000c10140cb80060af205dc00322b502c6001871c814f000c3af408b800620d2044c7d9034605c409340878be2002a042c00314f501563cd80b080a31a9c2dd40178a8a16ea005c0170016022c682400b8ee6002c0424017a916002e005801709021dac005403788961aa41ba400b802e002c682401781161dc49b9808919ed00560ba80068007035c00a87550e421c8c3a985bb002e36bc0298dab000636a41af86830b52369c83985b10a1236b40ab86211add000e6d5871f0b760054391806b0b9605942cb8d5f0006124c6d34003802a1d5439087570e461d4c02a8465083e059c131825d037a35f40008d6f009607cc0798002802f1c7c2dd80150eaa1c843ab87230ea6005c6d484950932369c6d581670b96059422f81bd0b2e35bc6af84d901a254b471b9168802f16ec00a80171b4e127c8b08daa802f005439087232afd00562dd8015010e099c3908723014e014469e837108be032c6a180151a6a1d5438f87530e4a4ff40308037085610b400b8d3f0a1e30941598519093243dc69b8d471a5a1aec69d866f007603f412085970382057c8888d2f0b423512028c0cb014e350c390871f0926127c69f80511a8d029e06587210e3e036c05d8db5092e029c6dc80511b7d02ee065801501b6363c3aa87210e3e1c8c3a9872508be0dc407b8db9093a36fc35d866f01764ff40308037085a005c2878c25056641246cc80d51ab102ee390871f019636fc35d866f002a363c05d80cf1afd03de390872308be032c00a8d8f01761d543a9842b1f0e4ff45c68d510c7635fa06dc0150942126c25280db1b2236241af8d8a81b7126c06587210e3e04043a586bb0cde036c3418db081b71d5439087230ea61c9422f837127fa01841138037085a005c2878c250566356c6ca8d5701ab48648e891ec819f3d2cac640bb8196021c6d08d390b76128424d84a51b3a367c1af8da2802b032c081801501aa021c1388dab0076036a00ac087002a040c06a8270802b033c08180cb010e036c01d8d9b04ae00ec6d7804f0e9607e437b80f7053202ec00a82b31b4a353c16984aa81ef1c7c3908d230eaa1c8c3a9872520124e046d385130411005613987250e3e1c8400a803b041a0f341f886c717fd02ee12b803b1b5e1bdc38f804f025a24e43928721002a092c0fc820d1b260b3c09283cd1cf6357c38f87211a4618ac01d83510eaa1d5c9c18bff2482489440f816b039603dc8c9817f19ea02ec9ad85170a361ed455041258076364c38587090e1e1d5c38f8753075a0dec6d28bff0732359caa787690326178436b40db83f2040c5c540cf8206032c04387570e3e1c9469c8d43019e351c37b80db03f234ec01d84150091036e06d80cf810e34e408187570e3e1c8c3a9872504ae34ec699803b223a34dc161829b05d60944027802100662b8409280ce826f013c5934125866e01c47ff41038d2e032c0818685290616ea088c49b0b75041625285ba8207040c06585bb093a129434b8db88207032c6a185bb09321a5c69f40cb8196040604387210e3e09c442386ba81b7021c13840cb8196035e38f872501b601243b880c88197035c69d8da700c2040412b8daf2afa032a080c0d71b4e34ec04387210e461c9413786b327fa1364068801705320d3a078c4a30b75035e06b80db01e1035e06b8d3b1b5203ee24b85ba81e31c8438f87230e4a09b435780e3889216ea06dc0871ec1035e04387210e3e035c137869703f23b4c01d80291b5d035e390871f00a10356390871f0d7503466d384ff1a9d029e251849f1a85021e04395a481230d5c8c140879746021c0488305061a0342043c08700762e8c3878757014d021e04380d50b7216d438640d581aa021c38484f281ab021c1278090819736a4063c49d0b75021e06a80910b76031c06980dd090e009c04340c79746103404885bb01aa205c6d580cb018d03565d180910e161c2412c82650d3636bc243880514da16ec390872300fe205c9358dab093e369a068c7090455033e38f872515c2504457d40cb9a76126c3418da8818f36bc6d584a51a7502c626c9168814f421c6ba40918e421c7c35d871f2772024438f87210eae267c30c802903ea14cc99f8165014d024638587530122024c06880d30dae1bc2053cdbf1a8e16eca419315094236da043cd3b1b56126c6d44003838a000a041c0b1017d01ee009877119a101e63258079028e101c9b5807b0ee2343c06385c719c901ee9b58d25030a171c679407980261dc466c404f8016522a026c73d0e6a172a017c0d722e100b6342905c8023348c08c8bff2722) (ReplayFast.packedGroup 6 0x491a006d3b9078208b41c9820d20aa0af41f682c1001a4e148a0826880e701cc064c0090442026410b4073838208dc4c78073000e002c00485c50aa608242c981671df6376c761823101e203ec31182231e123c0478386b521c501ce005821704421dc400481c1046e263c037822d27720ff40898115036210fc10484e910ea21ec432881305e60cdc15482a7059e09e417e8407055e1b9c0bb40718ce609fa00bc28f00a20ab2005c1d500161aac9dc400ba7720014005822d072600ec00c8073002e101c05f81e303b22ddc0e9827900e24b8c0f0809901920a9c406880b104620dc45687c71e621b14027816b0355032604c840704f20e4c106833708360bbca748aff054a3b6c003880b06aa0d5c4568ecf1d2a1b14361825b11ea03fc314866903564122038c1e3002e101c11683cd29ca20f43fc88c10a1a04b4038820d017b27f43ad8ba680e309e415382a301320bbc03881e08017002c09680bd078609541ec40bd802e101c11681d9000a02fc0ff800b025a167c0e980bd04f208040f1839303c20264064814b0cda209440f83d30ff2230441b82a71e621b14108820f096212bc0b640c983b2078c0f08099000a02fc02781c1046e263c179400b817a005c0398407045a076400280bf062a18bc32992ff022605ac064804f038208dca75800a81930f0c11d81b8817b005c0398407045a076400280bf04f20c540f184b3017a232c4688823108249249208f31022608340b5817103c20f0c33881d3019204b431782e30d820b4c2e281ee819351cc4fe40bd880e08b413c912480e708b40028017080e088c03980bf017a0762039c223002e101c116803b00e604b491c81d300da0762039c0050076005c20382230c5a08b41c9873b017e078c5bb81d904f208a42b4825511a2078440993e6802f001400b80c903fe1aac0d081e103b201cc111820903ca04d2039c1d903c6078404c8005017e1b9c4c4826d0dd204b42e2848f053a07ba00bd3b90d5608b4117831503b2005c111896705d9005e9dc822f03b2078c36c86e7025a005c37480731312078404c826d0b8a05740f78491053b154c104828f1e0109b60ec81e303c20264027801480e70f0c16b4017a77208bc0ff822d002e07bc2e293bb00e609b200bd3b9045e07fc0f1822d0ace005c136c1a103c1005e0ec8393013202a44388016845f001405f422d845a4ee200ac04d000a18e436c8989002908b6a2380ac802f005c6c084e5087e08c425684b30446101c2218c73081105de147812c82bb1714a82826d0b5205da0a8c087028d0436aa6933881df0b0c0c9829b0c2101d618582f480c30b0c3088111008b434c7e885cf219d000e82e86610006018400286e30b921f52001d05d0cc2018439c80030e320a72001d05d0cc2000c030873902a1000e0018005008a417412b822f04360f8415880a709f6120c077822c8007417433080610572000c9fe89cd0bea2cda001c45120ba198412b822f05720c944f787390e36000c1918005064e120c086815d0b8e4124163850f04fe0adc03a81688573417433080610e720a762e480d6818f0ae4063829d1c910ae615c8e4c86170c147218111218d0c16155829b1c890c0e1628f38801709fca36800a806f084c225833d27b2209c44780368603021c13d850885ff084c0374135801208c40378009042604d217dc223042e01bc10982f9067a1dc418981d285f3088c10a811927c6072a11ec217044201bc11e80ac852b408c86890eb20f2554484e42079d16081c14a42f7a056409c2e78faa85eb432c72480fb21a10bc6aba840685d74ee40f3813705d6076c04c82f113120bce10485531de10bc6178944703a10bc60f381370446084c9208825115e1b9c09682310bb10bb6373812c85d707f40d04049800a07f40d0804885cf0c6c1bb42e58c5e04b2171c62f2716246216bc23b014d0b4e2b193ba859b158c8c7945e85870b0c86b42cb83de0b263b881f8858b379407d8f3a858743742e78fd4857f08dc0d742bd860e4ee215cc11121bd0ade2939338856b021c13d8286856708d4112800a855f12a42dd42ad894e16ea155c4930b750a7624c85ba853712842dd4297893e16ea148c5490b750a3e23885ba851b1ab42dd428b8b9a15fa0c7c5cd031d0a262e691b48017179c00542878bd2002a13fc5eb001509f625f800a84f7131c00542758bc6002a139c5dd001509b6266800a84b3130c00542538c2e002a127c615001509262f0800a848b177c00542418af6002a11dc5f3001508de2f7800a846b15d400541a9835207ba119c6db068d006e59d801a82b319142c8410d821a05620bbc45502ed08be39c8bdc80371b6400d422b841a2d3c09640db800a036a0c1c1830915036e06d8464819f033c5c541cd862a0c4c0e6422997ae1da2112c6130015028605f92bb014106ae26c84ad0966002c62b81aa809f013cac04223809e2ce2044c04f0111004602780108443013c34c406f809e01ba10fc04f0d9904b6027812c842f013c2644215809e4e42105c04f27190826027855883cb013c0f24203809e3d92100c04f14b507fe0278a6083fb013c54341fb809e0e3a0fcc04f19e907de0278bec83df013c67441eb809e2d720f3c04f1971078e0278cb283c3013c56941db809e2b720ecc04f164107560278d1883a7013c5db41d1809e)))) (q (q (ReplayFast.packedGroup 6 0x141c27c80ee81f3034c13e81af04822f2a047c0090786107482e825b04c20fa420b82df12ca023c23340d18012034439a8655000a0ecc05f40d1800a02fc3b8800901aa1adc002804f16aa038c0648b5b0ac2160c44688bb01a22dc4397828f0c5619da06ac9f30011034600480050d3a0634146890316e103262e38008818f55142818552817b4dac00440bb95aa2a4458b8a9c814b002418686ab14da187c04b80a4815b144c285875b015314bc57440a580e203ec14a8fe681331eec20d4091a886154a044d0f90b9e3f8200bc017032501ce14d811120e101c671c8e331bf64bc4706406f80de397473782ab1cc901be037829b022243d2037d0fd01f64412027c5c90011013606390d5020a4342022c903001100aea1880088053021c13f401b902e307a00bc61101f60112008c53f021a4c2c99c400b8d6e00269dc800b002200242c580a50012002c2fa8147002e101c00280110e76088c316802904060a34037831503aa04dc10a801b04f222d4405881f116208a452892370f8e0e342fe829703b606743134029844600a417f800b001217d40a382168053002400585f5028e085c00b8407044615ac45a80ad003722b400b8569080d005e3738011a88e005c203812d001600242fa8147071a00440158457024630b436f8113026608341c8813b095a0fac03781cd067a209446089188023005c004800b0bea051c002812d044600a40a6804d087e006c0898011042e04b403782ff039a0f8a026c407047a282200dc00b0b8a005c004814d023a00a411185f5028e04b40d8806f039a01c200bc0170db6002200bc00900161714027848d025a001400d822300521aec00b803b050a435414781eb03f207dc18a89671e4a070a00bc00b0012006c35d8029044617d42e2812d000a04745e280d1028e01bc0e6823300e2070413d8017009a094c01983a1081a2e2c1344071842e002c2e282132136159c165401784f6005a027c00b0b8a0564004404d846e01c200bc1c1057d002e03780a5011201cc048832f0016013c026800900760c549dc86ab03b2005c374954d080e0f34a72883b107a208c46082fb067a1434115401780e64ee435581d90016013c0ff8013009a002418a80990ed229241e683ed061a020495c855d0152005c41d88231ef60cf42af820d035e211c13d86f0802f0c5492394e5002d02a6039800b009e004c110800905a605c4260883b107e222c3ee88a30b12068c77f843f08f902660398091065e4ee4355803b03a6002c0278013044201342fe809905a605c46a585d5079a0d5c1ac889f082e025451b88230eb6077c0ee862905f605d47854099844a172a04ac03b08b902469dd80730726002c1978009009a0884027814b01ea207c4138087106e223c00690a103dd002e00593b928ce19c40e680910ee24ee4004838b0446054c203862d010a013404a81d88123519c044c09b00e71dc4005d3b9288e02240ed81d100124e249dc80050232002c1e0815102e20ee464a9246801707440028119062a022410f804d03b600249c481370016101c13c8073214207e40488171077255d2048c087044a0acc11a82290ed23a0c31480d480e7002c2039389001207540e8808903b60014026821f0132088c09b8119062a221c4488837112601cc41494e5010e547c1e6800d00761da40fc81cb0bfa1584048400b80124e240ea81d10112076c002821f0132088c09b81190152221c039800b0b9502a60028089043e00249c490a103f246740054099826e046410a87c7104a207c41388c123261f7444785692142370c203800b03f102260e88009277217e40448223000a01340a38119026e054c18a84070c5a025613c825504510226004838b277101ce41b856302e202a4178406d851e01462d5835b0cf501260438286806f0144036401782d60ad42034015a2e2218c00b400d844a0034159400b844a06ea004c00b0ee20022006c2db0ed100260048015080e08b40028119062a4ee46378073026d002600a8407001a00249c48561045a001408c83152772076c105878b2142104c1068887111e00ec41b81cb0fc218b43178223025a1aac4fe81370eb63254a724015801a00249c4800502324ee41168037041642842098891007620a435582fb0192005201bc005277204643558048801b4ee4355800d00de002c3b880bb032a08b418a800903ce082c09b9389013202242038015006e088a044c1e7017604dc04c80092712065410581fd045a0c54002804d277209e404492490f8e00ec10681cb012a0be405e812c812b1cc431782290bfa08940b882cc81130024026822d0726207c411883701120254a7240bb80161dc411080490176101a024c04905d502ee1108217045a0c54039c27900e50256112944480e74ee41e1822d0012013412a83d905ca08a2006c2c90015002600585c5059200249dc867118de09da004c00b045a01bc18a800d0bfe159c03980090ee2088410b8f751a9a2eec44f8407112e0bac01d8091039501ce037800d2772002c2ff822d062a08846a683cd20a90036116806f062a4ee411b81c100e60f0412681790176088c203862d041200241108231012a13a443a88b3281e193c106800d0d3a35a415d8270812b4ee41e0824d044605e4203862d045a0c5404a800d01f2503c45f883b105241543e383cd0336) (q (ReplayFast.packedGroup 6 0x360c06d9537171602e2006c00900ae1cd401b8655009e511c01d800d00a2008c00f837101b6016c1c480970315007e00480570e6a00dc355803b0046171c02e923b00b20c340578169003e04a202cc00900461aac91d803726d600ec03680af00420164102406d8012008c355923b0b8e015c39a80370caa4dac01d800517be05a457780330742026202ec03700ba511c355803b003201b418694ee80bb002402b87350caa4dac0068051288e008c0388389012e01740c5810f0dd2040a038c009006e4dac01d86ab004635a49f680b715fe008404c405d80121cd401b865526d6511c355803b0032001401180970316025401983a107da2e2c233405780121cd401b865526d6013ca2386ab00760064002800d00460ff46ad816302ce34042e3848d00ae017404c94e717160b840fa830d282e01b4038807301c2187c0528a4903ba439483a8fe10506425a039c0dd0a5e41fc32085a71dee03ec11f815480db02b4285875d0151015e002804f00d900de004936b001227cc35c80090b8e00244f9869d00a2015c01b802301a2013ca238005037a2094457807900e601da03cc0d1009e045c66a90a300f501ce02786ab004600140b3807307424d6203bc00924aa008c068805100ae013ca238005006e06f4413888f13e63cec794834304c60b143f54037801227cc00686ab00ae0144a2380770b8e00dc040816701d23cfc1f58d730a52284201bc05100ae1aac03b820d00e600da03bc0d1000a013c08b8191042601ea039d255009e003401180051ab6340417a8553102e030c0138b93013201b60108033027d00de0279255001a015c028944701a23cfc1628de506063cec2a984ff068613640038219069e084c5fc400d801227cc35c8009006e0664038806d001a013c02b85c7017a0d0c92a944717ce1aac58589f30d3a034403d82130d2a40ec1318304805b19640ba400d8012015c068805113e61a74a2381170dfe0034381870506220c5421b85850182223411c802d117619e45fe400d80120344028811700ae511c4f981d70676038c40f8827106e223c8ce90a1010e1ae4004873501a22fe40068cea80db00242e380090e6a015c32a936b01a2013ca23803b0d5601444f9869d00da2c2c5d08cbf0686335403d87330b8101b6068803b086e01b45758beb043a2fe2036c00901a2045c9b5806d161e05f42238cea80db0024068811726d600ec3c585612142223444388bb112601cc5dc8d1b0e6601b2039c213164a5614573407180121aac02b8051009e511c39a80d1160a328c5f083150caa171c65a821d194d014600489f30d3a008c028805700e21ae456a4071809e2afc2b080d101c638148b88079111a221c457915115163c943738a972b0a2b62028c0090b8e00dc011805080df4dcc00440578ee200da028c771158900de00480d1009e511c04d83150046004c4f9869d0e6a4dac32a8037007601bc08b86ab00ae038c6838baf0e62171c0d48561051e161444688871176224c0284057801203440278013000a00ec34e87eb06ca223444388bb11262b9402b8d070e62171c0d4856100d9015e068821300ad01be004804f00262b445678acd01c6171c0178ac2806f002439a865526d600dc068944701360c54011806f15a22b3c56689670d56015a037c009009e004c39a80d101ea086421f80e3035a32b436d830104f6021c031c6e9012100de3558009288e026c01189f300c61ae4004804f002603445668d0b1632342408b936b1a0e18bc329803b006e2eba031c0d10d3a013c03c805704f2084c13540578012013c00980d115122c7c08b936b1636038c64e403d8d720022011c3c3083a008c13080d480470f0c20e830700120f0c20e802304ca27ca011c009009e4dac01186b90f8a0b74280811a8047002412a85c700ae01bc2a9936b0786105c20e8023032a013c1fe845f007a01d48608b4700c601c47759011219a183c6984071853601c2031ce4b1c46384c0318dd303920d22038ce4921ba031c80b403d801209542e3936b032a0ff401d84e302c600f4038807301f6010c03b9255204501de03b932503923e72039c03b1cde376c7148dfb1c36072430781e90f0e1f9c14f88311c7207ec88e835b1c6501c601d800507fa0a6c14b8071123a37246e58ddf1bba371412d86211b9a0d6c57240718f3a1e7c41887e903f601c470e8ded04b6168a038c1ed03d207146fe403d81a20ff4038803d1baa389472e8e150c1e072431087871f36084c2b9403d80e6010401e8ec680e7044401d92b70f1e1e4c3cd87e9106607ec0398f5f203a3af41ad90c1032e06cc04e4073a64a49647c840719cb6407c7c780d92095015e03783c3082e10740118009003e0f0c20b85c7025605a4579824315dd008e00480e501664a5400f802300ae4dac2a98071007601d42e3848c80e300242e380a280df0f0c20b83ef0012022c637808f00320e2c407825526d60f0c20b841d05be26dc14980ab0b8e17e40ca804f07fa038439a89f303ea495429780db04c2096c132806f015a01d40f881630242069c07c807300e20bdc04480c78392166a039c0c7031201cc08890471f163f74020907a818f0a6c1558e610b9e3822047c00904aa0f0c20b841d05be31bc4db8293011602ac2fc803b0e7241741f4826104b609945ee9137011e03e41449545018e) (ReplayFast.packedGroup 6 0xbc0278035000a002c05780410066057c0d29257005601d4065806300f201dc0108011051e1cbc8c686212039002e06a8015001600d401b80398fa22bbc051403381aa025400a80bd009e43b4057804129e6057c0d2810906e202c48c08039267202dc07283dd0a15002e00a800b15662bbc1748033021609440cf80d48017011c0058045008f005402387d10145011e0198b8a806f001401e83a104cd00d60b28014805f1234247803501ba057a00ac06f0029008603d806d005e013200ac059002a00843b985c5017100860108005002a017402c80c9006e00ac029816902261dcc0638ba916b6461c65f4037806e5212010c08f017a0014023802b102e06dc02980210166015403981688043011c0158553010e014c0db80bd011e0014045810100d205a40398055030e04fc9ac80210409011e00a8059008e1dcc0648ce6808f005402e8059019200de0cc8291004e035434e800508b22ea465f8ceb194e0c4c315809f01c62c3c0eb80851589009e00280c9018e0a44025401580ba016400285970e5e0a3c01b80150056013c031804b052201c401380470bfa0192025c005009e02fc0258383019d01c600282910bfe009c032d18d01c62db41c18bb880c7001402780830706033c02581991729011e0518005002a013c04780bd010e018c05580b501160404066852f035e0904032850b008e50640b44065809e023c0028073083205a2031c0870db600e413d82b51b0604bc0ab4015806e165c06a8059000a14dc0278014806f02f42cb925500ba0a3c02c803700c607d4032406380ba0a3c05e859724aa035401b805900c60994032c411214d018e027808f000a05a4039807480bb016405e877502c1016602c80c900f1016605e801f017a016403d877100b90166027805780ee00bc036877100e101562a980870db609ec031402f8ac2001431580e3005e45c403293f5110d007e02c8057009e01dc00f805480d303b403440cb819603441c18bb105222ef2068c05d052201ea067c29100262e9400f8bae819702fc1488b7080972ed41c1804a818f01e40638ba8815702ac06e80b4818f0e0c5ad40898ee60222060ce130222404a05dc55b034a333a05cc17300f100b66ad802d1a0101ce02f8371027e117c04580da802301dc07181ad00e5003605c80be80130034008400380060022050c00d014102e60069356812f025c00440b7801a10a205ac0b5001102ce0068d16815f00343d940ad801a2972055c00d0a7d02a62df8008814b516c00440a3a696002204ec00d271d026600683ca812b1d3c00440918e720022047c735001102260068aa480f7003461f4079801a04f203bc00d029101ce0068c1680e30034623406d801a30f2034c00d061d01960068b4080bb00346254059801a2e1a02bc00d170901560068b8880a3003457c404d801a2e0a025c00d1885010e00685b28083003446b402b80120104002802b13e617242e380158eea002401d80bf00261adc9b9838317622ed45d78ba501c60052020c009001a17242e38149027a02f40208771187e4dcc00a80e318790106004800d0b8e02f42e48149027a1584015803b000a2d045c48c4b26e60c4c3998c470c56038c70540398db60c02015c009000a172401c804b008200ac021905d05ea1ae43598d832012000c28280ca808701440044041801200e4020804d1c910106004802b2156010400082d1009600e42e385c920ba1adc113848f21d2432c28a90dd0086056c0e490168097002402580518072013613189f280970024015804b008200e42e385c9000a3924137874f0d6e1ae424780750d6606146c193fd201213645bf829902020d3c2828ef08057002401c85c70b92097c1308e4921be013407890cb28c210ac01593fc80970034004851501ba037c01c85c70b920014855804b21860fec39a89f326e61adc131925500ea1acc6c19537030a04041d289e28097010400082d100d2012c09881070f1a0b647c1816502c639248788f3e8097071c80b4041801200e412b89f28073002402890d7207e00e40f985c713e61adc92a90d1008205940b382651f063cfc80b90ab038a012c07982d102dd010600487350b8e27cc35b925526e6014481f803904721724724826700ea0104170845f06e2003426c8e4921ae4344213851d256e1e34427894b096e1af4666954f019a037429a8281010a54e40304051801200e42e385c9229e27cc9b980511c9201d4425842d202e3bc43e4803f1e7d014600486b70b8e453c868809302ca059c04082651f063cfc85580f305a2289c846811f2186258486e85210b42051201cc009000200e412e89f28073002481f85c91c9201443a7825b0d6e1ae485592730f1a1e3c427879b00aa434403a837108be360c26c8a331de2023402d884b0072050c06b90d7083e147425b80cf0d7a092c1b4954e80ab00242e3925480a3002472485c720ba01344818196807f002401f86b9256e117c02a878e806f49541479012804f0034002814916aa0e0c5d04023801a060200fc0e3005d006605d8a8a801b002401180050e6a511c02886ab006e00ec00c936b0caa015c0068553102e009c00f85290ab64ae42ae818301d6039c2888059031e019413d810280b32f446bc80fb1b8d007e004804f288e1aac01b803b0032003440b80270e6a19549b589f3000a))) (q (ReplayFast.packedGroup 5 0x942e78fba801f0b54918400d8022013c1b8845f087e003c043800d0a5e093c0d786e90abe010c06a869d013a3814011400d812e004402783710012003400b93d30315005e0068011009e117c1b8800f010e360c0458085002e06bc38b80bd16fa02d200bc011009e117c0068371001e002413d80a901690036008804f08be0dc400782450019003e04b8289011654e2006c0111e8e013c22f80870492005c05e80090076013c008843108321214048871901ae016c0bd80fd012e117c26c83711b060d4432486db0a1e07d405d816906de1b4c007801d000e06540c58393001a3cec79b8f3d1e66147409c400d8046001408b800c800f004406a80090076001c00d8e41007e3ba200ec0090076116a00dc00900760074404801b1c45007600880d5001200ec71d803f1dc9006e004803b101248046e94007801200ec79b8f29000e3c749008f32802f013c124801108be3d1c0b583711b06004c0048091007600140df80b1259202148048b7d017a00541d1954f079a0da40a081690226028405d8009007600ac31280c0802b0354004816504ba0204173401380220074018806f009e1192008c009007600440468093018a034c061855b00562d1c4f6829113ed004606480d50b520024008803b002a01d42a981f5017a007c06680e7002e006c05d836f048e05a40898013029e231c51382c08027013c00483f1002600ec1ed800f004d004e004803b000a02fc0098d410135006e00b80090076005403a801f01ce033405e81f50aa600441f8804f0192024402a8087016a006c103800f0042144436f80bb06de05a4089802700262c7c58d8b19161a038c1cf40278eea1dc4028402180120244002817f04b2092404c8e7d00fa06d200dc08700120fdc1f88091118e0b041398124802f00443b380090076005403a801f01ce024405e80d50022095c5ee80cd0aa60fc41fc80c9009e02d402a86db0512005c26283dd0436006c1458126803f002401d801500ea0044294831a803700241f880c9009e00140b481410516021c0538511013209d40da40158022059406a8009012201fc040825d0636281c424837d0a5e10f4056401181920354004803b0b5202f4008807502ca09741bb4011814603240048091036e205c15b80552a9d002e004803b00ce01ac7bf40098192035404a8015017a00d4027816321da00f40058011102e006ca79810906e202c48c08fdb00120152008c01501aa00f402780bd005e00d4015801100ea0dc401c401181aa00f40088005017a032c01380788023001405e80cb01aa00f400887750095004600280bd0196013c02b801e8017035401e8015017a) (q (ReplayFast.packedGroup 3 0x77c008800502c600040068013087e035434e803b05c207d412d830901c200ac1e380e5036a25cc00c82910111000e0648009001e212400583f9002202a498a8001001a013c22f80130076005400b80292672018427f81f5000602ea00bc01300020054004800b0636004402783711b063a7c0b4400f80160044027800901220da407e8a8d01a9002e00480010022013c1b88d8308be004c06a8091000a0dec1bb832304ba1ffc36d816900be00b404283de800314d400480a507e214bc0068011009e360c22f86e92a96012429480d5014a03740668ab10a5e1454004803b06a201840b2825d0016073c000800f2116) (ReplayFast.packedGroup 2 0xd5007a002c00280110006058c006804f08be1364004809100760004133836d06de035c02d8973000e3fc475c801d0542401a005c0090122000c0ef800d0022013c1b88d8308be004c07b89ef0e360dac01480a30b6a0432002c1650005000600480910006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37084 : (runProg 6 (evenMask 217) (s37084,get4 s37084 0) p37084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h64 h76 h80 h84 h92 h100 h108 h112 h119 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37084 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z7427 u80 80),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4558,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1612,(R Z5587 u100 100),Z1612,Z1612⟩,⟨Z2403,Z6767,Z2403,Z2403⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3691,Z7621,(R u84 (R u76 Z184 76) 84)⟩,⟨Z1047,Z4716,Z1047,Z1047⟩,⟨Z1802,(R Z5685 u100 100),Z1802,Z1802⟩,⟨(R u119 Z2644 119),Z6890,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u65 Z418 65),Z4072,Z7815,(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R (R Z5251 u100 100) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1965,Z5826,Z1965,Z1965⟩,⟨(R u57 Z2945 57),Z7017,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z635,Z4388,Z635,Z635⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨Z2136,Z6390,Z2136,Z2136⟩,⟨Z3323,(R Z7251 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7466 u80 80),(R u65 Z22 65)⟩,⟨Z897,(R Z4594 u112 112),Z897,Z897⟩,⟨(R u1 Z1663 1),Z5609,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6795,Z2463,Z2463⟩⟩,⟨⟨(R Z271 u8 8),Z3738,Z7675,(R Z271 u8 8)⟩,⟨Z1088,(R Z4979 u100 100),Z1088,Z1088⟩,⟨Z1831,(R Z5710 u112 112),Z1831,Z1831⟩,⟨Z2668,Z6918,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z467 76),(R Z4244 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1271 121),(R Z5296 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1995 7),Z5858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7074 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4431,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5470 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2207,Z6514,Z2207,Z2207⟩,⟨Z3378,(R (R Z7297 u80 80) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R Z7528 u92 92),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z4644,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1717,(R Z5634 u112 112),Z1717,Z1717⟩,⟨(R u121 Z2547 121),(R Z6839 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3784,(R Z7735 u92 92),(R u7 Z316 7)⟩,⟨Z1123,Z5019,Z1123,Z1123⟩,⟨Z1900,Z5759,Z1900,Z1900⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6940 u80 80),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z493,(R Z4287 u112 112),Z493,Z493⟩,⟨Z1319,(R Z5349 u120 120),Z1319,Z1319⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨(R u121 Z3058 121),Z7139,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨(R u126 Z1541 126),(R Z5503 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2241,Z6702,Z2241,Z2241⟩,⟨Z3424,Z7338,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R Z7589 u92 92),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),(R Z4668 u112 112),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1760 u100 100),(R Z5661 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2602,Z6863,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z333 71),Z3841,Z7769,(R u71 Z333 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5206,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1937,(R Z5796 u112 112),Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6976,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4342 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1358,(R Z5397 u112 112),Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z6198,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z7196 u80 80),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4504 u100 100) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1579 u63 63),(R Z5539 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2336,Z6732,Z2336,Z2336⟩,⟨Z3467,Z7372,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R Z7437 u80 80),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4564 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1616 64),(R (R Z5591 u100 100) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2423,Z6772,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3708,Z7637,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z4930 u112 112),Z1054,Z1054⟩,⟨(R Z1813 u100 100),(R (R (R Z5690 u100 100) u112 112) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2648,Z6894,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z427 65),(R Z4096 u112 112),Z7830,(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5271,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1971,(R Z5839 u112 112),Z1971,Z1971⟩,⟨(R u121 Z2949 121),Z7029,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z644,Z4398,Z644,Z644⟩,⟨Z1407,(R Z5440 u120 120),Z1407,Z1407⟩,⟨(R (R Z2161 u46 46) u58 58),Z6418,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3331,Z7260,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,(R Z7476 u80 80),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),Z4600,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1680,(R Z5614 u120 120),Z1680,Z1680⟩,⟨Z2507,Z6801,Z2507,Z2507⟩⟩,⟨⟨Z290,Z3753,(R Z7691 u92 92),Z290⟩,⟨(R (R Z1102 u30 30) u54 54),Z4989,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1840 u44 44),Z5723,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2674,(R Z6922 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z476,Z4262,Z476,Z476⟩,⟨(R u121 Z1279 121),Z5314,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5866 u120 120),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z3020 57),(R Z7085 u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z684,Z4440,Z684,Z684⟩,⟨Z1487,(R Z5478 u120 120),Z1487,Z1487⟩,⟨(R Z2212 u44 44),(R Z6542 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,(R Z7301 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3610,Z7540,(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R Z4654 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1726,Z5641,Z1726,Z1726⟩,⟨Z2556,(R Z6843 u92 92),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z320 71),Z3801,(R Z7742 u92 92),(R u71 Z320 71)⟩,⟨Z1127,(R Z5033 u120 120),Z1127,Z1127⟩,⟨Z1908,(R Z5770 u112 112),Z1908,Z1908⟩,⟨(R u119 Z2746 119),Z6952,(R u119 Z2746 119),(R u119 Z2746 119)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4304 u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1337 u92 92),(R Z5354 u100 100),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2047,Z6030,Z2047,Z2047⟩,⟨(R u64 Z3076 64),Z7156,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4477 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),(R Z5514 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6716 u80 80),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3430,Z7347,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R Z7594 u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4683 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1765,(R Z5667 u100 100),Z1765,Z1765⟩,⟨Z2610,Z6869,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z366 71),Z3861,Z7776,(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),Z5220,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5800 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 (R u119 Z2865 119) 127),(R Z6992 u92 92),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4348,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1378,(R Z5401 u112 112),Z1378,Z1378⟩,⟨(R u57 Z2100 57),Z6270,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7209,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4524,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1585,(R Z5552 u112 112),Z1585,Z1585⟩,⟨(R Z2345 u125 125),Z6746,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3472,Z7383,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3533,(R (R Z7445 u80 80) u92 92),(R u1 Z14 1)⟩,⟨Z881,Z4576,Z881,Z881⟩,⟨(R u64 Z1626 64),(R Z5596 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2438,(R Z6780 u80 80),Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3715,(R Z7650 u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z4949 u120 120),Z1072,Z1072⟩,⟨Z1817,(R (R Z5695 u100 100) u120 120),Z1817,Z1817⟩,⟨Z2655,Z6899,Z2655,Z2655⟩⟩,⟨⟨Z436,Z4200,Z7846,Z436⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨Z1975,(R (R Z5844 u112 112) u120 120),Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R Z7058 u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z650,(R Z4412 u120 120),Z650,Z650⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5451 u100 100) u120 120),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u108 Z2173 108),Z6442,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3353,Z7269,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3583,Z7495,(R u65 Z30 65)⟩,⟨Z908,Z4615,Z908,Z908⟩,⟨(R u65 Z1695 65),(R Z5622 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),Z6812,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z295,Z3758,Z7699,Z295⟩,⟨Z1107,(R (R Z4999 u100 100) u120 120),Z1107,Z1107⟩,⟨Z1877,(R (R Z5735 u112 112) u120 120),Z1877,Z1877⟩,⟨Z2683,Z6926,Z2683,Z2683⟩⟩,⟨⟨(R u76 Z480 76),(R Z4267 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1290,(R Z5324 u120 120),Z1290,Z1290⟩,⟨(R u71 Z2021 71),(R Z5970 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z7112,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z695,Z4447,Z695,Z695⟩,⟨(R Z1497 u125 125),(R Z5489 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2220 108),Z6602,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3408,Z7314,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3627,Z7554,(R u65 Z62 65)⟩,⟨Z969,(R Z4659 u112 112),Z969,Z969⟩,⟨Z1743,(R Z5650 u120 120),Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),Z6849,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3809,(R Z7749 u92 92),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5039 u112 112) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1920,(R Z5776 u120 120),Z1920,Z1920⟩,⟨(R u119 Z2757 119),(R Z6961 u92 92),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u76 Z522 76),Z4319,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R Z5370 u120 120),Z1341,Z1341⟩,⟨(R Z2055 u8 8),Z6082,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7165,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4486 u100 100) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1558,(R Z5522 u100 100),Z1558,Z1558⟩,⟨Z2313,Z6720,Z2313,Z2313⟩,⟨Z3446,(R Z7355 u92 92),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3671,Z7605,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4688,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1773,(R Z5672 u100 100),Z1773,Z1773⟩,⟨Z2623,Z6876,Z2623,Z2623⟩⟩,⟨⟨Z387,Z3875,Z7797,Z387⟩,⟨Z1184,Z5237,Z1184,Z1184⟩,⟨Z1954,Z5809,Z1954,Z1954⟩,⟨(R (R u119 Z2874 119) u120 120),(R Z6996 u92 92),(R (R u119 Z2874 119) u120 120),(R (R u119 Z2874 119) u120 120)⟩⟩,⟨⟨Z609,(R Z4360 u120 120),Z609,Z609⟩,⟨Z1385,(R Z5409 u120 120),Z1385,Z1385⟩,⟨(R u121 Z2117 121),(R Z6318 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7221,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z811,Z4532,Z811,Z811⟩,⟨(R u127 Z1592 127),(R Z5566 u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2382 126),Z6752,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,(R (R Z7401 u80 80) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R (R Z7450 u80 80) u92 92),(R u1 Z18 1)⟩,⟨(R Z888 u20 20),Z4583,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5604,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u127 Z2444 127),(R Z6787 u80 80),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z267,Z3722,Z7665,Z267⟩,⟨Z1076,Z4964,Z1076,Z1076⟩,⟨Z1824,(R Z5700 u100 100),Z1824,Z1824⟩,⟨Z2659,Z6909,Z2659,Z2659⟩⟩,⟨⟨Z460,Z4224,Z460,Z460⟩,⟨(R u57 Z1248 57),(R Z5292 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1984 7),(R (R Z5850 u112 112) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7062,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R Z4422 u100 100),Z654,Z654⟩,⟨Z1461,Z5464,Z1461,Z1461⟩,⟨Z2200,Z6474,Z2200,Z2200⟩,⟨Z3372,Z7280,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7512 u92 92),(R u65 Z34 65)⟩,⟨Z917,Z4626,Z917,Z917⟩,⟨(R u65 Z1703 65),(R Z5629 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z6824,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3778,Z7712,(R u7 Z308 7)⟩,⟨Z1116,(R Z5009 u120 120),Z1116,Z1116⟩,⟨Z1895,(R Z5750 u120 120),Z1895,Z1895⟩,⟨(R u84 Z2707 84),(R (R Z6936 u80 80) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z484,Z4278,Z484,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),Z5344,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2032,Z5986,Z2032,Z2032⟩,⟨(R u121 Z3048 121),(R Z7129 u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4459 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1533 126),(R Z5496 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2224 108),Z6634,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7578 u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R (R Z4664 u112 112) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1756,(R Z5657 u100 100),Z1756,Z1756⟩,⟨Z2589,Z6857,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z329 71),Z3835,(R Z7756 u92 92),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5048 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1924,(R Z5783 u120 120),Z1924,Z1924⟩,⟨(R u126 Z2803 126),(R Z6972 u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4332,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1348,(R Z5383 u112 112),Z1348,Z1348⟩,⟨(R (R Z2080 u112 112) u120 120),Z6150,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u126 Z3207 126),Z7185,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4492 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1575 u63 63),(R Z5527 u100 100),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2323,Z6725,Z2323,Z2323⟩,⟨Z3454,(R Z7360 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3677,Z7613,(R (R Z163 u8 8) u12 12)⟩,⟨Z1032,(R Z4700 u120 120),Z1032,Z1032⟩,⟨Z1788,(R (R Z5680 u100 100) u112 112),Z1788,Z1788⟩,⟨(R Z2635 u55 55),(R Z6886 u80 80),(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u1 Z401 1),Z3966,Z7803,(R u1 Z401 1)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5244 u120 120),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z1960,(R Z5818 u112 112),Z1960,Z1960⟩,⟨(R u64 Z2898 64),Z7010,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z624,(R Z4375 u100 100),Z624,Z624⟩,⟨(R Z1389 u92 92),(R Z5428 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z7235,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z4547,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1598 127),(R Z5574 u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2394 126),Z6758,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R Z7416 u80 80),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R Z7428 u80 80),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4559,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 Z1613 64),(R Z5588 u100 100),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2406,(R Z6769 u92 92),Z2406,Z2406⟩⟩,⟨⟨Z194,Z3692,Z7624,Z194⟩,⟨Z1048,(R Z4722 u120 120),Z1048,Z1048⟩,⟨Z1803,(R (R Z5687 u100 100) u112 112),Z1803,Z1803⟩,⟨(R u119 Z2645 119),(R Z6891 u92 92),(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4084,Z7818,(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5255 u100 100) u120 120),Z1210,Z1210⟩,⟨Z1966,(R Z5829 u120 120),Z1966,Z1966⟩,⟨(R u57 Z2946 57),Z7022,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z637,Z4391,Z637,Z637⟩,⟨Z1395,(R Z5436 u112 112),Z1395,Z1395⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6394,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3325,(R Z7252 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3566,(R Z7469 u80 80),(R u65 Z23 65)⟩,⟨Z899,(R Z4595 u112 112),Z899,Z899⟩,⟨(R u1 Z1666 1),(R Z5610 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2464 64),(R Z6796 u92 92),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z287,Z3739,Z7676,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),Z4981,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1834,(R Z5714 u120 120),Z1834,Z1834⟩,⟨Z2669,Z6919,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z469 76),Z4247,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1274 121),Z5301,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2007 71),(R Z5860 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7075 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4434,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,Z5471,Z1475,Z1475⟩,⟨Z2208,Z6526,Z2208,Z2208⟩,⟨Z3380,(R Z7298 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3606,(R Z7529 u92 92),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z4650 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1720,(R (R Z5635 u112 112) u120 120),Z1720,Z1720⟩,⟨(R u121 Z2548 121),(R Z6840 u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3786,(R Z7736 u92 92),(R (R u7 Z317 7) u8 8)⟩,⟨Z1124,(R Z5022 u112 112),Z1124,Z1124⟩,⟨Z1902,(R Z5765 u120 120),Z1902,Z1902⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6941 u80 80),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z509,Z4290,Z509,Z509⟩,⟨Z1320,Z5350,Z1320,Z1320⟩,⟨Z2041,Z6010,Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z7146,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4470 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R Z5506 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2271 108),Z6713,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3425,Z7340,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3653,(R Z7590 u92 92),Z88⟩,⟨(R u84 Z1012 84),Z4674,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1761 u100 100),(R Z5664 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2605,Z6864,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z361 71),Z3854,Z7770,(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5209,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5797 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z6977,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4343 u112 112),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1359,(R Z5398 u112 112),Z1359,Z1359⟩,⟨(R u57 Z2089 57),Z6210,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7197 u80 80),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4514,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1580,Z5540,Z1580,Z1580⟩,⟨Z2339,(R Z6733 u80 80),Z2339,Z2339⟩,⟨Z3469,Z7375,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3527,(R Z7438 u80 80),(R u1 Z11 1)⟩,⟨Z859,Z4566,Z859,Z859⟩,⟨Z1623,(R Z5592 u100 100),Z1623,Z1623⟩,⟨(R Z2425 u63 63),Z6773,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3710,(R Z7646 u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z4934 u120 120),Z1056,Z1056⟩,⟨(R Z1814 u100 100),(R (R Z5691 u100 100) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2649,Z6895,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z428 65),(R Z4111 u120 120),Z7834,(R u65 Z428 65)⟩,⟨Z1222,(R Z5274 u120 120),Z1222,Z1222⟩,⟨Z1972,(R (R Z5840 u112 112) u120 120),Z1972,Z1972⟩,⟨(R u121 Z2951 121),Z7037,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z646,Z4399,Z646,Z646⟩,⟨(R (R Z1415 u12 12) u20 20),Z5441,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6422,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z7265,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R Z7480 u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),Z4602,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z6808 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z291,Z3754,(R Z7692 u92 92),Z291⟩,⟨Z1103,(R Z4991 u100 100),Z1103,Z1103⟩,⟨(R Z1844 u44 44),Z5730,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2677,Z6923,Z2677,Z2677⟩⟩,⟨⟨(R u76 Z477 76),Z4263,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),Z5317,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),(R Z5869 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z7089,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z685,(R Z4442 u112 112),Z685,Z685⟩,⟨Z1490,Z5479,Z1490,Z1490⟩,⟨(R Z2213 u44 44),(R Z6550 u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,(R Z7302 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,Z7541,(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R Z4655 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1729,(R Z5644 u120 120),Z1729,Z1729⟩,⟨Z2560,(R Z6845 u92 92),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),Z3805,(R Z7743 u92 92),(R u71 Z321 71)⟩,⟨Z1128,Z5034,Z1128,Z1128⟩,⟨Z1911,(R (R Z5771 u112 112) u120 120),Z1911,Z1911⟩,⟨(R u119 Z2748 119),Z6953,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R Z517 u12 12),Z4306,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1338 u92 92),(R (R Z5356 u100 100) u112 112),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2052 u8 8),Z6038,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u64 Z3089 64),Z7158,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4478 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1547,(R Z5518 u120 120),Z1547,Z1547⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6717,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3441,Z7350,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,(R Z7595 u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1019 84),(R Z4684 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1767,(R Z5668 u100 100),Z1767,Z1767⟩,⟨Z2611,Z6871,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z367 71),Z3862,Z7777,(R u71 Z367 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5232 u120 120),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1951,(R Z5804 u120 120),Z1951,Z1951⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z6993 u92 92),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨Z1379,Z5403,Z1379,Z1379⟩,⟨(R u57 Z2102 57),Z6286,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7212,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z4527 u112 112),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u127 Z1586 127),(R Z5556 u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2346 u125 125),Z6748,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3473,Z7385,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R (R Z7446 u80 80) u92 92),(R u1 Z15 1)⟩,⟨Z882,(R Z4578 u120 120),Z882,Z882⟩,⟨Z1634,Z5598,Z1634,Z1634⟩,⟨(R u127 Z2439 127),(R (R Z6783 u80 80) u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3716,Z7654,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,(R Z4959 u112 112),Z1073,Z1073⟩,⟨Z1819,(R Z5696 u100 100),Z1819,Z1819⟩,⟨(R u119 Z2656 119),Z6901,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z440,Z4203,Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z5285 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1976,(R Z5845 u112 112),Z1976,Z1976⟩,⟨(R u121 Z2956 121),Z7059,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z651,Z4414,Z651,Z651⟩,⟨Z1447,(R Z5452 u100 100),Z1447,Z1447⟩,⟨(R u108 Z2177 108),(R Z6454 u92 92),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3355,Z7272,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7498,(R u65 Z31 65)⟩,⟨Z909,(R Z4622 u112 112),Z909,Z909⟩,⟨(R u65 Z1698 65),Z5623,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6813,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z296,Z3763,Z7705,Z296⟩,⟨Z1108,(R Z5000 u100 100),Z1108,Z1108⟩,⟨Z1879,(R Z5736 u112 112),Z1879,Z1879⟩,⟨Z2694,Z6927,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z481 76),Z4270,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1291,(R Z5337 u120 120),Z1291,Z1291⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5974,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z3034 57),(R Z7118 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z696,Z4455,Z696,Z696⟩,⟨(R Z1498 u125 125),(R Z5490 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2221 108),Z6606,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3410,(R Z7322 u92 92),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R Z7568 u92 92),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R Z4660 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1744,(R Z5653 u100 100),Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z6850,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3823,(R Z7751 u92 92),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5040 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1921,Z5777,Z1921,Z1921⟩,⟨(R u119 Z2758 119),Z6964,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4322 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1344,(R Z5375 u112 112),Z1344,Z1344⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6094,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3204 126),Z7177,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4487 u100 100) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z5524 u100 100),Z1564,Z1564⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6721 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,(R Z7356 u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3672,Z7606,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z4694,Z1023,Z1023⟩,⟨Z1777,(R (R Z5673 u100 100) u112 112),Z1777,Z1777⟩,⟨Z2629,Z6881,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z389 1),Z3881,Z7798,(R u1 Z389 1)⟩,⟨Z1191,(R Z5240 u112 112),Z1191,Z1191⟩,⟨Z1955,(R Z5811 u120 120),Z1955,Z1955⟩,⟨(R u64 Z2895 64),(R Z6998 u92 92),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z620,Z4364,Z620,Z620⟩,⟨Z1386,Z5410,Z1386,Z1386⟩,⟨(R u121 Z2119 121),(R Z6322 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7222,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4534,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),(R Z5567 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2384 126),(R Z6754 u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3495,(R Z7405 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,(R Z7455 u80 80),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),Z4584,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5605 u120 120),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u127 Z2446 127),(R Z6788 u80 80),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R Z268 u8 8),Z3733,Z7667,(R Z268 u8 8)⟩,⟨Z1077,(R Z4972 u112 112),Z1077,Z1077⟩,⟨Z1825,(R (R Z5702 u100 100) u120 120),Z1825,Z1825⟩,⟨Z2663,Z6911,Z2663,Z2663⟩⟩,⟨⟨(R Z461 u12 12),(R Z4227 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5293 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1986 7),(R Z5854 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z7063,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,(R Z4423 u100 100),Z657,Z657⟩,⟨Z1464,(R Z5466 u112 112),Z1464,Z1464⟩,⟨Z2202,(R Z6494 u92 92),Z2202,Z2202⟩,⟨Z3373,Z7281,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R Z7524 u92 92),Z35⟩,⟨Z935,Z4627,Z935,Z935⟩,⟨(R u65 Z1704 65),Z5630,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6829 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3780,Z7713,(R u7 Z309 7)⟩,⟨Z1118,(R Z5014 u112 112),Z1118,Z1118⟩,⟨Z1897,(R Z5754 u112 112),Z1897,Z1897⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6937 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z485,Z4279,Z485,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5345 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2033,(R Z5990 u92 92),Z2033,Z2033⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7130 u92 92),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4460 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1535 126),Z5497,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2225 108),Z6646,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3417,(R Z7333 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7582,(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),(R Z4665 u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1757,(R Z5658 u100 100),Z1757,Z1757⟩,⟨Z2590,Z6858,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z330 71),Z3837,(R Z7757 u92 92),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1925,(R Z5786 u120 120),Z1925,Z1925⟩,⟨(R u126 Z2806 126),Z6973,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z535,Z4334,Z535,Z535⟩,⟨Z1349,(R Z5387 u120 120),Z1349,Z1349⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6178,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3208 126),(R Z7191 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4494 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1576 u63 63),(R Z5528 u100 100),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2325,Z6726,Z2325,Z2325⟩,⟨Z3455,Z7364,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3679,Z7616,(R (R Z164 u8 8) u20 20)⟩,⟨Z1038,Z4704,Z1038,Z1038⟩,⟨Z1789,(R Z5681 u100 100),Z1789,Z1789⟩,⟨(R Z2638 u55 55),Z6887,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨(R u1 Z402 1),Z4056,Z7806,(R u1 Z402 1)⟩,⟨(R Z1206 u8 8),Z5245,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z1961,(R (R Z5820 u112 112) u120 120),Z1961,Z1961⟩,⟨(R u57 Z2939 57),Z7011,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z625,Z4380,Z625,Z625⟩,⟨(R Z1390 u92 92),Z5429,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7242,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z843 65),Z4548,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1600,Z5575,Z1600,Z1600⟩,⟨(R Z2396 u112 112),Z6759,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3503,(R Z7417 u80 80),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R Z7431 u80 80),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4560,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,(R Z5589 u100 100),Z1614,Z1614⟩,⟨Z2408,Z6770,Z2408,Z2408⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,Z7625,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z4723 u120 120),Z1049,Z1049⟩,⟨Z1805,(R (R Z5688 u100 100) u112 112),Z1805,Z1805⟩,⟨(R u119 Z2646 119),Z6892,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u65 Z422 65),Z4091,Z7824,(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R Z5265 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1968,(R Z5835 u120 120),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z7025,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z638,Z4392,Z638,Z638⟩,⟨Z1398,Z5437,Z1398,Z1398⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6410 u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,(R Z7254 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3568,(R Z7472 u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),(R Z4596 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1669 1),Z5612,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u64 Z2474 64),Z6798,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z288,Z3741,Z7680,Z288⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4984 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨Z2671,Z6920,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z470 76),Z4248,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),(R Z5304 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2010 71),(R Z5863 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7076 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4435,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1484,(R Z5474 u112 112),Z1484,Z1484⟩,⟨Z2209,(R Z6534 u92 92),Z2209,Z2209⟩,⟨Z3382,(R Z7299 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3608,Z7533,(R u1 Z40 1)⟩,⟨Z943,(R Z4651 u112 112),Z943,Z943⟩,⟨Z1723,(R Z5636 u112 112),Z1723,Z1723⟩,⟨(R u121 Z2550 121),(R Z6841 u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3787,(R Z7739 u92 92),(R u71 Z318 71)⟩,⟨Z1125,(R Z5026 u120 120),Z1125,Z1125⟩,⟨Z1903,(R Z5768 u112 112),Z1903,Z1903⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6949 u92 92),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z512,Z4291,Z512,Z512⟩,⟨Z1322,(R Z5352 u100 100),Z1322,Z1322⟩,⟨Z2042,Z6018,Z2042,Z2042⟩,⟨(R u121 Z3060 121),Z7150,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4474 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R Z5509 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6714,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3427,Z7345,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3654,(R Z7591 u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1015 84),Z4676,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1762 u100 100),(R (R Z5665 u100 100) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2607,Z6866,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z363 71),Z3858,Z7771,(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5215 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5798 u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2821 u120 120),(R Z6982 u92 92),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4344 u112 112),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1364,(R Z5399 u112 112),Z1364,Z1364⟩,⟨(R u57 Z2091 57),(R Z6234 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z3256 127),(R Z7199 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z762,Z4516,Z762,Z762⟩,⟨(R u127 Z1583 127),(R Z5544 u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2342 u125 125),(R Z6738 u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3470,Z7377,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R Z7441 u80 80),(R u1 Z12 1)⟩,⟨Z864,Z4568,Z864,Z864⟩,⟨(R u64 Z1624 64),(R Z5593 u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2426 u63 63),Z6774,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3712,(R Z7647 u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R Z4945 u112 112),Z1058,Z1058⟩,⟨(R Z1815 u100 100),(R Z5693 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u119 Z2651 119),Z6896,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u65 Z430 65),Z4115,Z7835,(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z5278 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1973,(R Z5841 u112 112),Z1973,Z1973⟩,⟨(R u121 Z2952 121),Z7047,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z647,Z4408,Z647,Z647⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5444 u100 100),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u108 Z2164 108),Z6426,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7481 u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R Z4610 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),Z5617,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6810,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z293,Z3756,(R Z7694 u92 92),Z293⟩,⟨Z1104,(R Z4992 u100 100),Z1104,Z1104⟩,⟨Z1871,(R Z5732 u112 112),Z1871,Z1871⟩,⟨Z2678,Z6924,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z478 76),Z4264,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1282,(R Z5320 u112 112),Z1282,Z1282⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z7097 u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z686,(R Z4443 u112 112),Z686,Z686⟩,⟨(R Z1495 u125 125),(R Z5485 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2216 108),(R Z6558 u92 92),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3388,(R Z7305 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7546,(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R Z4656 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1734,(R Z5647 u120 120),Z1734,Z1734⟩,⟨Z2576,(R Z6846 u92 92),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),Z3806,(R Z7745 u92 92),(R u71 Z322 71)⟩,⟨Z1129,(R Z5036 u112 112),Z1129,Z1129⟩,⟨Z1914,(R Z5772 u112 112),Z1914,Z1914⟩,⟨(R u119 Z2749 119),Z6954,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R Z518 u12 12),Z4307,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1339,(R Z5357 u100 100),Z1339,Z1339⟩,⟨(R Z2053 u8 8),(R Z6042 u80 80),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7160,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4482 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5519,Z1553,Z1553⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3443,(R Z7353 u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,Z7599,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4685,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1770,(R (R Z5669 u100 100) u120 120),Z1770,Z1770⟩,⟨Z2612,Z6872,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z370 71),Z3866,Z7782,(R u71 Z370 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5233,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1952,Z5805,Z1952,Z1952⟩,⟨(R u127 (R u119 Z2868 119) 127),(R Z6994 u92 92),(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z602,Z4352,Z602,Z602⟩,⟨Z1381,(R Z5405 u120 120),Z1381,Z1381⟩,⟨(R u121 Z2112 121),(R Z6294 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7217 u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z782 u8 8),(R Z4528 u112 112),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u127 Z1588 127),Z5557,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2347 u125 125),(R Z6749 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3475,Z7386,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R (R Z7447 u80 80) u92 92),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z4579 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5600,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u127 Z2441 127),(R Z6785 u80 80),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z247,Z3718,Z7661,Z247⟩,⟨Z1074,Z4961,Z1074,Z1074⟩,⟨Z1821,(R Z5698 u100 100),Z1821,Z1821⟩,⟨(R u119 Z2657 119),Z6905,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z457,Z4204,Z457,Z457⟩,⟨(R u57 Z1242 57),(R Z5289 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1977,(R (R Z5847 u112 112) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z7060,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,Z4415,Z652,Z652⟩,⟨Z1458,(R Z5461 u120 120),Z1458,Z1458⟩,⟨Z2187,Z6466,Z2187,Z2187⟩,⟨Z3357,Z7273,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z7502 u92 92),(R u65 Z32 65)⟩,⟨Z910,(R Z4623 u112 112),Z910,Z910⟩,⟨(R u65 Z1700 65),(R Z5625 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),Z6818,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z297,Z3775,Z7706,Z297⟩,⟨Z1112,(R Z5005 u112 112),Z1112,Z1112⟩,⟨Z1893,(R Z5740 u120 120),Z1893,Z1893⟩,⟨(R u84 Z2696 84),Z6930,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u76 Z482 76),Z4274,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1296,(R Z5340 u100 100),Z1296,Z1296⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5978,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7122,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z699 u80 80),Z4456,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1499 u125 125),(R (R Z5491 u112 112) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2222 108),Z6610,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3412,Z7326,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7572,(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R (R Z4662 u112 112) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1746,(R Z5655 u100 100),Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z6851,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3830,(R Z7752 u92 92),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5044 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1922,(R Z5780 u120 120),Z1922,Z1922⟩,⟨(R u119 Z2761 119),Z6965,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u76 Z525 76),Z4328,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1346,(R Z5379 u120 120),Z1346,Z1346⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6130 u92 92),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u126 Z3205 126),(R Z7178 u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4488 u100 100) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1565,(R (R Z5525 u100 100) u112 112),Z1565,Z1565⟩,⟨(R (R Z2318 u46 46) u61 61),Z6723,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3449,(R Z7357 u92 92),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3674,Z7607,Z141⟩,⟨Z1025,(R Z4698 u120 120),Z1025,Z1025⟩,⟨Z1782,(R (R Z5677 u100 100) u120 120),Z1782,Z1782⟩,⟨Z2633,Z6884,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z392 1),Z3887,Z7800,(R u1 Z392 1)⟩,⟨Z1197,Z5242,Z1197,Z1197⟩,⟨Z1957,(R Z5814 u120 120),Z1957,Z1957⟩,⟨(R u64 Z2896 64),(R Z6999 u92 92),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z621,Z4371,Z621,Z621⟩,⟨Z1387,(R Z5415 u120 120),Z1387,Z1387⟩,⟨(R u121 Z2121 121),(R Z6330 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7225,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4543 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1595 127),(R (R Z5569 u112 112) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2391 126),Z6756,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R (R Z7413 u80 80) u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R Z7461 u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),Z4590,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5606,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R Z2449 u112 112),(R Z6791 u80 80),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z269 u8 8),Z3735,Z7668,(R Z269 u8 8)⟩,⟨Z1079,(R Z4976 u120 120),Z1079,Z1079⟩,⟨Z1828,(R Z5703 u100 100),Z1828,Z1828⟩,⟨Z2666,Z6912,Z2666,Z2666⟩⟩,⟨⟨(R Z462 u12 12),(R Z4228 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5294 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1990 7),Z5855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7072 u80 80) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z663,Z4427,Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),Z5467,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2204,Z6502,Z2204,Z2204⟩,⟨Z3375,Z7284,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R Z7525 u92 92),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4640 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1706,(R Z5632 u112 112),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6833,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3782,Z7718,(R u7 Z314 7)⟩,⟨Z1119,Z5015,Z1119,Z1119⟩,⟨Z1898,Z5755,Z1898,Z1898⟩,⟨Z2719,(R Z6938 u80 80),Z2719,Z2719⟩⟩,⟨⟨Z486,Z4282,Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),Z5346,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2035,Z5998,Z2035,Z2035⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7131 u92 92),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z703,Z4462,Z703,Z703⟩,⟨(R u126 Z1536 126),(R Z5500 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2233,Z6666,Z2233,Z2233⟩,⟨Z3418,Z7334,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,Z7585,(R u65 Z69 65)⟩,⟨(R u84 Z1006 84),(R Z4666 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1758,(R Z5659 u100 100),Z1758,Z1758⟩,⟨Z2593,Z6860,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z331 71),Z3839,(R Z7760 u92 92),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5054 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1928,(R Z5789 u112 112),Z1928,Z1928⟩,⟨(R u126 Z2807 126),Z6974,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z538,Z4336,Z538,Z538⟩,⟨Z1351,Z5388,Z1351,Z1351⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6182,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3209 126),(R (R Z7192 u80 80) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4502 u100 100) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1577 u63 63),(R (R Z5529 u100 100) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2332,Z6728,Z2332,Z2332⟩,⟨Z3456,Z7370,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3689,Z7618,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1044,(R Z4711 u120 120),Z1044,Z1044⟩,⟨Z1790,(R Z5682 u100 100),Z1790,Z1790⟩,⟨(R u119 Z2640 119),Z6888,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨Z410,Z4059,Z7809,Z410⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5247 u100 100),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z1962,(R Z5821 u112 112),Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z7014,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z628,Z4383,Z628,Z628⟩,⟨(R Z1391 u92 92),(R Z5431 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2128 121),(R Z6362 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7245,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),Z4554,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,(R Z5578 u120 120),Z1606,Z1606⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨Z3505,(R Z7418 u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R (R Z7434 u80 80) u92 92),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4562 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1615 64),(R Z5590 u100 100),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2412,Z6771,Z2412,Z2412⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3707,(R Z7633 u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z4724 u120 120),Z1051,Z1051⟩,⟨Z1808,(R (R Z5689 u100 100) u112 112),Z1808,Z1808⟩,⟨Z2647,Z6893,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z424 65),(R Z4095 u112 112),Z7825,(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5270 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1969,(R Z5838 u112 112),Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7028,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z641,(R Z4396 u112 112),Z641,Z641⟩,⟨Z1401,Z5438,Z1401,Z1401⟩,⟨(R (R Z2160 u44 44) u58 58),Z6414,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3328,Z7259,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R Z7474 u80 80),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),Z4598,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1672 1),Z5613,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6800,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩⟩,⟨⟨Z289,Z3750,(R Z7690 u92 92),Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4988 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1839 u44 44),(R Z5722 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2672,Z6921,Z2672,Z2672⟩⟩,⟨⟨Z472,Z4254,Z472,Z472⟩,⟨(R u121 Z1277 121),(R Z5310 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2012 71),Z5864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z7077 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z683,Z4439,Z683,Z683⟩,⟨Z1485,Z5476,Z1485,Z1485⟩,⟨(R Z2210 u44 44),(R Z6538 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,(R Z7300 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3609,Z7539,(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z4652 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1724,(R Z5640 u120 120),Z1724,Z1724⟩,⟨(R u121 Z2551 121),(R Z6842 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3789,(R Z7741 u92 92),(R u71 Z319 71)⟩,⟨Z1126,Z5027,Z1126,Z1126⟩,⟨Z1905,(R Z5769 u112 112),Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z6951,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4303 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1336 u92 92),(R Z5353 u100 100),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2044,Z6022,Z2044,Z2044⟩,⟨Z3071,Z7152,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z713 7),(R Z4476 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),Z5511,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6715,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3428,Z7346,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R Z7592 u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4682 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1764 u100 100),(R Z5666 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2608,Z6867,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z364 71),Z3859,Z7774,(R u71 Z364 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5219 u120 120),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5799 u112 112) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6986,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4346,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1367,(R (R Z5400 u112 112) u120 120),Z1367,Z1367⟩,⟨(R u57 Z2095 57),(R Z6254 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u119 Z3257 119) 127),(R Z7205 u92 92),(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z774,Z4523,Z774,Z774⟩,⟨Z1584,(R Z5548 u120 120),Z1584,Z1584⟩,⟨(R Z2344 u125 125),Z6742,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3471,Z7378,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R (R Z7444 u80 80) u92 92),(R u1 Z13 1)⟩,⟨Z869,Z4570,Z869,Z869⟩,⟨(R u64 Z1625 64),(R (R Z5595 u100 100) u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2427 u63 63),Z6777,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3713,(R Z7649 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z4946,Z1070,Z1070⟩,⟨(R Z1816 u100 100),(R Z5694 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u119 Z2652 119),Z6898,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u65 Z431 65),Z4116,Z7840,(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),(R Z5282 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1974,(R Z5843 u112 112),Z1974,Z1974⟩,⟨(R u121 Z2953 121),Z7056,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z649,(R Z4410 u120 120),Z649,Z649⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5447 u100 100) u112 112),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u108 Z2166 108),Z6430,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R Z7491 u92 92),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R Z4612 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),(R Z5618 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6811,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z294,Z3757,(R Z7695 u92 92),Z294⟩,⟨Z1105,(R (R Z4995 u100 100) u112 112),Z1105,Z1105⟩,⟨Z1874,(R Z5734 u112 112),Z1874,Z1874⟩,⟨Z2680,Z6925,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z479 76),(R Z4266 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1288,Z5322,Z1288,Z1288⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5962,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z3032 57),Z7101,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z687,(R Z4444 u112 112),Z687,Z687⟩,⟨(R Z1496 u125 125),(R Z5488 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2217 108),(R Z6562 u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3390,(R Z7310 u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7552,(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z4658 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1735,Z5648,Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),Z6848,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3808,(R Z7748 u92 92),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5037 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1919,Z5774,Z1919,Z1919⟩,⟨Z2752,Z6959,Z2752,Z2752⟩⟩,⟨⟨Z519,Z4308,Z519,Z519⟩,⟨(R Z1340 u92 92),(R (R Z5360 u100 100) u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2054 u8 8),(R Z6062 u92 92),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u108 Z3105 108),Z7161,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4483 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R Z5521 u100 100),Z1554,Z1554⟩,⟨Z2310,Z6719,Z2310,Z2310⟩,⟨Z3445,(R Z7354 u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,Z7600,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4687,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1771,(R Z5670 u100 100),Z1771,Z1771⟩,⟨Z2613,Z6875,Z2613,Z2613⟩⟩,⟨⟨(R Z386 u80 80),Z3868,Z7789,(R Z386 u80 80)⟩,⟨Z1182,(R Z5235 u100 100),Z1182,Z1182⟩,⟨Z1953,(R Z5808 u120 120),Z1953,Z1953⟩,⟨(R u127 (R u119 Z2869 119) 127),(R Z6995 u92 92),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z605,(R Z4358 u120 120),Z605,Z605⟩,⟨Z1384,Z5406,Z1384,Z1384⟩,⟨(R u121 Z2115 121),(R (R Z6310 u80 80) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7220,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4530,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u127 Z1589 127),(R Z5563 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2380 126),Z6751,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z7390,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R (R Z7448 u80 80) u92 92),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z4580 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5602,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u127 Z2443 127),(R Z6786 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z266,Z3719,Z7662,Z266⟩,⟨Z1075,(R Z4963 u120 120),Z1075,Z1075⟩,⟨Z1822,(R (R Z5699 u100 100) u120 120),Z1822,Z1822⟩,⟨(R u119 Z2658 119),(R Z6907 u92 92),(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨(R u57 Z1244 57),Z5290,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1981 7),(R Z5848 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z7061,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,Z4416,Z653,Z653⟩,⟨Z1459,Z5462,Z1459,Z1459⟩,⟨Z2189,Z6470,Z2189,Z2189⟩,⟨Z3359,Z7278,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7506,(R u65 Z33 65)⟩,⟨Z915,(R Z4624 u112 112),Z915,Z915⟩,⟨(R u65 Z1701 65),Z5628,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6823,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z298,Z3776,Z7707,Z298⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨(R u84 Z2701 84),(R Z6933 u80 80),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z483,Z4275,Z483,Z483⟩,⟨Z1302,Z5342,Z1302,Z1302⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z7128 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4458 u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1530 126),(R Z5492 u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2223 108),Z6622,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3413,Z7329,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,Z7575,(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),(R (R Z4663 u112 112) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1755,(R (R Z5656 u100 100) u112 112),Z1755,Z1755⟩,⟨Z2587,Z6856,Z2587,Z2587⟩⟩,⟨⟨(R u71 Z328 71),Z3833,(R Z7754 u92 92),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5045,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1923,Z5781,Z1923,Z1923⟩,⟨(R Z2770 u125 125),Z6968,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z526 76),Z4330,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1347,Z5380,Z1347,Z1347⟩,⟨(R (R Z2079 u100 100) u120 120),Z6142,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3206 126),Z7182,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z728,(R Z4490 u100 100),Z728,Z728⟩,⟨Z1574,(R Z5526 u100 100),Z1574,Z1574⟩,⟨(R (R Z2320 u46 46) u61 61),Z6724,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,(R Z7359 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3675,Z7612,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1028,(R Z4699 u120 120),Z1028,Z1028⟩,⟨Z1787,(R Z5678 u100 100),Z1787,Z1787⟩,⟨(R Z2634 u55 55),Z6885,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3946 u112 112),Z7801,(R u1 Z398 1)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5243,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z1959,(R Z5817 u112 112),Z1959,Z1959⟩,⟨Z2897,Z7003,Z2897,Z2897⟩⟩,⟨⟨Z623,Z4372,Z623,Z623⟩,⟨(R Z1388 u92 92),(R Z5424 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2123 121),(R Z6342 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7232,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4544 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),(R Z5570 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2393 126),Z6757,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,(R Z7415 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z7463 u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z4591,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1659,Z5608,Z1659,Z1659⟩,⟨(R u64 Z2462 64),Z6794,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3737,Z7673,(R Z270 u8 8)⟩,⟨Z1082,Z4977,Z1082,Z1082⟩,⟨Z1830,(R (R Z5705 u100 100) u120 120),Z1830,Z1830⟩,⟨Z2667,Z6914,Z2667,Z2667⟩⟩,⟨⟨(R Z464 u12 12),(R Z4243 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1270 121),(R (R Z5295 u112 112) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1992 7),(R Z5857 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4428,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5468,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2206,Z6506,Z2206,Z2206⟩,⟨Z3376,(R Z7295 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7526 u92 92),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4643,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1712,(R Z5633 u112 112),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z6834,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3783,Z7720,(R u7 Z315 7)⟩,⟨Z1121,(R Z5018 u120 120),Z1121,Z1121⟩,⟨Z1899,(R Z5758 u120 120),Z1899,Z1899⟩,⟨Z2738,(R Z6939 u80 80),Z2738,Z2738⟩⟩,⟨⟨Z491,Z4283,Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),Z5348,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2036,Z6002,Z2036,Z2036⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7132 u92 92),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z704 u80 80),Z4463,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1539 126),Z5501,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2235,Z6682,Z2235,Z2235⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7588 u92 92),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R Z4667 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1759 u100 100),(R (R Z5660 u100 100) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2596,Z6861,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),Z3840,(R Z7761 u92 92),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5205 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1931,(R Z5793 u120 120),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6975,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z545,Z4339,Z545,Z545⟩,⟨Z1352,(R Z5394 u120 120),Z1352,Z1352⟩,⟨Z2083,(R Z6194 u92 92),Z2083,Z2083⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7194 u80 80),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4503 u100 100) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1578 u63 63),(R Z5530 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2334,Z6729,Z2334,Z2334⟩,⟨Z3458,Z7371,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3690,Z7620,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1046,Z4715,Z1046,Z1046⟩,⟨Z1791,(R (R Z5684 u100 100) u120 120),Z1791,Z1791⟩,⟨Z2643,Z6889,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z415 65),Z4071,Z7810,(R u65 Z415 65)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5248 u100 100),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z1963,(R Z5825 u120 120),Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z7016,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z629,Z4387,Z629,Z629⟩,⟨(R Z1392 u92 92),Z5433,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2131,Z6382,Z2131,Z2131⟩,⟨Z3321,(R Z7250 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z847 65),Z4555,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1611,(R Z5584 u120 120),Z1611,Z1611⟩,⟨Z2402,(R Z6764 u80 80),Z2402,Z2402⟩,⟨Z3506,(R Z7420 u80 80),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37084 ok37084)
