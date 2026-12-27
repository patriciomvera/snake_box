import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s16584 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136347898544224) (lf 155653) (lf 155653)) (node (lf 31339772698647) (lf 8560036932408750424090) (lf 31339772698647) (lf 31339772698647)) (lf 66528037642343) (lf 125353654517800)) (node (node (lf 42334217805837) (lf 1130494776941264932) (lf 42334217805837) (lf 42334217805837)) (node (lf 11953868503918561476612) (lf 8191327247407931654200) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2056437) (lf 1053962168901124186)) (node (node (lf 50031738707987) (lf 6124985639985762959368) (lf 50031738707987) (lf 50031738707987)) (lf 7449731147) (lf 3285391) (lf 1117009263874179112)) (node (node (lf 57728186064937) (lf 738667307521572876) (lf 57728186064937) (lf 57728186064937)) (lf 52232909840411) (lf 3227975) (lf 1053942376819408950))) (node (node (node (lf 1597579) (lf 1130504670667014152) (lf 1597579) (lf 1597579)) (node (lf 1405154423445291048) (lf 8191102056431446442020) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 16712016101) (lf 918833289358835764)) (node (node (lf 1140957193) (lf 1130525563401519142) (lf 1140957193) (lf 1140957193)) (lf 12027736546106338197510) (lf 2023543) (lf 1117019160754192486)) (node (node (lf 6375858207) (lf 7305604282303086018568) (lf 6375858207) (lf 6375858207)) (lf 1974477) (lf 3326223) (lf 125352782102568)) (node (node (lf 26941055082509) (lf 7010591487311040937996) (lf 26941055082509) (lf 26941055082509)) (lf 105785658223678075989245982) (lf 3490139) (lf 9150639005135377612858))) (node (node (node (lf 11074084997) (lf 1130525561656688652) (lf 11074084997) (lf 11074084997)) (node (lf 1126004373065261210) (lf 6789194543922755797030) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16175177933) (lf 100064887291958)) (node (node (lf 10182981059645083369476) (lf 1130514568956166192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1613961) (lf 136904835801273) (lf 1035927976698888220)) (node (node (lf 125906229436549) (lf 7453232278088559411208) (lf 125906229436549) (lf 125906229436549)) (lf 121510330785941) (lf 3408169) (lf 8043600170231632674868)) (node (node (lf 7449468971) (lf 6125012669280108625942) (lf 7449468971) (lf 7449468971)) (lf 15772442787) (lf 3391859) (lf 8412697199984778100822))) (node (node (node (lf 9740061023700435124228) (lf 1130514567211335702) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1564849) (lf 7453376409769309945894) (lf 1564849) (lf 1564849)) (lf 1080995317913796814) (lf 981901276328181844)) (node (node (lf 1515671) (lf 1130534361105285182) (lf 1515671) (lf 1515671)) (lf 129207314784459) (lf 8523735135) (lf 1053936877918584872)) (node (node (lf 31338833174565) (lf 7453340364479616499720) (lf 31338833174565) (lf 31338833174565)) (lf 9076798002144061472918) (lf 3473717) (lf 1053941277307781172)) (node (node (lf 12148170915) (lf 8191183113528157863958) (lf 12148170915) (lf 12148170915)) (lf 108203214782563847118798886) (lf 9328918556) (lf 1035947769519194202)))) (node (node (node (node (lf 286739) (lf 1080990362862747750) (lf 286739) (lf 286739)) (node (lf 105015777091735) (lf 855768595756826650) (lf 105015777091735) (lf 105015777091735)) (lf 62129454227497) (lf 131950724382760)) (node (node (lf 112159649513604) (lf 1130507971080994852) (lf 112159649513604) (lf 112159649513604)) (lf 13758931139) (lf 2023603) (lf 126453166162016)) (node (node (lf 85232590957989897410068490) (lf 675614713715015688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1695947) (lf 3227913) (lf 1117010363385823272)) (node (node (lf 89464347826474012186542088) (lf 747674506776330252) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9224362949183415074970) (lf 3244363) (lf 963872581281824826))) (node (node (node (lf 7158066364012550996100) (lf 1130525561388253192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16711622839) (lf 828752495148089380) (lf 16711622839) (lf 16711622839)) (lf 61030076604459) (lf 1116991672963498036)) (node (node (lf 1543675923) (lf 138001057775658) (lf 1543675923) (lf 1543675923)) (lf 13893165251) (lf 8523800631) (lf 128651921178730)) (node (node (lf 11208532131) (lf 6125057697579801018376) (lf 11208532131) (lf 11208532131)) (lf 6107603027) (lf 3211543) (lf 810742499382820908)) (node (node (lf 846773498580074636) (lf 7969849200743446724620) (lf 846773498580074636) (lf 846773498580074636)) (lf 14967029966) (lf 3375461) (lf 1080976068271931468))) (node (node (node (lf 11074183301) (lf 1130488178797658132) (lf 11074183301) (lf 11074183301)) (node (lf 12685107381) (lf 7305739406784581795878) (lf 12685107381) (lf 12685107381)) (lf 15906480301) (lf 102263910301754)) (node (node (lf 14295670933) (lf 1130507972423172152) (lf 14295670933) (lf 14295670933)) (lf 1908873) (lf 9187586568371679461560) (lf 8456503324)) (node (node (lf 1026919682161262724) (lf 8781397851398063046664) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9002984002601856041108) (lf 3244331) (lf 8043744285419708792884)) (node (node (lf 1450033) (lf 738672805079711766) (lf 1450033) (lf 1450033)) (lf 1603338648727339044) (lf 3449251) (lf 1026938369496318038))) (node (node (node (lf 1188972292932182022) (lf 1130493676758532122) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 104466222612656) (lf 8781650069469870669862) (lf 104466222612656) (lf 104466222612656)) (lf 1974385) (lf 116557561708628)) (node (node (lf 1515669) (lf 1130534361642156102) (lf 1515669) (lf 1515669)) (lf 8634058124478159274122) (lf 1040505) (lf 98962489376808)) (node (node (lf 26940786663433) (lf 7453376393276635529224) (lf 26940786663433) (lf 26940786663433)) (lf 66526426882133) (lf 3309881) (lf 837769592691966006)) (node (node (lf 31339638464533) (lf 8781505945485701529622) (lf 31339638464533) (lf 31339638464533)) (lf 128108608413863) (lf 94560953106439) (lf 1080983765792981082)))) (node (node (node (node (lf 1138821) (lf 1130480481410842632) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925158) (lf 8191183115727181119514) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132506789404901) (lf 837764098019508268)) (node (node (lf 647185) (lf 137999849701414) (lf 647185) (lf 647185)) (lf 14295867589) (lf 1859795) (lf 136348502524000)) (node (node (lf 981886983751221386) (lf 7453160220494521352200) (lf 981886983751221386) (lf 981886983751221386)) (lf 13893198023) (lf 3178765) (lf 119855223881768)) (node (node (lf 58827831861283) (lf 7305658327697637818380) (lf 58827831861283) (lf 58827831861283)) (lf 14832804045) (lf 3391829) (lf 981886981804605498))) (node (node (node (lf 2483101701) (lf 1130493675819008012) (lf 2483101701) (lf 2483101701)) (node (lf 16711622837) (lf 7010555471708161441828) (lf 16711622837) (lf 16711622837)) (lf 1126030764565946570) (lf 963870384875814966)) (node (node (lf 10403094675) (lf 138003205521450) (lf 10403094675) (lf 10403094675)) (lf 1630405) (lf 16712130775) (lf 131950724497520)) (node (node (lf 1351717) (lf 7305649318299359805448) (lf 1351717) (lf 1351717)) (lf 14295916691) (lf 3326231) (lf 8486484153190006341676)) (node (node (lf 1062952877763625100) (lf 6789149498030877360148) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 7181475939) (lf 3539301) (lf 1117009263874277460))) (node (node (node (lf 188423) (lf 1130534358286712852) (lf 188423) (lf 188423)) (node (lf 1564735) (lf 8560118003799113007142) (lf 1564735) (lf 1564735)) (lf 69826572574823) (lf 1053944576715079738)) (node (node (lf 10256777031044682629126) (lf 1130531062167699512) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 58829979623499) (lf 2056379) (lf 136347898544156)) (node (node (lf 88859811084653856798556166) (lf 891787497708011528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48934106488855) (lf 3440941) (lf 981883681256456244)) (node (node (lf 16174686381) (lf 7453232285785140805654) (lf 16174686381) (lf 16174686381)) (lf 9003074085041039229092) (lf 3416479) (lf 1026938371241181270))) (node (node (node (lf 352267) (lf 1130504671874973722) (lf 352267) (lf 352267)) (node (lf 5033746499) (lf 855785088431357994) (lf 5033746499) (lf 5033746499)) (lf 16175194289) (lf 1080981567373705302)) (node (node (lf 1777849) (lf 1130534362850115672) (lf 1777849) (lf 1777849)) (lf 14832738507) (lf 991329) (lf 102261024309288)) (node (node (lf 57727112241161) (lf 675616912738271244) (lf 57727112241161) (lf 57727112241161)) (lf 1549304248486510676) (lf 3277119) (lf 954863185017077814)) (node (node (lf 1387139475112755220) (lf 747682203357724698) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8781695141208057757862) (lf 102263641554984) (lf 125352782102624)))) (node (node (node (node (lf 1138823) (lf 1130493675550572552) (lf 1138823) (lf 1138823)) (node (lf 31339772813353) (lf 747687700915863588) (lf 31339772813353) (lf 31339772813353)) (lf 16175145191) (lf 1035922481624170540)) (node (node (lf 81605370723245044590002182) (lf 1130507971215212582) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 15369543813) (lf 2040053) (lf 1080989264223535204)) (node (node (lf 4228112411) (lf 693629112224530440) (lf 4228112411) (lf 4228112411)) (lf 16040714439) (lf 3211535) (lf 131948912312360)) (node (node (lf 1417261) (lf 972854491231895564) (lf 1417261) (lf 1417261)) (lf 69825498701911) (lf 3408215) (lf 1116994970223116346))) (node (node (node (lf 2483200005) (lf 1130504670935449612) (lf 2483200005) (lf 2483200005)) (node (lf 1414164371814629418) (lf 828753594659717158) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15906726117) (lf 1053942377423388726)) (node (node (lf 46731190509573) (lf 1130504673351368752) (lf 46731190509573) (lf 46731190509573)) (lf 1908935) (lf 8120901689) (lf 100059182333980)) (node (node (lf 55528894341157) (lf 6494001586253917896712) (lf 55528894341157) (lf 55528894341157)) (lf 1531272257522516036) (lf 3293467) (lf 9150666019036560490540)) (node (node (lf 4228259887) (lf 972858889278406676) (lf 4228259887) (lf 4228259887)) (lf 15369789635) (lf 3359083) (lf 9150639019429028773972))) (node (node (node (lf 1237127) (lf 1130500273559961622) (lf 1237127) (lf 1237127)) (node (lf 12819325111) (lf 7969849215037097885734) (lf 12819325111) (lf 12819325111)) (lf 132507192090855) (lf 102263910547514)) (node (node (lf 1237141) (lf 1130514569895690302) (lf 1237141) (lf 1237141)) (lf 99740291179273090748661770) (lf 1941725) (lf 963864884028997672)) (node (node (lf 126455045701766) (lf 8560081958509419560968) (lf 126455045701766) (lf 126455045701766)) (lf 122609976533143) (lf 3309873) (lf 1116991671688233012)) (node (node (lf 3557187619) (lf 855766396733571094) (lf 3557187619) (lf 3557187619)) (lf 61029942616135) (lf 98965375057948) (lf 1117012562409160794))) (node (node (node (lf 1663115) (lf 1130514567479771162) (lf 1663115) (lf 1663115)) (node (lf 15235375299) (lf 7453340390867895566392) (lf 15235375299) (lf 15235375299)) (lf 974899) (lf 117657073336406)) (node (node (lf 32437673631771) (lf 5534653800828964536328) (lf 32437673631771) (lf 32437673631771)) (lf 14832738445) (lf 3219847) (lf 112156629106728)) (node (node (lf 31338833158153) (lf 693631311247785996) (lf 31338833158153) (lf 31338833158153)) (lf 1777877) (lf 3195205) (lf 100064014630966)) (node (node (lf 9002857885867424645268) (lf 7305658335394219212826) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1908841) (lf 117656804573224) (lf 1117021358502264928))))) (node (node (node (node (node (lf 286725) (lf 1035953267077333092) (lf 286725) (lf 286725)) (node (lf 34638307581975) (lf 8781397861293667696666) (lf 34638307581975) (lf 34638307581975)) (lf 62129454243881) (lf 126453166161960)) (node (node (lf 81000833945388945089052676) (lf 137999715483684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11953940561512599404548) (lf 8781650079365475319864) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2056439) (lf 1117012563684425818)) (node (node (lf 85231410240267290920763402) (lf 8191020976244990836744) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 6375989319) (lf 3318163) (lf 116556688949288)) (node (node (lf 57727649128457) (lf 6789140486433576091660) (lf 57727649128457) (lf 57727649128457)) (lf 1558297154224275482) (lf 3260743) (lf 1080963974583681078))) (node (node (node (lf 1335443) (lf 1130507969201946632) (lf 1335443) (lf 1335443)) (node (lf 12416639157) (lf 8560036937906308562980) (lf 12416639157) (lf 12416639157)) (lf 16712081641) (lf 98965375418420)) (node (node (lf 3288473613) (lf 1130531060959739942) (lf 3288473613) (lf 3288473613)) (lf 12027736550504384708614) (lf 8523817079) (lf 126453166358630)) (node (node (lf 1335331) (lf 7453178234893030866952) (lf 1335331) (lf 1335331)) (lf 16107815116) (lf 3178773) (lf 126452293746728)) (node (node (lf 1351106279510458404) (lf 7231952416195958210572) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 122610177982670) (lf 3277151) (lf 1053944575842664506))) (node (node (node (lf 10000375941) (lf 1130531059214909452) (lf 10000375941) (lf 10000375941)) (node (lf 1126003273486450842) (lf 7969786164642314584102) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16175177901) (lf 963872584167505978)) (node (node (lf 12147925139) (lf 1130525564072607792) (lf 12147925139) (lf 12147925139)) (lf 14564237449) (lf 1121531563521933528) (lf 116556688949276)) (node (node (lf 810742502000967812) (lf 7969741112153366380552) (lf 810742502000967812) (lf 810742502000967812)) (lf 119311307415701) (lf 3457321) (lf 819754094670823476)) (node (node (lf 4228243495) (lf 693636808805924886) (lf 4228243495) (lf 4228243495)) (lf 1876069) (lf 3506547) (lf 8634058128869695373398))) (node (node (node (lf 1188959098322862084) (lf 1130525562327777302) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1548473) (lf 8191246172719034187814) (lf 1548473) (lf 1548473)) (lf 131957436268750) (lf 116557561462868)) (node (node (lf 1777815) (lf 1130534361507938372) (lf 1777815) (lf 1777815)) (lf 8043708269824413548682) (lf 8523735103) (lf 1080958476085461032)) (node (node (lf 22542605918217) (lf 8191210127429340741640) (lf 22542605918217) (lf 22542605918217)) (lf 9076798001593970114710) (lf 3522869) (lf 1080962875072053300)) (node (node (lf 12148170899) (lf 8781478923887937257494) (lf 12148170899) (lf 12148170899)) (lf 108203214755541699262988326) (lf 128652189450268) (lf 8855491117547673960538)))) (node (node (node (node (lf 548883) (lf 1080992561886003306) (lf 548883) (lf 548883)) (node (lf 101717107859607) (lf 6789194537325686030362) (lf 101717107859607) (lf 101717107859607)) (lf 66527500738601) (lf 136348770959400)) (node (node (lf 918828891447050372) (lf 1130514568150859812) (lf 918828891447050372) (lf 918828891447050372)) (lf 14295802051) (lf 2056419) (lf 128652189450336)) (node (node (lf 102264984453258) (lf 6493929528659879837704) (lf 102264984453258) (lf 102264984453258)) (lf 1695943) (lf 3260681) (lf 117656200593448)) (node (node (lf 58827831877675) (lf 6494001588452941152268) (lf 58827831877675) (lf 58827831877675)) (lf 9224371956382669815962) (lf 3260747) (lf 981886979791339578))) (node (node (node (lf 1089541) (lf 1130531058946473992) (lf 1089541) (lf 1089541)) (node (lf 16711622839) (lf 855774093314965540) (lf 16711622839) (lf 16711622839)) (lf 1630363545429098538) (lf 837769590141796359)) (node (node (lf 1812111379) (lf 138001460477994) (lf 1812111379) (lf 1812111379)) (lf 15503777987) (lf 7986798647) (lf 128652189614186)) (node (node (lf 15235063971) (lf 738665108498317320) (lf 15235063971) (lf 15235063971)) (lf 14430150867) (lf 3227927) (lf 8043618180232095678508)) (node (node (lf 1062952877965025444) (lf 6789095454835348815892) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 122610177982670) (lf 3391845) (lf 112158642536524))) (node (node (node (lf 13221666949) (lf 1130494775867523092) (lf 13221666949) (lf 13221666949)) (node (lf 1548469) (lf 7453313359374526644262) (lf 1548469) (lf 1548469)) (lf 1957999) (lf 1026922978950807610)) (node (node (lf 954862087049461892) (lf 1130512370469748792) (lf 954862087049461892) (lf 954862087049461892)) (lf 15638143113) (lf 1121530463204868280) (lf 125352782102556)) (node (node (lf 1026919682631049348) (lf 792708304429465608) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1761367) (lf 3260715) (lf 963869282746941492)) (node (node (lf 11215841098488869093392) (lf 6494001593950499291158) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 125909316706469) (lf 3539321) (lf 1080981565830070358))) (node (node (node (lf 1138699) (lf 1130494776270176282) (lf 1138699) (lf 1138699)) (node (lf 1597507) (lf 828759092217905194) (lf 1597507) (lf 1597507)) (lf 62129856913457) (lf 117657073090646)) (node (node (lf 1777813) (lf 1130525565817438282) (lf 1777813) (lf 1777813)) (lf 1679437) (lf 1040497) (lf 98964502642728)) (node (node (lf 57727649128487) (lf 8191246156226359771144) (lf 57727649128487) (lf 57727649128487)) (lf 66526963769431) (lf 3473723) (lf 8486340043499488362550)) (node (node (lf 1387139475112869924) (lf 6125057707475405668378) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 131407143297191) (lf 94567328481320) (lf 1117012562812010586)))) (node (node (node (node (lf 1204357) (lf 1130484879457419272) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651925142) (lf 8560117997202043240474) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 136904835916005) (lf 954857688331354156)) (node (node (lf 385055) (lf 1130500274633703462) (lf 385055) (lf 385055)) (lf 15369609413) (lf 1859763) (lf 136348770959456)) (node (node (lf 981886983751221386) (lf 8191029983444245594120) (lf 981886983751221386) (lf 981886983751221386)) (lf 14966972619) (lf 3195149) (lf 125351037239336)) (node (node (lf 90067113590792198824411146) (lf 7453232280287582666764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1826911) (lf 3424597) (lf 1026922976333529146))) (node (node (node (lf 4630585349) (lf 1130494775330652172) (lf 4630585349) (lf 4630585349)) (node (lf 2039993) (lf 8560081973902582349860) (lf 2039993) (lf 2039993)) (lf 1126029664987136202) (lf 981884783653765174)) (node (node (lf 10403111059) (lf 138003608223786) (lf 10403111059) (lf 10403111059)) (lf 15637995717) (lf 16712130743) (lf 136348502573176)) (node (node (lf 29140078370853) (lf 8191093033839028895752) (lf 29140078370853) (lf 29140078370853)) (lf 14698602707) (lf 3162395) (lf 1116987273641721900)) (node (node (lf 8707709976289488437388) (lf 7305658332095684329492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7181492323) (lf 3359079) (lf 116556689047636))) (node (node (node (lf 319495) (lf 1130488178931875862) (lf 319495) (lf 319495)) (node (lf 69823216705591) (lf 8781478932684030279718) (lf 69823216705591) (lf 69823216705591)) (lf 69826438324327) (lf 1080966174479351866)) (node (node (lf 84023517546408279781031942) (lf 1130534360702631992) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 58829979639883) (lf 2056429) (lf 810742494416699432)) (node (node (lf 88859811120685952419553286) (lf 999873890375516168) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 52232641372183) (lf 3457325) (lf 8634058110177997701172)) (node (node (lf 16107577516) (lf 7969741119849947774998) (lf 16107577516) (lf 16107577516)) (lf 9003074083391570215076) (lf 3383707) (lf 1080981566769725526))) (node (node (node (lf 614411) (lf 1130507970409906202) (lf 614411) (lf 614411)) (node (lf 13624713411) (lf 972881979022753834) (lf 13624713411) (lf 13624713411)) (lf 16175177905) (lf 1080981567642140758)) (node (node (lf 14564139145) (lf 1130531064717836382) (lf 14564139145) (lf 14564139145)) (lf 15906480331) (lf 925793) (lf 1035930175722176552)) (node (node (lf 31339370061861) (lf 8191029985643268849676) (lf 31339370061861) (lf 31339370061861)) (lf 16711885015) (lf 3350935) (lf 8634058111277509328950)) (node (node (lf 103915996881045) (lf 6494001596149522546714) (lf 103915996881045) (lf 103915996881045)) (lf 9076843046387410583718) (lf 102263909990440) (lf 1080990361923141728)))) (node (node (node (node (lf 1597575) (lf 1130494775062216712) (lf 1597575) (lf 1597575)) (node (lf 66524279136309) (lf 6494001601647080685604) (lf 66524279136309) (lf 66524279136309)) (lf 16712016103) (lf 1116987274916986924)) (node (node (lf 1695883) (lf 1130512369261789222) (lf 1695883) (lf 1695883)) (lf 8412670172895966150788) (lf 2007269) (lf 1117018061242564708)) (node (node (lf 6375596059) (lf 6493947543058389352456) (lf 6375596059) (lf 6375596059)) (lf 16040845519) (lf 3244303) (lf 136347495694376)) (node (node (lf 26941055131685) (lf 1044912086343565324) (lf 26941055131685) (lf 26941055131685)) (lf 69825364451415) (lf 3178841) (lf 102263037886522))) (node (node (node (lf 4630683653) (lf 1130507969470382092) (lf 4630683653) (lf 4630683653)) (node (lf 1414164371814629402) (lf 855775192826593318) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15906726093) (lf 1053942377691824182)) (node (node (lf 46732801187861) (lf 1130507971886301232) (lf 46732801187861) (lf 46732801187861)) (lf 1630345) (lf 66527500640313) (lf 116553870016540)) (node (node (lf 99517413499043) (lf 6789149491433807593480) (lf 99517413499043) (lf 99517413499043)) (lf 1531272257522515988) (lf 3162407) (lf 1080958477025542188)) (node (node (lf 7449485359) (lf 7010591491709087449108) (lf 7449485359) (lf 7449485359)) (lf 15369789603) (lf 3285391) (lf 1053958869493825620))) (node (node (node (lf 1368199) (lf 1130504671606538262) (lf 1368199) (lf 1368199)) (node (lf 12819316918) (lf 8191210143922015158310) (lf 12819316918) (lf 12819316918)) (lf 132507192090831) (lf 1035940073810214988)) (node (node (lf 10134659209) (lf 1130522266477199422) (lf 10134659209) (lf 10134659209)) (lf 99740291233317385855918090) (lf 1941693) (lf 981879282806915112)) (node (node (lf 1035927981061849222) (lf 7969822176946659196936) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9076798002144061571270) (lf 3375413) (lf 98964503003188)) (node (node (lf 3959873587) (lf 999881586956910614) (lf 3959873587) (lf 3959873587)) (lf 61029942616103) (lf 100064886702108) (lf 1026940570264436826))) (node (node (node (lf 24740152582149) (lf 1130525562596212762) (lf 24740152582149) (lf 24740152582149)) (node (lf 8338874188302428700867) (lf 8191210153817619808312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811091) (lf 119856096346202)) (node (node (lf 32437539397651) (lf 5682227753418909384712) (lf 32437539397651) (lf 32437539397651)) (lf 1695823) (lf 3227907) (lf 963886874261880872)) (node (node (lf 57728185999397) (lf 6493947545257412608012) (lf 57728185999397) (lf 57728185999397)) (lf 16711885013) (lf 3342661) (lf 8634112154473037873206)) (node (node (lf 1499191) (lf 7453232287984164061210) (lf 1499191) (lf 1499191)) (lf 62129454243941) (lf 117657073008680) (lf 128651317035104))))) (node (node (node (node (node (lf 548869) (lf 1080989263351119972) (lf 548869) (lf 548869)) (node (lf 93696104730989123407855654) (lf 792718200034115610) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 66527500754985) (lf 128652189450280)) (node (node (lf 81000834017446539126980612) (lf 1130500274499485732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11953940565910645915652) (lf 8781650082664010203198) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023651) (lf 119855828156506)) (node (node (lf 85232590831888008332066826) (lf 5682272789415183171592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449731143) (lf 3178761) (lf 117654187327528)) (node (node (lf 57728185999369) (lf 7010501415318493364236) (lf 57728185999369) (lf 57728185999369)) (lf 122610245001371) (lf 3342663) (lf 918836585008037946))) (node (node (node (lf 1597587) (lf 1130512367248523272) (lf 1597587) (lf 1597587)) (node (lf 136901614297269) (lf 8781397866791225835556) (lf 136901614297269) (lf 136901614297269)) (lf 1117024664621465828) (lf 1026919680415924276)) (node (node (lf 3288473609) (lf 1130534359494672422) (lf 3288473609) (lf 3288473609)) (lf 12027736550504854511622) (lf 8121147495) (lf 1080992562758418538)) (node (node (lf 2885984291) (lf 7969687068957837836296) (lf 2885984291) (lf 2885984291)) (lf 1728595) (lf 3195157) (lf 128651317035048)) (node (node (lf 97318390243469) (lf 7969822179145682452492) (lf 97318390243469) (lf 97318390243469)) (lf 14967062742) (lf 3318163) (lf 1080966173606936634))) (node (node (node (lf 11074117765) (lf 1130534357749841932) (lf 11074117765) (lf 11074117765)) (node (lf 1126004372998078618) (lf 8560081975002093977638) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906676941) (lf 981886982408585274)) (node (node (lf 12147925125) (lf 1130531061630828592) (lf 12147925125) (lf 12147925125)) (lf 15637979273) (lf 1121531563521933496) (lf 131948912312348)) (node (node (lf 1026919682631049378) (lf 8191102041038283653128) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9003002018649834406084) (lf 3162411) (lf 837768493180338228)) (node (node (lf 7449468967) (lf 7010456384819777716246) (lf 7449468967) (lf 7449468967)) (lf 57731139018789) (lf 3252619) (lf 9150566962934502342742))) (node (node (node (lf 9740061023700435124228) (lf 1130531059885998102) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1548465) (lf 8781559997477323096102) (lf 1548465) (lf 1548465)) (lf 131957436235982) (lf 1080980468130512980)) (node (node (lf 14564139159) (lf 1130514570432561222) (lf 14564139159) (lf 14564139159)) (lf 8634004080183119200394) (lf 8523604031) (lf 94566456066088)) (node (node (lf 57727112241189) (lf 8781505937789120135176) (lf 57727112241189) (lf 57727112241189)) (lf 1777753) (lf 3359031) (lf 1116991672091082804)) (node (node (lf 12550856883) (lf 7453340372176197894166) (lf 12550856883) (lf 12550856883)) (lf 131407277777095) (lf 136348770959388) (lf 9150639022727563657306)))) (node (node (node (node (lf 548899) (lf 1117021358905032810) (lf 548899) (lf 548899)) (node (lf 105015642841255) (lf 7010591495007622332442) (lf 105015642841255) (lf 105015642841255)) (lf 66528037642281) (lf 9060728872)) (node (node (lf 112161729912970) (lf 1130525563267301412) (lf 112161729912970) (lf 112161729912970)) (lf 15369543875) (lf 2056403) (lf 131950455947360)) (node (node (lf 119857170497674) (lf 7010438362724686807048) (lf 119857170497674) (lf 119857170497674)) (lf 1827023) (lf 3293449) (lf 1035947767908483112)) (node (node (lf 32438747488291) (lf 6789149493632830849036) (lf 32438747488291) (lf 32438747488291)) (lf 14832853205) (lf 3293515) (lf 8486484160886587736122))) (node (node (node (lf 872488965) (lf 1130534357481406472) (lf 872488965) (lf 872488965)) (node (lf 1515701) (lf 1044925280483098660) (lf 1515701) (lf 1515701)) (lf 9224444023324234498250) (lf 837769595577647158)) (node (node (lf 1812127763) (lf 138001997414442) (lf 1812127763) (lf 1812127763)) (lf 15503843527) (lf 7986667575) (lf 1117024658312331376)) (node (node (lf 12013854883) (lf 6493992579054663139336) (lf 12013854883) (lf 12013854883)) (lf 14698586323) (lf 3277079) (lf 954857687458938924)) (node (node (lf 1062946280693858444) (lf 7969687075554907602964) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1859683) (lf 3457381) (lf 1026932873683042380))) (node (node (node (lf 13221798021) (lf 137998641741844) (lf 13221798021) (lf 13221798021)) (node (lf 1548461) (lf 7969822193439333613606) (lf 1548461) (lf 1548461)) (lf 62129856929895) (lf 1035930178205564986)) (node (node (lf 1237015) (lf 1130514569493037112) (lf 1237015) (lf 1237015)) (lf 1044953874094915720) (lf 2056427) (lf 1117021358502264860)) (node (node (lf 56628540153895) (lf 828737101985300488) (lf 56628540153895) (lf 56628540153895)) (lf 52232775721031) (lf 3309867) (lf 8634040095779488186420)) (node (node (lf 91882494582086001678942224) (lf 6789149499130388987926) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128108474179749) (lf 3187075) (lf 1117010363385905238))) (node (node (node (lf 106507) (lf 137999044395034) (lf 106507) (lf 106507)) (node (lf 4765294659) (lf 855780690384781354) (lf 4765294659) (lf 4765294659)) (lf 16175194345) (lf 1035945571099918422)) (node (node (lf 1515657) (lf 1130531063375659082) (lf 1515657) (lf 1515657)) (lf 42336231399437) (lf 1040481) (lf 100064014286888)) (node (node (lf 31338833174537) (lf 8191264170624869285896) (lf 31338833174537) (lf 31338833174537)) (lf 66526963769429) (lf 3506491) (lf 8633913996089433210934)) (node (node (lf 1387139475112869908) (lf 738675004102967322) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 9076870068535266394310) (lf 98965375057960) (lf 1080989262411497568)))) (node (node (node (node (lf 1335429) (lf 1130485978969063432) (lf 1335429) (lf 1335429)) (node (lf 9076626847213796245654) (lf 7969849208440028119066) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638257893) (lf 981879286095626284)) (node (node (lf 647199) (lf 1103483074916057126) (lf 647199) (lf 647199)) (lf 15369674949) (lf 1728691) (lf 9060728928)) (node (node (lf 15944730714125) (lf 8781325793804024987656) (lf 15944730714125) (lf 15944730714125)) (lf 16040714443) (lf 3244301) (lf 126450683084840)) (node (node (lf 90068884478223274941366282) (lf 8191102043237306908684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332690034775) (lf 3490133) (lf 1035930175722487866))) (node (node (node (lf 1409392645) (lf 137998104870924) (lf 1409392645) (lf 1409392645)) (node (lf 1531963) (lf 8560118002699601379364) (lf 1531963) (lf 1531963)) (lf 1126030764498763978) (lf 100064887046198)) (node (node (lf 7748434236364146507923) (lf 138004279394346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13356277897) (lf 16577781943) (lf 136348771008632)) (node (node (lf 55528357437477) (lf 8560027915313891016712) (lf 55528357437477) (lf 55528357437477)) (lf 1744981) (lf 3195163) (lf 94566456492076)) (node (node (lf 3288719403) (lf 7453232284685629177876) (lf 3288719403) (lf 3288719403)) (lf 15504023779) (lf 3408231) (lf 1026937271729553492))) (node (node (node (lf 581639) (lf 1130493676490096662) (lf 581639) (lf 581639)) (node (lf 11732412989545260630046) (lf 7305766428382346068006) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 69826438324303) (lf 1116994971498381370)) (node (node (lf 14429905047) (lf 1130511271360757822) (lf 14429905047) (lf 14429905047)) (lf 58829979607107) (lf 2056413) (lf 837764092583575592)) (node (node (lf 88859811120685952352403462) (lf 6789194527430081380360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103367511432038939215151126) (lf 3178801) (lf 981883683269722164)) (node (node (lf 3691421747) (lf 8191102048734865047574) (lf 3691421747) (lf 3691421747)) (lf 9003074085041038983332) (lf 9328459804) (lf 1117010363788755030))) (node (node (node (lf 1155211) (lf 1130511268944838682) (lf 1155211) (lf 1155211)) (node (lf 13624729795) (lf 7969822198936891752496) (lf 13624729795) (lf 13624729795)) (lf 16175145137) (lf 1117010364661170262)) (node (node (lf 972878684649324680) (lf 1130534363252768862) (lf 972878684649324680) (lf 972878684649324680)) (lf 13758980237) (lf 3187075) (lf 1053944574500093992)) (node (node (lf 26940786647049) (lf 6051225687487578062860) (lf 26940786647049) (lf 26940786647049)) (lf 16711885015) (lf 3547567) (lf 1053942375477149750)) (node (node (lf 9002857885867424759972) (lf 6789149501329412243482) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076870068535266164902) (lf 112159514787880) (lf 126452293746784)))) (node (node (node (node (lf 1204363) (lf 137997836435464) (lf 1204363) (lf 1204363)) (node (lf 66524279136297) (lf 6789149506826970382372) (lf 66524279136297) (lf 66524279136297)) (lf 136905372803301) (lf 94567329153068)) (node (node (lf 1695879) (lf 1130514568285077542) (lf 1695879) (lf 1695879)) (lf 1630279) (lf 2007253) (lf 1053968765970890854)) (node (node (lf 4228112407) (lf 6789095448238279049224) (lf 4228112407) (lf 4228112407)) (lf 1695949) (lf 3260687) (lf 8456503336)) (node (node (lf 26941055131661) (lf 7010555458514021908492) (lf 26941055131661) (lf 26941055131661)) (lf 69825364451359) (lf 3277145) (lf 8634112156672061128762))) (node (node (node (lf 9463472261) (lf 1130512367516958732) (lf 9463472261) (lf 9463472261)) (node (lf 1126004373065261234) (lf 1044926379994726438) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15906726061) (lf 1080963975456096310)) (node (node (lf 10182836931262867980292) (lf 1130511270421233712) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1777861) (lf 13872496543862660726840) (lf 8456044572)) (node (node (lf 125906229436579) (lf 7010510420318724866056) (lf 125906229436579) (lf 125906229436579)) (lf 1531270608053633044) (lf 3227943) (lf 1116987274044571692)) (node (node (lf 3154468903) (lf 7969822183543728963604) (lf 3154468903) (lf 3154468903)) (lf 15772475619) (lf 3482023) (lf 1080980467258097748))) (node (node (node (lf 1630343) (lf 1130507970141470742) (lf 1630343) (lf 1630343)) (node (lf 12819308721) (lf 8560145025396877279270) (lf 12819308721) (lf 12819308721)) (lf 132507192058063) (lf 1080976070084001868)) (node (node (lf 14563860629) (lf 1130525565012131902) (lf 14563860629) (lf 14563860629)) (lf 99740291233317385788735498) (lf 1810621) (lf 94564442800168)) (node (node (lf 126456052375686) (lf 8191183105831576469512) (lf 126456052375686) (lf 126456052375686)) (lf 8191327264458147414166) (lf 3391797) (lf 1026919679543509044)) (node (node (lf 12282405043) (lf 8191147084731138834454) (lf 12282405043) (lf 12282405043)) (lf 57731273252903) (lf 116557561364508) (lf 8634112174264247173210))) (node (node (node (lf 24740957921293) (lf 1130531060154433562) (lf 24740957921293) (lf 24740957921293)) (node (lf 1613893) (lf 8781505964177399201848) (lf 1613893) (lf 1613893)) (lf 679987) (lf 1035947770123173978)) (node (node (lf 50031738724379) (lf 6124949611188743929864) (lf 50031738724379) (lf 50031738724379)) (lf 5302214727) (lf 3252619) (lf 116554675683368)) (node (node (lf 57727112224777) (lf 7969687071156861091852) (lf 57727112224777) (lf 57727112224777)) (lf 2040025) (lf 3162439) (lf 1035927978309894198)) (node (node (lf 34638441930791) (lf 7969741122048971030554) (lf 34638441930791) (lf 34638441930791)) (lf 66527500755045) (lf 119856096297000) (lf 1117024657037197408))))) (node (node (node (node (node (lf 286727) (lf 1117018060370149476) (lf 286727) (lf 286727)) (node (lf 105015777091751) (lf 828746997589950490) (lf 105015777091751) (lf 105015777091751)) (lf 66528037642341) (lf 131950455947304)) (node (node (lf 94567463469188) (lf 1130504672546062372) (lf 94567463469188) (lf 94567463469188)) (node (lf 11953940565911115702276) (lf 8781560015069509140550) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 2023635) (lf 119856096591962)) (node (node (lf 85232590957989897477251082) (lf 6124994647185017716744) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 7449862223) (lf 3211529) (lf 1026938369496236072)) (node (node (lf 89464347826477860678582308) (lf 8560027917512914272268) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9224371956933029675210) (lf 3195211) (lf 8043744288718243676218))) (node (node (node (lf 1597603) (lf 1130514566271811592) (lf 1597603) (lf 1597603)) (node (lf 1515703) (lf 792723697592254500) (lf 1515703) (lf 1515703)) (lf 1925227) (lf 1080962875944468532)) (node (node (lf 1204243) (lf 138000520839210) (lf 1204243) (lf 1204243)) (lf 98531217821735768159698950) (lf 8121147447) (lf 1117021359777448042)) (node (node (lf 2886000675) (lf 8191047997842755108872) (lf 2886000675) (lf 2886000675)) (lf 5839167571) (lf 3162391) (lf 131949851967528)) (node (node (lf 130304007577765) (lf 8191183108030599725068) (lf 130304007577765) (lf 130304007577765)) (lf 14967062734) (lf 3514795) (lf 954875279644983372))) (node (node (node (lf 13221601413) (lf 1130485979774369812) (lf 13221601413) (lf 13221601413)) (node (lf 1548475) (lf 7231952430489609371686) (lf 1548475) (lf 1548475)) (lf 15906676909) (lf 981886982677020730)) (node (node (lf 14295408773) (lf 1130534360165761072) (lf 14295408773) (lf 14295408773)) (lf 1908953) (lf 1121531563521802424) (lf 136347495694364)) (node (node (lf 1026915284114751620) (lf 8560036922513145774088) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9003002018649834406036) (lf 3195179) (lf 8633913994989921583156)) (node (node (lf 7449600047) (lf 8191048005539336503318) (lf 7449600047) (lf 7449600047)) (lf 1603338648727339076) (lf 3408249) (lf 981902374967394390))) (node (node (node (lf 1188972292462395396) (lf 1130534358420930582) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515697) (lf 8191327237512327004198) (lf 1515697) (lf 1515697)) (lf 131407344877774) (lf 1117009265149542484)) (node (node (lf 1220745) (lf 1130525565549002822) (lf 1220745) (lf 1220745)) (lf 8634058124478226456714) (lf 69826438225983) (lf 954862082686615592)) (node (node (lf 31339370061863) (lf 7305793433487435923464) (lf 31339370061863) (lf 31339370061863)) (lf 53332287348821) (lf 3178809) (lf 8043618185729653817398)) (node (node (lf 1482805) (lf 8191210135125922136086) (lf 1482805) (lf 1482805)) (lf 131407277777063) (lf 9329164316) (lf 1053962168028708954)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117024657439916144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015642742935) (lf 7969822186842263846938) (lf 105015642742935) (lf 105015642742935)) (lf 13282196226605860028456) (lf 9329164328)) (node (node (lf 253969) (lf 1130534359360454692) (lf 253969) (lf 253969)) (lf 117111747289283) (lf 2056371) (lf 131950724382816)) (node (node (lf 119859250946186) (lf 7231799291609604079624) (lf 119859250946186) (lf 119859250946186)) (lf 1958095) (lf 3326217) (lf 1053962166686400552)) (node (node (lf 58827831894059) (lf 7010510422517748121612) (lf 58827831894059) (lf 58827831894059)) (lf 14832853197) (lf 3342667) (lf 8634058113476532584506))) (node (node (node (lf 1409359877) (lf 1130485979237498892) (lf 1409359877) (lf 1409359877)) (node (lf 16711622837) (lf 6789194542823244169252) (lf 16711622837) (lf 16711622837)) (lf 1126030764565946594) (lf 954863185889493046)) (node (node (lf 10134659219) (lf 138002265882666) (lf 10134659219) (lf 10134659219)) (lf 8486466157489704943750) (lf 16712130791) (lf 131950456062064)) (node (node (lf 15235080355) (lf 6789140484234552836104) (lf 15235080355) (lf 15235080355)) (lf 14295916739) (lf 3293463) (lf 8486466138791496826924)) (node (node (lf 1062952877965025420) (lf 747678904822841364) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 6913040483) (lf 3506533) (lf 1080980466318442580))) (node (node (node (lf 73735) (lf 1130500273425743892) (lf 73735) (lf 73735)) (node (lf 12685058221) (lf 8191183122324250886182) (lf 12685058221) (lf 12685058221)) (lf 69826572574827) (lf 1053944576446644282)) (node (node (lf 10256632915856606773254) (lf 1130525564609478712) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1663051) (lf 2056411) (lf 128651317035036)) (node (node (lf 88858040197222780681601030) (lf 855758700152176648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 52232775720983) (lf 3375405) (lf 963869284760207412)) (node (node (lf 11216124826914795094032) (lf 7010510428015306260502) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 9003074085041039229124) (lf 3219847) (lf 117656200675414))) (node (node (node (lf 221195) (lf 1130500273828397082) (lf 221195) (lf 221195)) (node (lf 5033730115) (lf 1044931877552914474) (lf 5033730115) (lf 5033730115)) (lf 132507192074417) (lf 1053959969877868630)) (node (node (lf 1777801) (lf 1130534361910591562) (lf 1777801) (lf 1777801)) (lf 13758980293) (lf 991345) (lf 981886979388424232)) (node (node (lf 57728185999399) (lf 8191327221019652587528) (lf 57728185999399) (lf 57728185999399)) (lf 1549291054346977364) (lf 3211583) (lf 837769594705231926)) (node (node (lf 1387137825643986964) (lf 6493992588950267789338) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 9076870068535266394278) (lf 100064886702120) (lf 1117018059967332448)))) (node (node (node (node (lf 1597573) (lf 1130488177992351752) (lf 1597573) (lf 1597573)) (node (lf 9076653868811560468630) (lf 8191210137324945391642) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136905372803303) (lf 94567328907308)) (node (node (lf 647215) (lf 1130504672680280102) (lf 647215) (lf 647215)) (lf 14295801989) (lf 9224480056518695862450) (lf 9329164384)) (node (node (lf 2080595991) (lf 6125012661583527231496) (lf 2080595991) (lf 2080595991)) (lf 14966972615) (lf 3162383) (lf 128649974775848)) (node (node (lf 90068884532267569981440010) (lf 855760899175432204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 69825498701915) (lf 3539285) (lf 1080966172667281466))) (node (node (node (lf 4630618117) (lf 1130500272888872972) (lf 4630618117) (lf 4630618117)) (node (lf 34638576050203) (lf 792724797103882278) (lf 34638576050203) (lf 34638576050203)) (lf 16175177963) (lf 1035927979182309430)) (node (node (lf 1220629) (lf 138004682096682) (lf 1220629) (lf 1220629)) (lf 1777863) (lf 2039929) (lf 94560953106460)) (node (node (lf 55528894308389) (lf 747672307753074696) (lf 55528894308389) (lf 55528894308389)) (lf 48933972254741) (lf 3277083) (lf 1026915281496997932)) (node (node (lf 3288719399) (lf 855765297221943316) (lf 3288719399) (lf 3288719399)) (lf 15772459235) (lf 3342697) (lf 1035944470984310868))) (node (node (node (lf 1122439) (lf 137998775959574) (lf 1122439) (lf 1122439)) (node (lf 11732696719070832476190) (lf 7453340380972290916390) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 69826438324271) (lf 102263642112058)) (node (node (lf 963870385950048390) (lf 1130512370872401982) (lf 963870385950048390) (lf 963870385950048390)) (lf 99739700883462732043010058) (lf 2056381) (lf 954857684640038952)) (node (node (lf 100066766635142) (lf 7969786148149640167432) (lf 100066766635142) (lf 100066766635142)) (lf 122610110881943) (lf 3244337) (lf 1080962874132398132)) (node (node (lf 3959857203) (lf 8781397859094644441110) (lf 3959857203) (lf 3959857203)) (lf 1892455) (lf 94567328481308) (lf 1026940568519573594))) (node (node (node (lf 1269899) (lf 1130512368456482842) (lf 1269899) (lf 1269899)) (node (lf 14161633475) (lf 8560118009296671146032) (lf 14161633475) (lf 14161633475)) (lf 1085498367919587504) (lf 117656804900950)) (node (node (lf 1269787) (lf 1130534363923857512) (lf 1269787) (lf 1269787)) (lf 13758931085) (lf 3195139) (lf 102263037575208)) (node (node (lf 57727649128485) (lf 6125012663782550487052) (lf 57727649128485) (lf 57727649128485)) (lf 16711885013) (lf 3178821) (lf 1080963973644025910)) (node (node (lf 9002857885867424759956) (lf 7231871359099246788634) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076870067985174806694) (lf 116557561364520) (lf 1080992560946430048)))) (node (node (node (node (lf 1335435) (lf 1130500272620437512) (lf 1335435) (lf 1335435)) (node (lf 66524279119913) (lf 7010510435711887654948) (lf 66524279119913) (lf 66524279119913)) (lf 16175145189) (lf 819754097556504628)) (node (node (lf 13825556614) (lf 1130522264866586662) (lf 13825556614) (lf 13825556614)) (lf 12027664488512300269574) (lf 2007221) (lf 1080990363735162982)) (node (node (lf 6375596055) (lf 7010456377123196321800) (lf 6375596055) (lf 6375596055)) (lf 1974479) (lf 3293455) (lf 1117018059967332392)) (node (node (lf 24741897609229) (lf 8560081960708442816524) (lf 24741897609229) (lf 24741897609229)) (lf 105785658228184424664121374) (lf 3342681) (lf 1035930177333149754))) (node (node (node (lf 10000343173) (lf 1130514566540247052) (lf 10000343173) (lf 10000343173)) (node (lf 9224227824150620029082) (lf 1071947978161602598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16175177957) (lf 1116992772475125814)) (node (node (lf 10182981046450943836164) (lf 1130512369932877872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1908933) (lf 136905775456473) (lf 819749693805658140)) (node (node (lf 125906229502117) (lf 7305658325498614562824) (lf 125906229502117) (lf 125906229502117)) (lf 1531272257522401300) (lf 3309863) (lf 6863008549512073887796)) (node (node (lf 4228243499) (lf 7969849205141493235732) (lf 4228243499) (lf 4228243499)) (lf 15772442819) (lf 3359091) (lf 1117009264277127252))) (node (node (node (lf 1122313) (lf 1130512368188047382) (lf 1122313) (lf 1122313)) (node (lf 1564857) (lf 8781505954281794551846) (lf 1564857) (lf 1564857)) (lf 1080995317913796814) (lf 1117004867103031372)) (node (node (lf 1237129) (lf 1130531062570352702) (lf 1237129) (lf 1237129)) (lf 129206375243971) (lf 1126034063100707004) (lf 1035922479140667432)) (node (node (lf 26940786663461) (lf 8560117987306438590472) (lf 26940786663461) (lf 26940786663461)) (lf 9076770979996205891734) (lf 3424565) (lf 9150639001836842729524)) (node (node (lf 12550840499) (lf 7453313350578433622038) (lf 12550840499) (lf 12550840499)) (lf 61029808136231) (lf 119856096296988) (lf 8855473103149164445786))) (node (node (node (lf 42334217707533) (lf 1130534358689366042) (lf 42334217707533) (lf 42334217707533)) (node (lf 55531042086981) (lf 8191246182614638837816) (lf 55531042086981) (lf 55531042086981)) (lf 1666396739890462770) (lf 1035947770391609434)) (node (node (lf 50031738740763) (lf 8190984947447971807240) (lf 50031738740763) (lf 50031738740763)) (lf 6375989323) (lf 3260675) (lf 1026937269984591912)) (node (node (lf 31339370061833) (lf 6125057699778824273932) (lf 31339370061833) (lf 31339370061833)) (lf 1794139) (lf 3211591) (lf 9150639002936354357302)) (node (node (lf 34638441930775) (lf 8191102050933888303130) (lf 34638441930775) (lf 34638441930775)) (lf 57731273498665) (lf 9328918568) (lf 131949851967584))))))
set_option maxRecDepth 524288 in
private def p16584 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf3605a8129008a01d402d80d509a2096c04f81fb041e0bec55586d303321b541e6815907ae221444388bd10b2014405688d107d222fc067852d0a02160c150830904e22302468c48b0906234245ec48b090622f4468c30b07d9232e0bf818311a122f60dd82fb02520fa40e5881300a202b445e80a502fe0264465851b09fa14ac0698353061a233a45ec4cf099a12342418825103a0c241868a8f104e0d8c414842906a61f0a281c5030ab1221e438886f02fe060440b81cb10f9221624584831592159c18b83ed0396204c08b881990e205fc40b481390b605fc40a43cd899e0f34371ca890acf151443d811f10a5151608b811b10c50f360fd84cf099a151443788a710b202b41e68aa3062e230456088c2800b001415043cd80a222e4094805b0916120c0ac83ed0396207c067852709ea14142b3822103ce05241e688bd0066019a2a2c6d505f604a402d848b0906001c0528545103a0b2418583ed02b1151618580a50252016c26784cd0916120c0ac83ed0396205c1848a8f104e10a438741cb89ae123c24080e7082a07dc0a440078376133c26681cb0e661554003805100aa13d442b885f0a8a2a8c0ca842910c11b56037807110d91b4e094804509ae123c24086e303ee050a05ac07500b6035426b84d309a2123c246848103562aec12d81fb040e083c0fa809f1556221c37180b50daa2064369888503d222a442d88b910e207044094885891e123405a884f108e21240dd8813822e01bc17d8075091a122c02880ad0e6602944098ac5110a2082409c075091a122c4098885807a0c24185808b152e0bdc13d4819910a206236ac6d5110a2b1c0cd8ac990de045c42c4ac790da045c42b488590aa045c43446d589ae134c0d586e3110a1b5440c488590de221442c88b9109e02b456246e380ea1b8a562c05103d208840678ab90acd1b5603a819b10da215c02880ad010e00ac01e86d51039206626b84d3035601d4442885510d202b40438051005600f436a881895731734293488789a2096c1038ab9007a221a561c87102e621ba560c42907021c3a55fc35301a52af610381568a6f16ec29b4887957a2214443817f10312af655e881f02f222e255ec17502e6208255dc0151573135c26980750de706ac04345c989a2062c37b84530de5035606a8261118d104e280852d019d035620980d509ae134c0e481aa897706dc029873288272ae406a81a5118e2aec4168413097605a40bf85c9114912ee55c8aab10fe104c0fd8abb105a013c06a81a5118e22dc0da8abd09ea149c29d8739114a083c43384bb022e033a55ecab901aa06944638abb105a029445b81b5033215540e54abb89a2096c0768abb091e120c06f821495772ae402280ed00ae01d426b848f0916120c2408129013e056407382ad03ee0fb420a8148957303541308ab4956f173c29a4ab589ae134c0d740d5916e098446380d5033a211403a819b111e2ace0228086956317342be4aaf8a6a2ab62e78518955713442678077021d23c6247848300b2016c10a84128dab0294159c0cf00c2149c2e68504828b173c29240d589a21b5406a822304b5035636a825d118e0acc06a84d1028a223c0af88a5040e096a36ac2b301aa234c36a8145111e05ec0b988f7118e1cee23a81d28dab234c15980d509ae13442478483090207d40fb8049028e04a4452825b042a05b406d882c8b7f174c2df46b785ea0b9a25dc0a7015a12ea159c5eb09a21b5426786db0d6e043c159414b8a7e0264281851e8167134426780b2828b051400a814a8e73049c0a740b38166044a399c1cb01321cbe2aa85cd0a2d1b8e02180868dbb133c266830305fe13064748aa311dd035606a841389a2096a165c4cf0dca1b6c1cb86dc8587016c097c12902ad0356269848b09020354097882d05960b0c1e7412f825e120c240841304561312209c12f01aa130420e841311a61cbc37184eb0dc91cbe0b68179114a223c36cc05b02520562097c6d90e7604ba36cc0d509a6122c24082bd079d172610388d281ab035424184810b91035606a873d09da1cca25dcaa910fd04be20f873d09d61ce206ac8f1025e2294397820911a612ec47b80d5083e2aac5578369155a1b62557c6d7155b059c0e988c6955713542468481052a0d12554c4d1099e01dc089472f825e23c4269848d0916120c24088670e760f3c47b83ef0e5e0ac41af472f899e1cbc1a7835111ea23a418b83aa8e5f1cbc20286d88e7713a420f84ef0e750ace07e887e825f081c10788d311e212ec47b886700b623c4269848d0916120c240841502b204a41e9888f05660b141af88e9105a0d440bc86d8825b04b409784968abb17442ae4aa7893e07740fb4aa5896612642e4c229098d15962e985648b4312740ef80c903ed164e2e485928adb0c3404f423b847616842d3856c882f126420b84c284831344120455f8b92157a1b0c27506c12a8e03c831104ea0ba2550c1cd153f14ec2e68554848713441214a9d86b20e8a54dc583153316ec2964a97813602740144a9589620e92549c31b013d2a4618683a2951f0dfc5448a8a899712642654a8d899a13443d1413b818604ec014436180f20c44171435d86c2121c1ae4a8b904e0e04414414180f209cc0a04a89861a0e9a0a0c2ef06120b8a09ec141027a00a22d5c5d10b550cc619783310051) (q (ReplayFast.packedGroup 6 0x210c47482fd11dd212635b88d8908f1e040dc88aa8083133c26682ff06060102397c0990e5e073a1f2c8c507ca22fa40cc4cf099a0bfc18188d9101b2a8c46b480b901607140e38898901722940e188e0816b02d447545d187be133c45588af09ce0e043f0425789ce08dc12b415188521e3a0a5c14b02a1138621484e082a717440a947bb885222aa2e8ca9f039d17062e885c108fd1e8626687a08f73013c0314781837e06d445d43eb87d6119a3bfc42911d51dce01980628ec3133c266889a8ebf071c45b4753915607fc45446dd91b207fc46642b3809e17a42d2853f029e002400182b28bd3013c286852f0bd10c1e18386dc8a0314040a944f7801e026455684f68e9b16942a6474790fe08dc45b45858ae6161238bc23701322abc08146cf914e08dc45d45098a121452067c0ad019d1aa611b819289ab0e543f8445d88ba2342087caab021e21bc26a88490e2e03a407388188a87133c1d2410f84c2043c24784830a86089c109454389aa036442444d5821e089c087871710e2150c10f86a909a91b3603a81a515651aa6438848f090603bc0718817042605fc31cc26110dd135605b84d50902120c266848d068e131c3dc80bb0d99150e05b848f09ae12040fb84cd0a861d7c27487608a87133c26687530ec2120424184c706ea1d341d2839b10f5061e43184e710cd04460c385610b7a150a087c6a902222b4c3a38639021e21240598aa9108e008c10181571095043e266874715a6094c35584cf09a2043c3a38ad304a6044436787728eeb2b0c40646cf89aa1204266848d0d9e08b40788761068e02ec3dd47738e2e135c240848f099a07dc43882190ec10d6e241848d06c6038c1ad46a9899e133426887810ee618ec0878775072e2a2443d4111899e1344354807701620442354cad304a2135c35480e904d11aa656980e7102e1d1c31c87170d5205b40bc88688d532b4c073881701b2214c3a3863910e208cc3bf4639899a1aa412986388eff1334405877f0f0121a656a886890171d1c5698717099a094c101880d10d604bc434817d10fa11d4405474795ae2a3442980d90e8d2a3626684d10ca2133c08747a188e2118a3a3c4d1099a135c240848f0f421d1c11681f68f432b5c26684d10eda2a3438b82190f42216a56bc4cd09a21db4546865115a607fc3d084cf09a2043c43847a184661e8256ac12f10d52b4e268825b15a32aac4394acf81b2084a42dc85b016621c22c8c5d10b211c5e266872509da1c5a566c1cf08d2117a405c4ef10152b2e0eb81ea9593236418088e0958b00cc0324ac389e21fea3bfc4e90efd2b06266830f08da118a292c5250b9e141a55fc86d085221e2545ca8b102d0e7607f839d10f52af6187809e957706d40db8890814f014445988ad014e047c55f489b86060bfc44d4aa186120ba227ec22d028513d626784cd115e2a8c45644bb80a606ec04c851b09fa14f428b84f50aaa133440984bb07ae17243928451039d0826268820904b514262e28508953b10a444e4a97899e1334180830511372274551889a8da7014404c86d301a520f626784cd00f22a8c17382f510792a3e076881c91971344247848304be085412d48bd913a0f7c472488783f61ce241ac4cf099a21ac43c83df154621da3d0c4e90f411f9627487e48b7f0f2423f85bf0b51138627087e68e6701cc443805309f222cc08d88350e65221e052888581be207241ac4f91166046c03980530332219404c80a501462074427883490cb014c268851b09fa14f40a981fb04b51406280853c89f30c5c27c4859889e1f8242ac89d104e204c0528aa0839b028c0d081cc909f01d401e80868d6f0c2435b484386020c1447248398a360262002c0990a2e146c27a84fd0a0a1604002806490630264150851b105f17142c04813824e054235bc075099e133435b46e184e20d4c15344f9899e2a72209c4cf099a0c0418281cb91822a8c45f40b380ee02ca05acaa311cd001e05a80d509a2001c4538835037601b4051825b03f6083c42b80a70396104c5558ac68827014420941cb899e0c1c54488b2814f029c0568aa910d9010643b8aa310f1001e27c80d5038201c405a825f156a016c268825b03f6083c0038839105e072c0cd88310252134c267848b09022a244208307023e1b6c408804105920b041e781468db70144052817f0132145c28d84f509fa141429585e980c2000406741cb8bd205fc0e588108bd313342f586e1013e10a4184883e839706041648842800f0704038805b099e06740518007039617ac36d86e50bd20e742b688628397216c02d8813030205cc4328855025201040e581588bd3133437086e50bd211543994007833a01c402d8007014606740e0807109a2133c427809f0c2a184407e85d6909f02b408b805105f6104a003c007155621c2003c0a300b62aac003817f1586205c434812902b201044434007899a17ac37086e508aa001c2b6856689f3035405a805b09a220dc12d81fb041e13e4415c4cf15112086056841289f321640e0807111860c1c27c8aab10dd13e608f8051015a208429584f909fa045428d884f01320284073881e9043047c02880ce89f314a427c8535020a0e044608079079b0c2404f40b580b602d40948abd0799104e20980988da714ac280c5c50a35104e209851c87d3232c41081811055) (ReplayFast.packedGroup 6 0x173428280650006052a471c4e70741238604188d1899e134447388e909ce1e4411b88ac919b0a7414f82a504d609c417488bd11dd223614e888b8916120c2668ae49093133c1d342e9899e133403c82e8907f23c404f48378376071444940839056020a410c05b013d1bd62458483099a1bd23cfc2fb074d040611b829d05fa04044214725899e1bdc1d5834b009e2a3439243e5809e0f5c0a5816902e20f92392c8e909f2219a1cec11900de0e7237bc317063623a237ac46308ce11bc1f94657899e193e18983a68ae309c4186804f099e0eac1a5829e8ab30c5c04f41c7838e01bc08c804f0132146c2e28581099e22bc4488571115a13e418b855910ad15c602784cf04e20f7c153834b074915661d580ad04060d2c3694557823201bc02784cd0636155c1f58463115a193c2ac85810b8a146c04c81b915bd155e08c85570bd215c432784f91122229c42b81690567080c159464f915a17c617e88ae8bd306e40e188928ae30464037804f0132146c2e285810ab222b4267831b07560d2c08c806f09f222441ce88568ab3133c18d83ab0696013c4578271053d155e18d87a0873b02b410186d28107006c041419791ea0704182806f009e134404c851b0b8a14ac0cb88a104b607ec10780cf10c5065e0e0830500de013c093826107be052c0b488c28107020c0cb88f50916120c26684d111d60e7405280a111862104130807511ba22cc21482370c9e027c18588e70aae0fb447983d90f39155e26684d108ea099c37a81d3119e05e40d2888c8a93228447a848b0906133426888e707ee12ee1ef879c873b020c0cb88f511d60c0403780f7009e13442a488dd11660704214839d1142096c0fd820f0ace208456b439d8106065c47a88b300de03dc26684d104c2230c0b4872509760e7437a45498106065c47a889b116515160ce8abf0109065e0cb801b899a133c03c83090035144e06a88e084af013c45288c711c605a45624085805a02120cbc083070223bc183811b00de013c26888af0382095c2a288d904b607ec0a980990a3614742e285bb0a5614f42b88513032d054e05281528a8b22bc268823709ce196432b809e84af020c1c088ef115e0704183811b00de013c26882570132029405088c1107e098446c823709ce151413388cd03a61bdc0d281791115151618588e509a211d422e88ed07b21e7a12bc083070223bc45781c10236013c268851b0b8a14ac29e82570a8a236212bc51d0b7615c412b88ee832f0704268889d04ae236412d81fb032d095e0e0811b04ad151612d81fb032e144c44e4197809e1ce40b68169119a097446040838106063603c8315099e133400d4083861e0634475808300de1334268846308e211b446188f3030622cc0cb854500b217cc04f4197836a060c05284cd08ce0f5c027851f11ce0fac45081271026052c29e82d30b8a15240cb451f814a0bf400242e785ce145a28ac169039e2a7c39c4513841e033c56b44fb814a028441b445f814a0c0c1ee800485cf173422f8555041106361c0811b00de013c266830f08c6119c234847108da0f5c0c688af118223b405281b50306073c2ab85590b8a169429e851f1026026444e830307d623920c6c4cf099a06320a9c2611181040618784cd08c611c423684d1118223b40c181010be2027a080c8c109ae134c2688075107e06bc0ce8610810703fc041810110c601bc26684d102a6237412d81fb04c2097c46188cf116602940bf81b50bd21b6c2d282fb0ab2118c104c469039d040618784cf099a04040c6c07900370ba400d809e82030c3c266846707ae118c236847102020e0404180ff00de236446088ed014a232c1f588af11ca06d4181800482030e0426784cd046e2ba400c801b013a2342041c04f099a1344041815311ba082412d88cf03f6083c450816d061e118c233846908e20f5c08088c282a708dc459408380b2013c26784cd09a20e04574808315a6096c0fd820f061e2bac560846308ce2a8c476846908e20f5c44e81711182040605281b702a5020e02c8ae90702040407e80ff00de013c26784cd053a0c0c573830f15d6212446c80a1005a01e417382e905d609ac04185150a2617142e784fb0a32003c0c6809895d70c3c2458483099a1344560825b08ce083c1f94ae780b22b9a574c23707022b9e18788af00f2027a572c46308ce11b41f948bf899a118c1f58471117d2b0e2468483053a0d8c26784cd11ba2174470883b06a61adc56187c295c71234241829d06c6133c4558857116622dc1a984e70f8d212646e883b07022122570c3530f0d2b7e23888a689c3138446c485f90be22b446b80ad15bb08dc0844adb90ba2184434887495b3139c3bf45218a42026244dc237099a134444d4ad790c60e04430475f8ebe06fc0e088d707d623823afc8ab115a0fac3af4ad589ea0c0445b47478ebe1d1a260c4cf099a1302569c4cf099a235c46e8aa307022362561c42911b1018e00080628e8f22ac0e088e0830f1b5426784d10e8e1e4408480ad030d1d1e3a3823710ae22cc273835307412afe17582e6955f013c0684aad821e2afc43f4aa9907e21141c0887588520b723afc1bf0ebd1dce3b98874951b02b406848d185d222ba44dc42909c61e8a1f5c4cd07d521a60df82370016003408482d5032d00160c1804f0009212e55188ea9087))) (q (q (ReplayFast.packedGroup 6 0x133c26680651016026428b85190b9a173c28285350a8e161c03481c70002235c2898aa311b221d413782b111a9000604181c11016156403784cf099a134411b878f021200240c9819d107a000454e88a4800315640378083046e0424000804f02d201820e3c0690ab201bc02780651016026428b85cd0a0a018c3ef806900ca020c26788b709ea22b40e082cf00ba071c55f815080d31564037804f00ca202c04c851b0b8a14f428c85cf0a8e14d428b85cd0a0a018c14e806904ae08dc44c851302d20f7c40942578906122c1fb814f010601bc26784cd09a21e3c3c8864702121e3400480ab08a6064c4288257033206740258209810e2112034c89100ca1564037804f1016026428b85cd0aaa018c0b480690412120c245829d07ee020c26784cd08be0f7c367872488bf053c037804f0132146c2e2852b0b02145c2e6850500c61a1412b88f508be0afc47b406980ca120c245829d07ee1564037804f1016026428c85cf0b0e0c3418488b70ba22032032c55900c6053c037804f00d201943c080990a2e1734282857d0fbf235c44c81690f870ac456288d48afb01bc02780990a32173c2a38535061e018c0a78083099e134411b8647021200240c98199033a066c2be804f0132145c2e68555099a05a41f28acc80cb22ac2ac830f00c606e4032457d90662acc4404069853a0c3c4454063829e020c26784cd00c601a44638007112615f40e58731914e10a43f3870f02da22e411987e48afb001c44988c709ae133c245848309a61334268829d07be0fdc3ee878d114e10a40c588c10e621adc0d7406980c6053c037804f099a13441878ac1118a096c23388a703f60f5c03488bf112620ac0b881bd1186046c2804069831a230418784cd08ce0f5c268825b15822314027848b09060a7413883f30542081c2be80691171018e0a788bb0232018c45347bb846e080c3b341cb899e13340e5475f82fe05a412f88968b6b17042da46cf90b21f72031c06f009e053c3c080990a32173c29a85170b9a141404186cf00c50196037804f0132145c2e68555099a22440b4806507ae2b32053c29d116622bc42b8271014e0d4c2988585053d1c9626784cd0fd21f8c22987de832f202c41b80d4829f020c26784cd0392053c02d819705f61c9445f875f0a26027c34384550d011d7e18380830f3e0542392c2fb053a006c3d08842832f065c1308559905619f20cbc261032e053c02d81c9010601bc02781c1117e1d7c04c851b0b8a14ac36985590ae20e4a369c51300361eea2b8c4cf09a221a21c9c4cf116e2afc45541c1861a0c3c0e0839308ae0e7c0a844578616235a1cfc4cf09a208dc273879087270c3c18588e883830c2c4564197829e020c268839f04b607ec10784570f4203540e083931092065a22bc39f029e134412d820f03f6020c18780d503820e4c186819687270a74241848d07260d8c22b41c1873e053c268825b041e020c037804f10ae006c0e0886101321e2c0a5851888af01bc26784cd015a0d4c3e187c708ae1b4a1cfc08300de013c39287a10e8e026428c85cf0b0e212c2b8806f009e053c39287a10e8e026402d8083099e13441cf8869846e191c04f472580de013c392830f0e8e026428c85cf0b0e0c3c186880c8e4b020c037804f061e1d1c04c85190b9e161c392884b9156144c00d878b11b11c96037804f0132020c26784d111e20e7e28e85bb0b46020c24084cf090622dc273839f09e613c43f487eb04ce11d4262455980b6020c26784cd09a205441d58725003620c411b878f0c8e10a42ac88e490630d2c02788ad06b22a3442b4151899e133426888e7116623d4551823702a223aa2b8c51b0b8a160428c85cf0b0e14d4041806f009e133c40683ab0696006c14f857100162b72406c08300de23d4459801b11d61e2e1388874832f065c4594787899e13443c8878b07321e1a2b8c51b0b8a16042b888ae8cfb046408d88dc80d306142e6850500d1130643480d5060e0c0400d884309f223aa0a7c2610981000e28b851b0b9a1714282853d009e05b40308003029d140628080988983020c26784cd098220c417d87a1159219f44064831898220c441588dc9063130404184cf099a046c41887a10a2619f446b805d15461eee46c809f0cff133c26687bb0d0119f62898899099e122c241829d07be0fdc33e867f013d20c6260889900de013c184830b061e236446b880b0a2609c41ef88308983020c26784c105f60e9c425479f899e1e7a425c4cf099a21a418388f5060a0c0442588d090d30bec3d044c190561302342c4cf07560d2c02788cd0e49130604184cf113e1e8426088a1114a139c34288688983227c3d0880b0106133c26684d111e60a7455184c115a608dc3c78ad90f212b4e459805d0106133c55fc4e710d31a1c04f44c1823201bc02780990a32173c2c385470a6a020c26784d1116e130411b812710d20b5c323810703260bac0408199011a2112479c083099e122c24184d107ee23cc468489f861e202c44f830b11c1227e08c806f009e026428e85bb0b46020c267848b09060a741fb8abf1142229427388e30fc20d341ec889f058e228a55fc083099e1344479c8f307be1e343f08237153f139c45948f38106133c26888f5116e23c611b84e50f2123b62bf814b8b9e161a031c0630211019602780990a2e) (ReplayFast.packedGroup 6 0x133c43788530daa21fc05283050132146c2e2858106120ba4135829f06960d4c1d5887a8227000402780b310de1b5443f80a5060a026428b85cd0a0a0c2417482730ee504060898025154101060208100812f025c433404180020c3c0a9804107d62aac43b4041829e0c3c0a98aab0bd20004267886f10f221dc43580a502d201041d5835910a604741594041800221b4093807310de05a4052804f099a001c43d804101320f94173415395560c3c0a78001099e13344378879037201cc446846707ae0f9c43e851f1512001a0a8c781108e229a0a7c01b001a040655580f780022ab204bc42910ad020e45b83df112101a60e1889080c72ac4282400d861e1e82003c11d0242218c059887a8003133c266808300020294006806309f601d435b815300d203540038731112501a6187825f107d018e130800d80de020c000809100c6003404b851300d2016c36984570142006c46c878b0b1217142c0882b158609c446e804f053e038c1a688da812f020c034801b00c6133c26684d1046e1e3c3238821061a025c1cf877e812f020c006806909a2133c3238821061a23d4185830d01060d6c3c3406980c6020c00080a1001a133c2668069105620ec28988dd0d6e1382043c8990a26133c2458483099a0fdc46b83df0fb901a60318083001a133c034829d010e0e7c5448150810f133c268808300c608dc00687911512139447a406989a2133c0418063046e0034245848307ee1e34377800d099e020c26684d10f1e1e4422988a5091e120c0b6814d11a61d9c070821680c7020c00688b7105622ac031805b11660e4c273830b03822b8c45984cf06b6038c3e3834d1161018e448882b001a22dc04184cf00c601a4468805d157e22ca034c4cf0916120c14e83df07ee2a7c3f0406381060034245848306160fdc47083df099e13343ee87e1089e0c7c392400d8002029404184cf09a20c3c3d088a709f622ec03a82370c8a027a002cab70afd0006041814f0002025c002806301aa001c0068305152e2b540b4806880c7001400082fb029e020c02f84cf099a134412d846303f611a40318ac1031a03dc02d82071512027c04383e90bf903de04b882b010e02d43b088a0816b013c28a408791820bfc4614063831a22bc17f882b116500160008083099e13342688005010e0c1c05a82370f1e1e4422a8062816b000404383070f3e2372043c00500020bec043805b07d6063405a88d705fa236205ac2fb010615c2043c0870002025417d804f099e02d407b88191132237446b816907560d641a5885d015a2abc29385cd0a0a1f0a07bc4cf151203dc26884cf0106001411b8087114205a437740f78002021c3b08169000a08dc2688083099e1bba05ac087000a000417d84cf060602d41d388dc816b000418182fd029e020c11b80b50cae040205ac4d7099e134c26888eb0d6e06bc42080a7833a1caa043c14f0002133c04381cb05fe2a2446140878002053c17e83031182195c46140058002133c0028307010e0c141808a89099e133405a4087899e018e54488f4801b104c4634005800222ac00284f5059e0bfc2ab88b2800b0c0c2f88657116500060a7808300c6000400280d5000e065c006875f00d3013c02f84cf0916120c26684d10dde1c443878453031610a4227870d10aa2a8c1fb400d829e00040028007032e0354031808300de03dc02784cf0916120c266889102d21c4438784530e1a0fdc14e84f50e662b1c4328098800b0004031808300be133c268825b061e2b04002805b040e0fa42fe809e800b13340318005036a0034187846308d22b04037804f1056228c450818302361cba006c063000a06d400084d104b607ec02784cd02d21ce429d85cd0aaa073c005c469061e118a002c00109a2096c0fd804f061e063400283eb041e212405388ac800b018c000830f158222d40c184cd08ce0f5c0c688af09a2096c0fd806f01ee013c2458483112220ac1f98abb0a021ccc2b3400180c6053c041806f009e133c2668559108e026428c85cf0a6a151c2c38001000a002c034851311ae2a8c46c867f085221d416d800d05d606540cc819d011a20ea034c1c1108e156403784cf099a134411b878f0c8e042400480ab015a064c0cc819d033620f40438adb073e10a40a884f911c9002e00280010ab201bc0278063029e211c04c85190b9e161c28b85cd0a22020c26784cd0016144c3c588d900f21adc18485451075002e00280010ab201bc0278063029e211c04c851b0b8a160428c85cf0b0e151c29a8083099e133426882370f1e1e443238109001600240558193033206740cd8069010e0e7c229880d054e0d2c1d5408790a221144478049010d01a626884cf010608dc323879100de0c34184880d1552139c04388510092223a002c0010ab201bc0278063029e211c04c851d0b76168c28d85c50a56020c26784d3116e22ac0328005038222b403483ab02a2139c15c8477116a11ac3f44069916e020c1a5883111c60542032c4d704d1001645580010ab201bc0278063029e211c04c851d0b76168c28c85cf0a6a020c07b84cf151203840c340018ab201bc031814f0002211c266806500d20c3c23383eb07ae0f9c46b800511bd01a602d8083099e134411b864715790196266830f08ce0fac1eb83e7115a001445a40018ab2018c041806f009e)) (q (ReplayFast.packedGroup 6 0x7e62ba856283ef169c2ca41f58b7a16b20f4c5d30b71073e2e985b2839715cc2db41c78ae6167a0e2c5730af5070e2d28568838316ec2d141bd8b7616720dcc5cf0af106de2e1847e801f13fc00741b5849216820d5c07905c5022e03a808a832f126c1e8415780b6055a0cac07905c9064e266842e82b7016c0ad415980b605620aec05b02b90636268823e830f12642614155893a0d1a0a9c4cd086505462678388829f133c1c340d780b2035a044c0750111023603a808c825f126c1e7412789360f52091c49b07a5044e24e8348821f12741a2410d899a10c2085c4cd08690406266842c81ff127c0fb40f7893e07e2079c49f03e9035624c84c4819f126426440cd8932131a05ec4d1048902d6268823c816701dc08640a780ee042a04cc4cf0715025e257841680030004412409380022072043c001102d020e1df802880d31584032c5bd0aa5014e12681aa80830dcc25884c28073045407489b480570174157401b874e0ea41998388802b1374134400d801a27440ff8a4a801b080c0fe89de801715cc2c740078b9a14ca001caab000601a40058003800e000c00680011046123c24180151192037c10988bb1156016c26b84d302ae04a444481ab1056066c0b982cb11b900560038064801b0004411808309ae134c04981b1007a01d4044831d1041001e003800d0035001e0158237001a001c00184d704d2010400a8038800f0004267882d1512001a01cc03900ea135c269804102521bca020c0010082209402d84cf090613442468157041620ac40a8a8b10520d8c57040398002207c26b84cf09a606bc5448052805700ac006c0030daa00343a381190072025c049819900b6123c24180df01da084c0ab81230d52151c2e7856f046e021c12a86dd10c1021e001805b001a046401c8097091e120c26b808309a6024c0d8803d01be03b410981570246057403a808910420bac17d82ad010d024e04981d2812f0004413889b105900e6001800109ae1204267848f0906134440e80831106037c42b80ed01ce01440568753019e22a40fa8213109a149c01c81e90b9a1cfc3a0852301fa02f2041c0ed0105024e133805b091e120c06f821302ae057400f841908ba2082043c483091a03bc1af80ed046e06fc08c86d5099e0e9442781990d52151c2a685cf0b4a15bc29c858d04aa021c42f827105ad021e1c08ad703fe233a041c05b091e120c09780df042501ee094814680830c641f540038082000c034c0010036205a032c00101da208a003c001000d0106001800109ae010403288268083000c015801b0081019607682688083133c5448001008220a2029c001099e134454580a7102100ae0328001151d006e0768064801700345564007951620a41cf881c8007122c24184cd09a2000c0038aad0232045c33e88d9113222ac289885d09f210a41fb88d7010e0f7c07f879c800f006c439811d000e002c429401b8232045c33e885d001713e400d40038daa0004005800d155a020c03480030576208a001c48f0906085c00184cf099a134411b802b113a21844778053024e02b4101876f0eda139c22988eb02aa0c5c1d5853f0696169429780d28057123c241821700060a7401580930406226c433402b846e133c26684d10c5618b43b3876d05a60e0404b842905aa02b445288f50dee049c1d5834b073a034c29685bb09fe152c0078193005601ec0cc820880d3020c0068aad091e120c00582170002122c266848d07ee01a441188d91132235c289885d07be10a4043877b0702080446e88c901e60d7c2a140698906003424583f701062ab4247800b042e134411b8069113a218447788bd04061daa034c083001a2ab4005882b00d1024e44d88a480d3024c0344083801a123c241800b042e000440e88ab1122215c10182bb116e122c24188ad07ee020c271877c80d3123c24182170002133c268881b102a208c54587ba8017002c0068aad01be01a2049c237099a134404984290f46139c2a440938906122c1fb88e911ea0e0416484cf09a208dc1cf878d114a0f7447b40698002133c2458483099a134440d8823104e20b411b84290f1e2a2c27c83f709762092020c3810002133c26888f11045002e00088848007000c0df81bd1131000e03488aa80032aac020800109a2096c1078003099e1b8a000c04101320004436814f000221bc4358169099a133c0058aa3059e0104087848b0906024c06a83f7106a172436f86b71569024e001808f0126010426684d1062a096c23181fb08d202d2005c00b0082026605988ca8017053c000886b10de0004001808f0126010426684d101ee21b412d81fb001602d200dc31b0de9000e00d80031556000407b886d036a003443740039556010400184d104b6083c10381fb000221e407b86d510e2214c006886f0db60bec17e83eb10ed000e0018aab014a010400086388007000c555800110d606dc0e2886f001a21fa001caab00060004437887910d6026417f882b10f502660b4800110f201cc020804f09a2026428d886d0b8a14f4443825a80070104000804f091e120c268825b04ba07ec10a80cd0166216c43c886b00e6000c2608098808301040008ad08083053c00084cf008205440c681010c9e001a080c4cd099e2a8c03c800109a2044c080887682271334267807909a2044c0808001009e) (ReplayFast.packedGroup 6 0x1dc1aa89c713b616640c5819d0b8209a44ee83ad0542042a133c2010406096c53d4263934e25cc100899484bf007c0ab423b8696026c1d181db00ee185c2eb86130c2a03f4194839514220e0c4e381ff0475088600e834b03da07d61be80cc83db026c03c8077090e0ea404c41b78c6a13b432041a784fe268a0a9c1f7036d05460a9810b086e119200ec2330386007411084ef01e20e7207bc1f50ac103c6126807503a203da076c1d503d9007611981c306c608cc0e1808702a2098c15985d5003e055c133825f01da0f3c07e85fd071a00742fb85ff01e20e2c1b681a68567007c0cc801109fa0acc00f81571432099c513816901da24aa159c01f02ae066407682b3126e05f40ba8a3d0e7628da159c26707a9098e133819900ea004400f825f04c608dc1ab84fd07a5098e0cc8011003e0f920a8c0870466070c0cc83bf0022007c133825f01da0acc1e7818b07be054416a8262879f007c0ab8077138627c45028a091232080c1e743d582c6057c4a543cf82d217ba1c5c075136e29b451d8997129e04540b485d486af067c0cd899c84c7098c26f80790022007c0a38245087e13bc35242b384c6097c133801f02ae066403c8075002208b40a183d507160d5c11b82b3048a0f441e943578332004400f814300ea0d5c1e8849b09be11141e78081131225c410189968567062c15943e587be13f40a843df80ea01dc0cf819b12f50f560cc8011003e050c0ab80750bb617542ec813302a20d5c11b83d3930a067451843d187a204cc09c860087a317b409a8624879f17d4099862087830ec41e443bf80f2096c00143ab80ea01dc07e808102a225ec0cd897884d309a42f1437589e20d66274869686af28ac4e4820314310cb620483c881c301e403b838d01c1007600e8011045a032a156c1ed03f2165a0a8c07500ee25d44f6819d13dd03861968150810f021c00e80d701c20d7c0e1c69309da1ad207bc443035d021e04380f703860ab412881d307550ab60e18375010e03dc1ac825109b201e406c83ab06ae0e2c129861d0c1e08741df818b06b6043423782ac877f01dc1df4357803a035c03c807701fa0d5a156c01f02ae01dc1c582530c3a183c10e82ad0d4611641ad818b077f038450343ab81c20052156c405029a28020e1c087055a070a1cec4e90d610d6e31d82530d550d5e1c9835b034e0ccc1ab809887271a1c129863286b70e341c982530d2e0db433443598782176a07bc0f7077d0ab626e84d900ea07440d740f7810e0dd412d80f684d303f434040f781b2136426e80f701c202e403a807706b503de03c822d04d2038c06c80ff01ee124c0a982ad06b207440e143598022007c0a342ad827e088415682b389e21a2a156c18b14e612e4538422189e2185a043c0e3010d070e27884ef0d1d02e61e783d10c3d021e00e80d707560dd406c80870bbe096c00e80d7075618cc15983d30171069e03a8237133204544dc40b980ea02e41ce89bf022a26a205cc077073a2852043c01d01ae0364159837500ea01dc06f80e1077e03f4043862f07260d644d6897d124a02ec05c80a1034e088403081c30a19069e00f807702da055c4fe408780ee007406f80d7056603841df80fd010e007c27883df093e092c07b83d5097224740ab85ff13ea05c40a6816914261a245058419055a069c0e943d580ea01dc1ea835887bf01dc2f086630c4603f405d821b13550f5610e85fe87a7094c34343d1843e17ba1e7c21b043a17b21e0c2530bcd0efe27885e0875701e403b833302a10e7e01680858f721424042439d8cc20db433d43938c5e0db431a438b89d219021c4c4b101990dd61ba801d01ae0d7c1c3c3630ca90dd61b182330ca90d8e274865886bf12c41ba80cc86b728344d0811513750d664de8a0f022a2692132c6d90252055c25a814304c209940ee8acf01fd0d264fd82ed13ed0d1e1a3895902da29121a3c18102ce05fc4a3406f822e02b403740bf866e1ee429280be868b12d424b433b860a0f6410b40b584b2079405a431d949a07fc4e94319875e0f2218bc32706ce0cea18ac1cf0b510c3e2d583c8860f0ebc2df4301819208b407f42ff8966107406a42fb865a043a17cc23301990b9e0fc81ea8247124c0914155871a0cb40aa42e583be090a171c5910b560f1c23d833885bb107c09742db845a03da159c32b02a90abe12580fe83d307a42a7414f871e0b840a7400d856600341578a5685b3004c0a142d78b6a0f82023c04701110486090811705ad048609089c5023e285a090c11d023204844e342d7823604644f342d5893e126c0a442d3807a0222165c471061e1182159c00d13c90abe101820114f1029e05880a6848b10e412240838782020a038c071037e1c5a156c26509bd0a9e0ee80f2854b00b43dc42a3876e04ba150c46f03a50a7e02c809e853b09b4105425788b6027a12ac059157909161db815284730ef41f9420583ae08e2007c0d11532003a0d6c2f9011106a60d684db035104ee0f582050aca156a062c0c5027508fe03886a880e701cc3c5410385fe1b82042c06d01090186027806080cf013c033406f80de040a082c06f020904260378108847b0154151421780aa0a82107c07305b1082e02a829e820f015415240d380de041a028c05101a5034602880d0841301cc16b41fb80e60b72020c4990081)))) (q (q (ReplayFast.packedGroup 6 0xfae08c83ea85c709fc17143f18eea13a41f844158846132a209c14d144909a6119842304d10ab6156833e881b13c43f84407826e1b92200c4af07f708cc06a41f183aa07aa07bc0f703e10fb61c383ec87ef0114045411989e204621c3c4f1070d096640384ed0fdd063612381e504b206320cbc41f032d0fd6022808887170e2c27684f10f7d0fc627687f887db1b4427686c687d71d94276875887d30ed4208819687cf09d4188819487cb0e643e043df8d5e1a341cc867087ab0f5427584ed0f5d0f563de84f30f650f4e1e983d509d613a43fe43d587a61ffc277880087a713b427984f1101d0efe1df8757079f13ac3ad43bf89da13cc3b143b1867a0eb60fb85ae82230a4c08843a38f3613a43cc439d8fe213ac3f64393858e0adc14140cb8162032a1c5c7b109d21eca1c3c4e90d910e0e3ac811989d21d6a038c11900e10dee24980bc835f05b40d741098236042211fc1bf047d01ce17e807282070154081430184960c021bbc3fb063107f612781fc86c708cc1af41ad808606b21aec30903290cb609b832c8293008c009814886b7124c1f94215892a085211ec26d04790d5e02480ca86ab12d41da83ec84b7096c194c2470485048e1278122825304a40ad431d85ea022202cc05901e90b5e08f835301a10ace07489b2854313a434a41b18362251a141c3f5090a0fc2131c271041108ee2208437032908c601987b904530a0c100c1b90a0d07d625981ed8452035204ec2b30631016e119805a80bb08c40a4405b86fa017402d805900ae07b41ae809d12de2574489894512d608041a886310966033204ec37d019a0df40f681f5099612bc02c805d06ba027402d8423047611940b68a6714c6275453483510cda19dc22886708477108c30684eb0c0d07d602c805d06ba016c5408a7f13c2293c1a880cd095e12cc3368631029a17e20f6c09d07120ea20d8c15f12b106be0b48163145d048e223813f024603ca096c12d02ad04261c0810880a3045c0568050816b091c05a4111876a08ea05cc28d053200a2006c01d017206bc0f680fd001a044427985fe835f007407e81ed001a02e408881af09d619020d7c01d01fa07b400680b9022206bc27586a2835f053400e80b9035e07d407e80f10136118400e81ed001a02e4088801f02ae021c01084b10056096c0d884bf05420d6c131844d147d0a864e78a5f14aa296422683510cdd098e03b8253046e0c7433c89c106a227e20d8c077147a280411b8a5c835f0a840fa411181e2093403c863d0c121a7c0ed814d0956044434c81af075e10f4150810d019a112c1b9837705ae19cc1938664835f03c434c869f0c12093403a86a5076606bc2d48319078e04c409b81b10c4e1124079865d091209fc06683770cc906be34f86a5076612ac304814d039e0f8422986b0822301d422381fd035e06c431381c9026208640888aca8173007c0ab80fd01e2093400e809b00f202e4212824503fa1184131863d0c121a7c35686a5043a0534133ca39149610a45294263803e055c27786a10c7e182c3538629029a113410c8a528173003400f815701fa03c400e80b90c7a182434f82630d5902e627780b884c708740a68a508173003400f815703da01dc350863f0c16053451e8a01046e096c52e400d81fa03c400e83f9001a02e406a826704c60b9e35084030c15099e304869f080a1ab205cc00d07f203f4078801d0172182434f840504d21ab205cc00d0172098e20684010c0502e600681ed003a021c04d80b90c1617bc30184b1054217ec12d84670c1e094c22889e904ce17fa05cc3f9003a100c13486a0801b07b407e80f1049a0074043809b00f20b9c257825b001a02e431f860b0d6a1024129869b048a07f435384630c52113c10c8a7c8173026c03c8407081a17bc300860f048a07f4129860508c602e42278a7c801b007c0ab809b00f21ab431e86090d62003410e840b04a61a6413182450d4a118c2148a7c85cf0fe400f815701fa03c400e809b00f2035419486ad0c12102c1738698865313bc00e83f901aa007c0ab80fd01e2026c03c860b08121a6c173c245076a118c1f742d587620f24159c2e70b6109a61be84ca83ff12bc20d80d483fb01d4223813f036107b607e80f10ca613cc32440fd81fa0e1c12d80fd0c5a007412f81fd03da035420d864d0c9207fc279865283ff1844008801f083a192c0a385f3026a053450e81ff143d099e04d834b07320ea41598a8483db18b4043809b096212bc0f682a1152a190c326825b0cb2099c328846708a609a4159c1ff150507f600e825f01fa18b4043809b06fa033425782a10c9a096c32c865108ce114c4f489e303fa275a150c09b00f21214257815084c728ec4ec820114e108ee20a812e8443092c07940fd86ea03f40e141e9825e049c1d68131085607a40d140fd803a0d7c07e866b09da19e20dbc4af01a903f61a581b7003a021c04d801f00ee08841d1823b095e056c12d826704c609a4129839301fa179a134ca7b13ce080452d423b803a03341bd801d04be0d2c04d8221074606dc0438077047617743318661072a03f4131ca11138e08044ff423b810e00740db82210476035412f80cd06ca0d2c04d83a304c6099e133867b07361a5a133c39507321a1a131c4ad03b6021c03a826304d2099c52781ff04b6296a134c32700f2) (q (ReplayFast.packedGroup 6 0x50c11282070d4e182c32a861b0316252c0c0822312990026122809b08c60b042084005848a026c231400380020fe400482450136006423f8283000a118c001848c802b25441ee89368013000400483f901e209e4005c2e70d59002612283f9001a007c10380110286056c04d827908ce18fc35386290c361ad4350860b0266114c209400580ee001412d40018002110434d82d10d42026c00c807707f211fc30584090d5a0174002c48906b5000e03b80bd06f6106a000c3f903ea000434d8011003e01dc30583ff08121a8435684b5071a1a9c0018251031a03c41138655028e186c1538135031618a45148205030215ac03281a280071a9c03b81e50caa004403a801f01e2051c30d82a707a218a40eb80030392062c0d189ed130215442af81ef022a1792001c0f10c36089c03b81e50caa026c010800300f20c8400a865f0bca037c1d5821300360022000c00107f207d40e14001800a00041fc800b00a20f741fd86a080a3026c03b805108ca119c037849300bb096c1204051803e056c03c894105fa01d447e8077122e24dc02a83f900ba25241ec86a10d3a0434085843d0876124c0c386190cb6096c028808100fe01c449e405180ee245c05580ad12020374483400b890a122400f815b00ee096c05e800b00de014431d406f813601e40a840518d3a1aac32883dd04a624f2005c087003e056c04d842708ce002c028805d07ba18dc35182530c99017649b8429129101464a7842912c9002e00f815b00f22584488894107b6080c31b400580ee00140058489096a096a005c00500ee0fe4005849304b607b40e1400b800a007c1fc83f303620fe41f9800500ba03540e14009892a026434140058002015403c807500d601dc1fc81c3095e0dcc072833306520484002890511f22424489891107020c0c138800900e607ec1048915084e0bb404b82bd121d00260df8381046e16342c5800b0e9a14dc290810901a601f4004823e800b0fe4257824706e6039419983d700ea01dc00288ff124e254c11b80510afe2adc037811501d2240a028c079042e25b2002c4af07ae0c0c1a98005020e01dc03c8923015a160c54c82d6800b0f5c03a8077020615fc55b8005014623ec11b80ad02110016081858303822a641a98303023a01dc48c80ad0702014400282530741028e1eb8103105e0c0c08e8055013601ac03b81bf05ca20e4051891b04be0a0c238823886670f5c03c807712c2247c194890d05ca258a072c0e5030d0ca604d83f900820ea2172c117015a0d4c22f8102848f12bc1fc81ec848308ac246407b80220a9c078807a845701dc1238240840f01dc12482e4800b01dc48c890912a6040c002810880bb01dc103825a8003017400083f9095e035411584af003e01dc1fc815707e6124c194801c80bb0fe402e82790d360b461ff860a81c30084008865f05360b44070868280031ad434d8001013601e4010801100ee1a4c199801b074e0e3c070865f0536199c13f8966866701dc490807912d611f41cc86830cea0ccc04c405d87f21a841be84cb0022007c0ac8603127e059402e8930812f026c231809708cd091603c8244891b03c407e448b89e21d0a241cab10b35018e031846a88c306f41b7c36f09e20dc2222c2f7008d0f861b68704877b00ec23042ff877a064a16ac4ab07c1089611282fe841b04dc10c81d505a906c6106815682eb0784079416982d206c449a416982ea05a40b18a3282eb288c0ba8a44871b0ef41c64127888a049a240c043011508a6019826f05da08a4030c0a100c10f6e1ed8a6107b229921edc3dd07b62a1a11cc4630472119223fc25f013d034605680d088fb25ac1c0896888f708bc265421784e20bf410b442b861210aa188c31104ea00aa029c44300a503b605d80ec819f12c40674029889e00a406180fe88df03241bc8112854f092c11182a6879b01dc1e641a980ea06a42f5411f823e0d3c13b414586060a72060c529028a0302235c2fd04e2082a05fc02f017d118613683370501117e2c18a9901a1117627682a0886f0de452642a1886e0a84134869088b3110c0e88476886f1a342758694871b10dc22c42e984920ba217dc38d05f5115625a83f2884b109422a87d887770eec0cb41a38316068a22dc1f90b9612f20cbc43f032d0c3618683a888b311640c942e983be03fa16cc02305b109de05480d0836707440d9400385d2000a0d5c277035506be4ad8a7502d229320afc15f125e06bc50e445782662b2a227c1e103c600a20afc15f089d11561cc87c482bf05d40af893a88a3257c53b816914a1113e52081af12a90d1e1a38185030205bc49c444d889a29040b88954889b05ac0c1893a85e70bcc26f444b890e043a224c5c7097907ae23e81ea888f0ff42058714880f13ac3bb41398272101a220c3f904f1101e203872886e70fe40db40cf86e6033a21ac3b3095611341f0c14d07c107c609c81f0886712241fd4431884209e61be8278882f0754099841685bb10fc16e43e9887e0fa21dac43f024d0d1624d83b5068910be25184a7094a1df21cbc3970eaa0e543a7439787320e5c3a4442d89da1d8a215c273032909e611984ca83d704cc0f54111888a0442097c279025d0f961cb83e4884b0e6c1cb87cc883b0e6c3e44411887e0ed4208812e883712241f941e583ca02f220bc21903d5) (ReplayFast.packedGroup 6 0x5c60a68133010225fa03dc07b012105a6253845b082d03ce0798129843a03d610f848a81e7035c10d813c81af13a437540b981ae03d2042c0f3054e03f425b8075010a0f4a03ac4e900ea022e0a8821d02d101d603a84e909e21eac2748165030213c4030822d09020fb439a813502e101d6116822101720f4a02bc41f0769000e000807500ae000c0d44045808a022a085c15b025205d2079c22d01e50426084871b0e120d9c380408389e21c4c37c86fd088e042a009c013010506861d68316827704ec0c940a38636028a032c27f076201920cfc3050415066e13a82a90145064626a87da821b0dd40e1406f89d201ba072c78309da1dda00ac425002a03941ca87d4818302a4060827681fb081c07e400d840e0032078c1611289020e0c9810d00f2020a013c0f1004d063e50e898d033e28e20c6c1af031a059c0b68956831b250c0bf8a42831705fc0bc816d143504fe27987ce825b13cc3bc41238766114c16a40f3827e07f4127812301e60a3414c812c830f01641214085883e02120c0c11d04b101ee20f8180806300c403d4185840e027a045c1a50115060e374836d0dcd060614a83b482fb0a0c1c983ef0562112a081c3e5020502e624981e103c602e416e417b8f6e0db43fa41778ef20db43b841718102260a0b7c0bb055905ae274816989e21de20b2c4e902a313c438e413d89d21bb209cc15101210426084813c804f04e422c4017804e005c0a3416389e21fd20abc15709d2058a081c1030fad058e39084051005055e27483fd08161c8a0a9c001013d05460008142828b1b2c39b80810f59050e18f809e827b1bec1b586fc80b7075403f404f80b6013a09dc05b04ad04e602d8abc826f016c1e6412d80b6113a05cc05b0171049e02d8a92818b016c062412180b604f204fc05b013d042e17184488107016c04140c9851e027205ac17902da288202dc05b016a13c4150405b86c609a4150805b09e60f7a05ac45d0d65023e04787b8810f059c4964051895e0332014c3790602124c244848f092a092c064822d154e06d424e811300a200a4043812d001a03d416282b507e500a61808495045a092c09080b500520a2c085412183c20c0208ec4e90819041e1cb81070ea1045e19b803b0509042e198846e82130da41f041078eb60e6c3a54103883a1fc207dc135026e1ca207cc35108d503de54d80be81c30384476846a81d31b241b686c281cb10943f540e185fa098a05ac3790169037605082a480a7074402940d5869a0512063c443018d034e21c82a281a3079c09c40c7849a06ca05fc11701a102f62438214816b031c14b8112816712bc17c40ad81760cfa051c465020102761c8810e81370b641ab4099880610d204bc32702a60c5a049c13701ee0cb2011c24b045e03cc24480cc8017002c0114091896e0f4a042c293024d01fe1fe809c80fb15fc283820b01221ee203dc17d078a019c100828480e702ac05f407180860222037c4f10f5501ae05a879a802b1094400400b802a05bc0054023802a002c0b681611269004e0118013028d01a6187854080cb09fc1e3406184960b6a02bc057133e261c0cd899a80bb124c242821080b302c4059405780ae29bc0cf8a3280af06840ce8a2c80a3015c02c404f80f215b2026c58505390106177842a80731cf439a836d0e5900b62788734804309b419d401f89e21c4a00ec04d0535006e050839e80330bd41f34015802228d4528816312bd0046008817102ca24ba008ca1d02fa24ea005c00b14460614494400b82f205ec4a34009868e1134228400382d2002c001800902d2002c001892c801705a40bb817d02ca24e2004c16b1251000600084f106b200060e18001013600841fc8009008200aa004c3f908010016016840f00c2072c287400180020fe40fa8005003a06dc006400587f207d403b822b0866096a001c171030605f450d40018002182c0c2817d02e2000c32a82070c5201dc0c6822b0c7e094435a81d5095204ea001c60b000a1a9c000818502fa060c0b88011003e0fe4001815902ae00241aa800b0c36062c0d185510abe2b2c31482a704460994535400b813603c42314009803e055c30580050d4e00040c2817d03061a6c20486ad01e201ec30d862908ae01a40d14005848a1a6c1ff84090d420e343564003846a179400080030012002c00a80050039005603a807713e2262408a80e9135d002e03c807500ee264c01c89fa801301d403b899113f2045415940058002000c03a807707f200144c58977046e09744c7400584e20bf421481910316063c027806b00ee02840168005140627cc4f58085084e01e403b82eb069203841e584550595001607c80fb09ed000e027807900ea01ac03b8a4b131a27d45248a39014200b407c80fb05fa09c40c7819109ed000600080050016000c1fc8245087e0052001c0050012000a00ac09b08ce11da005c00307f207d40e48003000a002400286a100020914353843f003e0564001807707f2063407886550c36062c00a86b508a60b040f4400987f207d40054005800600041fc8355000a000400183f906aa00640e48009048a126c008801f00ee10fc20883e904fa04c4078814303ea0634111824b03ba1a9c30d865501fe062c0d180b70126154426f83450b260d04192833d0ccd0066004800507d203c41228011003e))) (q (q (ReplayFast.packedGroup 6 0x293452480d504da293c000800b00120c8c2368a53060a022414e400b8142017c50e801d08ea0c8c175801b026a08c2000c005131a0374286850300660c240008a1d0016010c191400b88d211d42368a4114a606ec0e640018056291c15c8a4904da03742828ab1058e2934019830900020024191842308da0424529834b033d00260198001112a225c175801b0332026c0f98082800b263401983090056291c0028009007e00ac01983090002004c190806901860522004c0b113ea03742828ab9015e273405f834b004a2944558805f00660c240158a470012002c00b832108e211cc0ca8a5305fe00841888a48802f00cc184800100270c8c175801b0332030c04d400594a2263406e85051562017c019830900020014004800b06ae004c19182eb003606640e94013809200cc03c802b148e0c84034847108e6294c0108a4904ea0f9c0628012800b263401983090056291c000803f00920d5c0f980050786007c00d8199002e051c51c812b033a29040138309064208ec238808a804f0c2444a889701060c8a00fc30905d609fc19186bb0102009c36b400594a2037428381b90142291c01b830900f2014c175832308d201a400f800480a708c4143826b04da04845248713056e29341b3836d0e0e033c38f403f94a2263450e83c5007e010e175818f003500fe191800308d20012019c0d91496273401982c705720b245268a4912760d44031846b131a160c0388a9905d602fc07089f506fe0162019ca4b0056291c52880eb149a00cc021803f0092263449d8a1d00160f141144033939a00cc1a5834f00970c34527403381ce0d944e6802b148e000449d82cd00660c2c0208505157202fc4fa80cb030a029a020c93b00ce0374004800b0d9a2632015c00100960af416082b1057e293449d8a4901b227341a8802b1496018c222898c805724ec5248a4d139a0d44015827306120c8c020829a80570bdc177898d00c6292a000c02b148e014c525826f00020cd41bc8a4d00e2263401b82ed050215dc0e28ab10a1e037449d82bb01b6292407c89cc80a710dc0008309064600ac1b282fb03560d840878a4900a60d4406c89cc80a706b44c68a49148e014c164846d1276294c06e83050a0a2ac414e405386ca039c166402b857e2944015830902a500ae160893b00020ac45248343149a012c525802b149e014c044c34b0619014e0318089131900ae1a6806300e2263200ac48306e100061bc809114920a4418580530722027417d8491065600ac15c811114a205f40008255090e033419580bd15220054527409186f2293404882f705de263452580e701b224ec4e680a386a2018e03180dc81232934523809d05f60cac548805901b2293c4fa89cd069e03dc06a408d845e07fa045c19303290216117835e808310fc02083b700f210fc09d404186ba0104097406985ba0ee41db835c803b01a40af4015802a007404281030fa1021e1ff83af07c50216081819081070bc4179407b94920c0c527406b80d602d40784075873a13b4279880480df0df4552406180c200b2035c0b5126501a6034818b010e24a2034c17302c205e449c406189e60176275871c80b71e5c275879a808f10ec02382df04f5015e21d814f05c2015a016c02d0e4d015e0518100808f0aac0cd40398492015a00ec09106420f0c00e806e805b13b438c401d803a102c0b2401d803a13a4045401d896e0f4c0238003003a13a40148131058600e425b81d102a2058c1d7806902d60e2c0a6827f0312017c1168009057e291a00ec04709d200a40238003002e0fdc016801d096e0fb41c58081045a069a02bc2e903be061a023c13909d2016c2748003096e04641e9813109e212dc0b5871d03aa083403f83f1071a1fd201cc419004d000e0018165043e015c001804701e600e404840478006011c1538119043e0592023c003008e03ca02dc1290dd6086c3764053865e0322001c4b707a6014c0014039818e01c4030400380b6000c01c813909d20344278805d0b6207e4565806a80bb13c436484b707a6034418c87f5083202340ba405b8072015e15381188007000c01c84e9028a1cdc153875d0e4204cc0468227130500e609c804702ca000c01c811d09d213c425b875b0ef20f4c106838d0ff500e601c8003005213a408e84b709e205ac1f587f501a2016a01cc0470006055c0018039085e000c04184e9096e13c40b583eb02d21cd201cc039023a015c0c184e902f6034418c405789d205ec07d8318808f03f425b8074807312dc2d881f909d205dc01c83eb03e20602001c07b008e098425b83d3083e015c1dd815902860b040014047896e011c1f483d2808f12dc023822707a6065c1dd815900b901ee1f48090808f01ec09e807b008e021407a407b808e0874042821b01ad011e03d80ad008e13a43b840478122011c056807b034602441f483bb02b613a404687030f4e1b0c39681710f6d02b604880ad008f031c0238056815b02b41b681a500f6024409c84e9083e02340ba80e8815b024402981a501da02441f48139015a09f402b40ad815a171c25e8479094a05bc36040ad8aba164405683390d7207ac35f41a5810a122c076c0ed0347021408c40ed894e024409c81a3097a171c2ae80ed070d068e1b68139083e015c02380c7070e05d627487350f561c740408133130d) (ReplayFast.packedGroup 5 0x1a00dc4cb0846033424480b7055e0efa003c14d000d006627580190176105427686c48033033424480b7055e002a00bcaa5082a005c2768406802f132c2118aa5025a1e0a005c4ed0015005623d842300e9004e009816702da242a009c90702fe272a008c10b0001003e1c1800b879e09a43ab4009874600242188792801302343ca80850f121bc41d783ff00de003c00183270012002c05b80650f09003e3ca83af04d21e5c3b486f1001200a405b87450432024a005c32100b500261be82330de22a9417c80b30ed212243ca82af029a1d14003c219000b0574000400387aa09a41c54001800a001c00089b1001224ec01780050572000c2838040800700044d8800b149a0cdc004893b0006292c1378005005e0ae45288031143a06e414082eb05da0fd44c6400b856e0012004c2bb000b002c00280031496292413880011362037c49d80e3005e2934031898d08d601f422285830372291c0de83bd066e0bac0048370801729241a5800b149a0d34025400b81c6001652489cd001600141a880ef1499001600289cd0006292c524846b000226c40548003149609c417e857f0b06052c54c820f05ae02fc52789f500ee049c133400b939a29240018a4b000226c449d802f001e002c235400f939a29241a583530095001600089b1139a02a40018a4b14920bf41758005148e0bb44c682d31276003c527808900760a74005c5830b0a2a64287808f04ed00164e68a49088a2634002800314960af40518a4c800f0ac4523400380060c2415b8a49000e291c03c80011362013c09b829f149e01ec4fa89cd06a602ac00582d6801f0b5c1a9800b809a14c2003c2bd0007001c4c68003007a0c72001c04f149e001c4c68a4d059e24ec00b80a514820bd4008804514920d3400089b1088a000c5238337002a0352003ca4d00f200044d8800f1276028406e801313ea045403980070016291a009c00f1276293406e850b037a0b3c00c8a4f000226c41c281411522291c1a5833706dd003e15d8a4d0582291c0098a4904da00044d8833700aa00d403680a906a2006c14e823d012a09dc060800f0a5214c40ec8a390372071c092811700fe0dc200dc33708c2160a00cc93b0142005a008ca4d000226c417a801906c2055415882b90576291c52880d312760cdc0528a41008a287400883c50dfd005e5258a4d000226c449d802f0f72141455c811f139a0c2403c829e8027037c4e64007800226c408a80ab0a0a001c082811b149e0c4c04f400b86fe0502004c3f500050016160893a800300cc00082f500e1000600080e7127500064c68033061200ac52380dd0a0a2ac400282c70572)) (q (ReplayFast.packedGroup 4 0x4c1a8813e80171c2c38e83170e0500261448046800f13ac002c0070032000426583f9000a008c014800b02620ebc00484ed0f7a06841e44009800a008c098800b005a002400c84cb07f22a943fb87ff0eee048c18a83c0800b00143b184ed001d00260058009000e006400084cb07f20334242848700a20ebc00a8023005204c401c8057079216bc0fb801707aa0c9c03287a8802f13b418b87bc802b00141df4009800a002401183be80130024005c00b099610843f6400b800a132c21684210029002600280090052002c3b1400980320ebc0668007000212845528017000a003c00c8131019a001c26583f909422a943bb83d500120c9c0ed8306802f13b43c187a50f7a076c04b40078712005c3e94005803201445528005082a001c002801a800f001c016401b954a10540724005954a0014275812c800b13cc234801900a22a9400d800500c1006e10c805c8033014426580190fea13cc2118808803313b427584230fe5000620a800100a200643fa84f310110066000805109d613b43f9401789da1f2a000c0190006006c5528051019a121c05b815d071205541d281130002005c24482af099608640838421058a02e40a4806a8003005c0288aa502ba00040a6801b882a0182002c14d0009006600d80bb0032005c35e8051154a) (ReplayFast.packedGroup 3 0x107a604340a1400186fa08cc2658423002a008c003813109961084002801900020e24001872106ee16bc0fb80290015000e0078007002a008c09884cb0842092c066848901fe0144552800d000a006400083f9090a121c1c480110fe21f3c3bc83af06ee16a40e78029018a000c04c83270ff6019400487aa802313cc002400f800e0014552812d002a092c066848901fe008c2658421000e04c40288aa50216001400c800109420e240e980e701b200a400787d10e421fc43da83670319003e08583770b5216bc0e781f7001606340a68011010e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16584 : (runProg 6 (evenMask 217) (s16584,get4 s16584 0) p16584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h85 h87 h96 h100 h104 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s16584 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5852 u112 112) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1349,Z7330,Z1349,Z1349⟩,Z2671,(R Z4168 u84 84)⟩,⟨⟨Z267,Z6352,Z267,Z267⟩,⟨(R Z1734 u36 36),Z7763,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u121 Z2950 121),Z4636⟩,⟨⟨Z618,Z6735,Z618,Z618⟩,(R u7 Z1993 7),Z3324,(R Z5155 u84 84)⟩,⟨⟨Z988,(R Z6947 u85 85),Z988,Z988⟩,Z2310,Z3645,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5992,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1415 u12 12) u32 32),Z7498,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,(R u100 Z2706 100),Z4272⟩,⟨⟨(R u7 Z335 7),Z6440,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1788 u36 36),Z3018,Z4704⟩,⟨⟨(R u7 Z725 7),Z6772,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u104 (R u100 Z2068 100) 104),Z3390,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨Z1088,Z6992,Z1088,Z1088⟩,Z2427,Z3739,Z5582⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6092,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1497 u85 85),Z7578,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u126 Z2812 126),(R Z4368 u127 127)⟩,⟨⟨(R Z464 u12 12),Z6512,(R Z464 u12 12),(R Z464 u12 12)⟩,(R u104 (R u100 Z1857 100) 104),Z3117,(R Z4961 u78 78)⟩,⟨⟨Z910,Z6812,Z910,Z910⟩,Z2169,Z3509,Z5319⟩,⟨⟨(R u7 Z1145 7),Z7175,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2551 121),Z3835,Z5790⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6212,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z7612,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R Z2874 u87 87),Z4560⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z6600,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,Z1905,(R u64 Z3219 64),(R Z5069 u84 84)⟩,⟨⟨Z972,Z6850,Z972,Z972⟩,Z2240,Z3568,(R Z5414 u127 127)⟩,⟨⟨(R u121 Z1270 121),Z7254,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2635,(R (R Z4096 u78 78) u112 112),(R Z5831 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5867 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1373,(R Z7334 u85 85),Z1373,Z1373⟩,Z2679,(R Z4180 u84 84)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6368,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u100 Z1739 100),(R u121 Z2957 121),(R Z4656 u112 112)⟩,⟨⟨Z625,(R Z6752 u85 85),Z625,Z625⟩,(R u104 (R u71 Z2007 71) 104),Z3353,(R Z5163 u84 84)⟩,⟨⟨Z994,(R Z6959 u85 85),Z994,Z994⟩,Z2346,Z3665,(R Z5552 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6020,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1427 96),(R Z7502 u85 85),(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2735,Z4308⟩,⟨⟨(R u1 Z389 1),(R Z6456 u85 85),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u100 Z1792 100),(R u57 Z3031 57),(R Z4718 u127 127)⟩,⟨⟨(R u65 Z840 65),Z6793,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2089 57),Z3424,(R Z5207 u127 127)⟩,⟨⟨(R Z1123 u85 85),Z7005,(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R (R (R Z2452 u79 79) u112 112) u127 127),Z3775,(R Z5735 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6108,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1533 126),Z7590,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2818 126),(R Z4396 u112 112)⟩,⟨⟨(R u76 Z482 76),Z6536,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u104 (R u100 Z1863 100) 104),Z3121,(R (R (R Z5041 u78 78) u112 112) u127 127)⟩,⟨⟨(R Z914 u84 84),Z6817,(R Z914 u84 84),(R Z914 u84 84)⟩,Z2186,Z3521,Z5382⟩,⟨⟨Z1182,(R Z7203 u85 85),Z1182,Z1182⟩,(R (R Z2582 u54 54) u58 58),Z3861,(R Z5796 u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z6240,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7631,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2878,(R Z4588 u127 127)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z6652,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,Z1923,(R u64 (R u62 Z3265 62) 64),(R (R Z5081 u84 84) u112 112)⟩,⟨⟨Z976,Z6863,Z976,Z976⟩,Z2245,Z3586,(R Z5424 u112 112)⟩,⟨⟨Z1302,Z7264,Z1302,Z1302⟩,Z2649,(R Z4121 u84 84),(R Z5836 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5956,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1389,Z7359,Z1389,Z1389⟩,Z2693,Z4200⟩,⟨⟨(R u7 Z306 7),(R Z6404 u85 85),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u100 Z1749 100),(R u121 Z2961 121),(R Z4666 u112 112)⟩,⟨⟨(R Z650 u78 78),Z6758,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u71 Z2016 71),Z3372,(R (R Z5171 u84 84) u127 127)⟩,⟨⟨Z1041,Z6964,Z1041,Z1041⟩,(R u126 Z2391 126),Z3708,(R Z5565 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z1436 76),Z7513,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R Z2769 u85 85),Z4334⟩,⟨⟨(R u65 Z418 65),(R Z6480 u85 85),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u104 (R u100 Z1845 100) 104),(R u121 Z3047 121),(R Z4728 u127 127)⟩,⟨⟨Z864,Z6799,Z864,Z864⟩,(R u121 Z2119 121),Z3430,Z5287⟩,⟨⟨(R Z1127 u85 85),Z7097,(R Z1127 u85 85),(R Z1127 u85 85)⟩,(R u57 Z2512 57),Z3783,(R Z5772 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6168,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1553,Z7595,Z1553,Z1553⟩,Z2830,Z4408⟩,⟨⟨(R Z515 u12 12),Z6564,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1879,(R u126 (R u121 Z3157 121) 126),(R (R Z5056 u78 78) u127 127)⟩,⟨⟨Z940,(R Z6822 u85 85),Z940,Z940⟩,Z2198,Z3530,(R Z5390 u112 112)⟩,⟨⟨(R u96 Z1223 96),Z7221,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2608,Z3875,(R Z5806 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6256,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1672 1),(R Z7643 u85 85),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u104 Z2914 104),Z4610⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z6700,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,(R u104 Z1952 104),(R u64 (R u62 Z3276 62) 64),(R (R Z5108 u84 84) u112 112)⟩,⟨⟨Z980,(R Z6905 u85 85),Z980,Z980⟩,(R (R Z2266 u12 12) u36 36),Z3610,(R Z5472 u127 127)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z7320 u85 85),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2662,(R Z4134 u84 84),(R (R Z5842 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5976,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1396,(R Z7489 u85 85),Z1396,Z1396⟩,(R u100 Z2698 100),Z4236⟩,⟨⟨(R u7 Z317 7),Z6416,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u100 Z1754 100),(R u126 (R u121 Z2992 121) 126),Z4684⟩,⟨⟨(R u7 Z719 7),(R Z6767 u85 85),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2022 71),Z3384,(R (R Z5175 u84 84) u112 112)⟩,⟨⟨Z1076,(R Z6978 u85 85),Z1076,Z1076⟩,Z2407,Z3718,(R Z5570 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6064,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7568 u85 85),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2803 126),Z4354⟩,⟨⟨Z458,Z6496,Z458,Z458⟩,(R u104 (R u100 Z1850 100) 104),(R u64 Z3090 64),(R (R Z4906 u78 78) u84 84)⟩,⟨⟨Z882,Z6807,Z882,Z882⟩,(R (R Z2157 u46 46) u58 58),Z3447,Z5310⟩,⟨⟨(R u7 Z1137 7),(R Z7114 u85 85),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2541 121),Z3801,Z5784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6192,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z1580 96),Z7601,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2852,(R Z4420 u127 127)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z6580,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,Z1894,(R u126 Z3207 126),(R Z5064 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6837,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2233,Z3550,(R Z5401 u112 112)⟩,⟨⟨(R u57 Z1244 57),(R Z7229 u85 85),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2619,(R Z4060 u78 78),(R Z5821 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6272,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1704 65),Z7735,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2941 57),(R Z4620 u127 127)⟩,⟨⟨Z602,Z6714,Z602,Z602⟩,(R u104 Z1965 104),Z3320,(R (R Z5141 u84 84) u112 112)⟩,⟨⟨Z984,(R Z6920 u85 85),Z984,Z984⟩,(R u100 (R u76 Z2283 76) 100),Z3633,(R (R Z5493 u112 112) u127 127)⟩,⟨⟨Z1340,Z7325,Z1340,Z1340⟩,Z2666,(R Z4154 u84 84),(R Z5848 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5856 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1358,Z7331,Z1358,Z1358⟩,Z2673,(R Z4172 u84 84)⟩,⟨⟨Z269,(R Z6356 u85 85),Z269,Z269⟩,⟨(R Z1735 u36 36),Z7767,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2954 121),Z4644⟩,⟨⟨Z620,Z6745,Z620,Z620⟩,(R u7 Z1995 7),Z3326,(R (R Z5156 u84 84) u127 127)⟩,⟨⟨Z989,Z6949,Z989,Z989⟩,(R (R Z2318 u46 46) u61 61),Z3647,(R Z5507 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1421 96),Z7499,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u100 Z2709 100),(R Z4288 u112 112)⟩,⟨⟨(R u7 Z337 7),Z6444,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1789 u36 36),(R u57 Z3019 57),(R Z4708 u127 127)⟩,⟨⟨Z811,Z6773,Z811,Z811⟩,(R (R u104 (R Z2080 u72 72) 104) u112 112),Z3412,(R (R Z5186 u84 84) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6993,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2449 u79 79) u112 112),Z3754,(R Z5583 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6096,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1498 u85 85),Z7584,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u126 Z2813 126),Z4388⟩,⟨⟨(R u76 Z469 76),Z6524,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u100 Z1859 100),(R Z3118 u128 128),(R (R Z5020 u78 78) u127 127)⟩,⟨⟨(R Z911 u84 84),Z6814,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2177,Z3512,(R Z5320 u112 112)⟩,⟨⟨(R u7 Z1146 7),(R Z7176 u85 85),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2560,Z3840,Z5792⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z6224,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z7615,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R (R Z2875 u87 87) u127 127),(R Z4564 u112 112)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z6628,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,Z1919,(R u64 Z3220 64),(R Z5070 u84 84)⟩,⟨⟨Z973,Z6853,Z973,Z973⟩,Z2241,Z3570,(R Z5416 u127 127)⟩,⟨⟨(R u121 Z1271 121),Z7256,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2637,(R Z4108 u78 78),Z5832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5870 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1375,Z7343,Z1375,Z1375⟩,Z2681,(R Z4184 u84 84)⟩,⟨⟨(R Z296 u72 72),Z6380,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u100 Z1740 100),(R u121 Z2958 121),(R Z4660 u112 112)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6753,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u104 (R u71 Z2010 71) 104),Z3355,(R (R Z5164 u84 84) u127 127)⟩,⟨⟨Z1032,Z6960,Z1032,Z1032⟩,Z2347,Z3666,(R Z5559 u112 112)⟩⟩,⟨⟨⟨Z35,Z6024,Z35,Z35⟩,⟨(R u76 Z1430 76),(R Z7503 u85 85),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2741 u54 54) u61 61),Z4313⟩,⟨⟨(R u1 Z392 1),(R Z6460 u85 85),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z1794 100),(R u57 Z3033 57),(R Z4720 u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6794 u85 85),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2112 121),Z3425,Z5227⟩,⟨⟨(R Z1124 u85 85),Z7058,(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R (R Z2453 u79 79) u127 127),Z3776,(R (R Z5737 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z7591,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,Z2825,Z4400⟩,⟨⟨(R Z491 u78 78),Z6544,(R Z491 u78 78),(R Z491 u78 78)⟩,(R u100 Z1864 100),(R Z3123 u128 128),(R (R Z5046 u78 78) u127 127)⟩,⟨⟨(R Z916 u84 84),(R Z6818 u85 85),(R Z916 u84 84),(R Z916 u84 84)⟩,Z2189,Z3522,(R Z5383 u112 112)⟩,⟨⟨(R Z1203 u32 32),Z7216,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2596,Z3864,(R Z5799 u112 112)⟩⟩,⟨⟨⟨Z194,Z6244,Z194,Z194⟩,⟨Z1659,(R Z7633 u85 85),Z1659,Z1659⟩,Z2885,(R Z4596 u112 112)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z6664,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,Z1924,(R u64 (R u62 Z3266 62) 64),(R (R Z5087 u84 84) u127 127)⟩,⟨⟨Z977,Z6866,Z977,Z977⟩,Z2248,Z3594,Z5426⟩,⟨⟨(R (R Z1310 u30 30) u58 58),Z7307,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2658,(R Z4124 u84 84),(R Z5837 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5960,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1390,Z7360,Z1390,Z1390⟩,Z2694,Z4216⟩,⟨⟨(R u7 Z314 7),Z6408,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u100 Z1750 100),(R u121 Z2962 121),(R Z4668 u112 112)⟩,⟨⟨(R Z651 u79 79),Z6761,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u71 Z2018 71),Z3373,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨Z1044,Z6965,Z1044,Z1044⟩,Z2401,Z3710,(R Z5566 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6052,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z7520,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,(R Z2770 u85 85),Z4340⟩,⟨⟨(R u65 Z424 65),(R Z6484 u85 85),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 Z1847 100),(R u121 Z3048 121),(R Z4730 u127 127)⟩,⟨⟨Z875,Z6803,Z875,Z875⟩,(R u121 Z2121 121),Z3441,(R Z5296 u112 112)⟩,⟨⟨Z1128,Z7100,Z1128,Z1128⟩,(R u57 Z2518 57),Z3784,(R (R Z5773 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6172,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1566,Z7596,Z1566,Z1566⟩,Z2836,Z4412⟩,⟨⟨Z519,Z6568,Z519,Z519⟩,Z1885,(R u126 Z3197 126),(R Z5057 u84 84)⟩,⟨⟨Z942,(R Z6826 u85 85),Z942,Z942⟩,Z2207,Z3531,Z5393⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z7223,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,Z2611,Z3881,(R Z5815 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6260,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1692 65),(R Z7656 u85 85),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u104 Z2920 104),Z4612⟩,⟨⟨(R u76 Z592 76),Z6704,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u104 Z1953 104),(R u64 (R u62 Z3278 62) 64),(R Z5110 u84 84)⟩,⟨⟨Z981,Z6914,Z981,Z981⟩,(R u100 Z2276 100),Z3613,Z5484⟩,⟨⟨Z1331,Z7321,Z1331,Z1331⟩,Z2663,(R Z4136 u84 84),(R Z5844 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5980,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1398,Z7490,Z1398,Z1398⟩,(R u100 Z2700 100),Z4248⟩,⟨⟨(R u71 Z326 71),Z6424,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1763,(R u126 (R u121 Z2996 121) 126),Z4688⟩,⟨⟨(R u7 Z720 7),Z6768,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2023 71),Z3385,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨Z1077,(R Z6980 u85 85),Z1077,Z1077⟩,Z2413,Z3725,(R (R Z5571 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6068,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7569 u85 85),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2806 126),Z4356⟩,⟨⟨Z459,Z6500,Z459,Z459⟩,(R u104 (R u100 Z1851 100) 104),Z3091,(R (R Z4911 u78 78) u84 84)⟩,⟨⟨Z895,Z6808,Z895,Z895⟩,(R (R Z2159 u46 46) u58 58),Z3498,(R Z5311 u127 127)⟩,⟨⟨(R u7 Z1139 7),Z7128,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2542 121),Z3823,(R Z5785 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6196,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z7602,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,Z2854,Z4536⟩,⟨⟨(R u76 Z574 76),Z6588,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1895,(R u126 Z3208 126),(R Z5065 u84 84)⟩,⟨⟨(R Z967 u84 84),Z6844,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2236,Z3563,(R (R Z5402 u112 112) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z7235 u85 85),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2620,(R Z4064 u78 78),(R Z5827 u127 127)⟩⟩,⟨⟨⟨Z259,Z6284,Z259,Z259⟩,⟨Z1706,Z7738,Z1706,Z1706⟩,(R u57 Z2945 57),(R Z4624 u112 112)⟩,⟨⟨Z605,Z6715,Z605,Z605⟩,Z1977,Z3321,(R Z5148 u84 84)⟩,⟨⟨Z985,Z6921,Z985,Z985⟩,(R u76 Z2284 76),Z3641,Z5499⟩,⟨⟨Z1341,Z7326,Z1341,Z1341⟩,Z2667,(R Z4156 u84 84),(R (R Z5849 u112 112) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5861 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1363,(R Z7332 u85 85),Z1363,Z1363⟩,Z2675,(R Z4176 u84 84)⟩,⟨⟨Z270,Z6360,Z270,Z270⟩,⟨(R Z1736 u36 36),Z7795,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z2955 121),(R Z4646 u127 127)⟩,⟨⟨Z621,Z6748,Z621,Z621⟩,(R u7 Z1996 7),Z3351,(R (R Z5158 u84 84) u112 112)⟩,⟨⟨Z990,Z6950,Z990,Z990⟩,Z2336,Z3651,(R Z5535 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6004,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1424,Z7500,Z1424,Z1424⟩,(R Z2714 u84 84),Z4292⟩,⟨⟨(R u7 Z340 7),Z6448,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1790 u36 36),(R u57 Z3020 57),Z4712⟩,⟨⟨(R u1 Z817 1),Z6775,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2083,Z3413,(R (R Z5189 u84 84) u127 127)⟩,⟨⟨Z1114,Z6997,Z1114,Z1114⟩,(R (R (R Z2450 u79 79) u112 112) u127 127),Z3756,(R Z5585 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1499 u85 85),Z7586,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u126 Z2815 126),Z4390⟩,⟨⟨(R u76 Z480 76),Z6528,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u100 Z1860 100),(R Z3119 u128 128),(R (R Z5039 u78 78) u112 112)⟩,⟨⟨(R Z912 u84 84),Z6815,(R Z912 u84 84),(R Z912 u84 84)⟩,Z2183,Z3517,(R Z5333 u112 112)⟩,⟨⟨(R u7 Z1148 7),Z7179,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2576,Z3854,Z5794⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6228,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z7622,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R (R Z2876 u87 87) u127 127),Z4580⟩,⟨⟨(R u76 Z582 76),Z6632,(R u76 Z582 76),(R u76 Z582 76)⟩,Z1920,(R u64 Z3221 64),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨Z974,Z6855,Z974,Z974⟩,Z2242,Z3572,(R Z5417 u127 127)⟩,⟨⟨(R u121 Z1274 121),Z7259,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2645,(R Z4116 u78 78),Z5833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5871 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1378,Z7353,Z1378,Z1378⟩,Z2684,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6392,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u100 Z1741 100),(R u121 Z2959 121),(R Z4662 u112 112)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6755,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,(R u104 (R u71 Z2012 71) 104),Z3357,(R Z5167 u84 84)⟩,⟨⟨Z1034,Z6961,Z1034,Z1034⟩,(R u126 Z2380 126),Z3668,Z5561⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6028,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z7510 u85 85),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,Z2766,Z4316⟩,⟨⟨(R u1 Z398 1),(R Z6468 u85 85),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1797 100),(R u57 Z3034 57),Z4724⟩,⟨⟨(R u65 Z851 65),Z6795,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2115 121),Z3427,(R Z5276 u127 127)⟩,⟨⟨(R Z1125 u85 85),Z7064,(R Z1125 u85 85),(R Z1125 u85 85)⟩,Z2507,Z3780,(R Z5742 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6124 u85 85),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z7593,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,Z2826,Z4404⟩,⟨⟨Z493,Z6548,Z493,Z493⟩,(R u100 Z1868 100),(R u126 (R u121 Z3155 121) 126),(R Z5052 u78 78)⟩,⟨⟨Z926,(R Z6819 u85 85),Z926,Z926⟩,Z2194,Z3524,Z5386⟩,⟨⟨Z1205,Z7217,Z1205,Z1205⟩,Z2602,Z3866,(R Z5800 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6248 u85 85),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z1663 1),(R Z7634 u85 85),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u104 Z2910 104),Z4602⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z6668,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,Z1931,(R u64 (R u62 Z3267 62) 64),(R (R Z5101 u84 84) u127 127)⟩,⟨⟨Z978,Z6871,Z978,Z978⟩,Z2254,Z3595,Z5427⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z7308 u85 85),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2660,(R Z4128 u84 84),(R Z5840 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5964,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1391,Z7366,Z1391,Z1391⟩,(R u100 Z2695 100),Z4224⟩,⟨⟨(R u7 Z315 7),Z6410,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u100 Z1752 100),(R u121 Z2963 121),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨Z657,Z6763,Z657,Z657⟩,(R u71 Z2019 71),Z3375,(R (R Z5173 u84 84) u112 112)⟩,⟨⟨Z1046,Z6968,Z1046,Z1046⟩,Z2402,Z3713,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6056 u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1447,Z7529,Z1447,Z1447⟩,(R Z2771 u85 85),(R Z4344 u112 112)⟩,⟨⟨Z436,(R Z6488 u85 85),Z436,Z436⟩,(R u100 Z1848 100),(R u121 Z3059 121),(R Z4732 u127 127)⟩,⟨⟨Z877,Z6804,Z877,Z877⟩,Z2136,Z3443,(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R u7 Z1132 7),Z7101,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2535 121),Z3786,(R Z5778 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6180,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1574 u32 32),Z7598,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2839,Z4416⟩,⟨⟨(R u76 Z529 76),Z6572,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1888,(R u126 Z3198 126),(R Z5059 u84 84)⟩,⟨⟨Z943,Z6829,Z943,Z943⟩,Z2212,Z3545,(R Z5396 u127 127)⟩,⟨⟨(R u57 Z1239 57),Z7224,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2612,(R (R Z4052 u78 78) u84 84),(R Z5816 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6264,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1698 65),Z7693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u104 Z2923 104),Z4616⟩,⟨⟨(R u76 Z596 76),Z6708,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u104 Z1954 104),Z3318,(R Z5111 u84 84)⟩,⟨⟨Z982,Z6918,Z982,Z982⟩,(R u76 Z2278 76),Z3620,(R Z5490 u112 112)⟩,⟨⟨Z1336,Z7322,Z1336,Z1336⟩,Z2664,(R Z4148 u84 84),(R (R Z5846 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5984 u85 85),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1403,Z7491,Z1403,Z1403⟩,Z2703,(R Z4252 u127 127)⟩,⟨⟨(R u71 Z329 71),Z6428,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1765,(R u126 (R u121 Z2997 121) 126),Z4696⟩,⟨⟨(R u7 Z722 7),Z6769,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u104 (R u100 Z2057 100) 104),Z3386,(R (R (R Z5177 u84 84) u112 112) u127 127)⟩,⟨⟨Z1079,Z6983,Z1079,Z1079⟩,Z2417,Z3729,Z5577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6076,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1495 u85 85),(R Z7576 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u126 Z2807 126),Z4360⟩,⟨⟨(R Z461 u12 12),Z6504,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u104 (R u100 Z1855 100) 104),(R Z3095 u58 58),(R (R (R Z4920 u78 78) u84 84) u127 127)⟩,⟨⟨Z899,Z6809,Z899,Z899⟩,(R (R Z2161 u46 46) u58 58),Z3501,(R Z5312 u127 127)⟩,⟨⟨(R u7 Z1141 7),Z7133,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2544 121),Z3830,(R Z5787 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6200,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u96 Z1637 96),Z7603,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2857,Z4544⟩,⟨⟨(R u76 Z576 76),Z6592,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1897,(R u126 Z3209 126),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z6845,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,Z2237,Z3564,(R Z5407 u127 127)⟩,⟨⟨(R u121 Z1265 121),Z7245,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2623,(R Z4084 u78 78),Z5828⟩⟩,⟨⟨⟨Z261,Z6288,Z261,Z261⟩,⟨Z1712,Z7740,Z1712,Z1712⟩,(R u57 Z2947 57),Z4630⟩,⟨⟨Z609,Z6718,Z609,Z609⟩,(R u7 Z1990 7),Z3322,(R (R Z5150 u84 84) u112 112)⟩,⟨⟨Z986,Z6928,Z986,Z986⟩,(R u100 (R u76 Z2288 76) 100),Z3642,(R Z5502 u127 127)⟩,⟨⟨Z1346,Z7328,Z1346,Z1346⟩,Z2668,(R Z4160 u84 84),(R Z5850 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5862 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1372,(R Z7333 u85 85),Z1372,Z1372⟩,Z2677,(R Z4178 u84 84)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6364,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1738 u36 36),Z7822,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u121 Z2956 121),(R Z4648 u127 127)⟩,⟨⟨Z623,Z6751,Z623,Z623⟩,(R u7 Z1997 7),Z3352,(R Z5159 u84 84)⟩,⟨⟨Z992,Z6957,Z992,Z992⟩,Z2342,Z3663,Z5551⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6008,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z7501 u85 85),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,Z2719,Z4304⟩,⟨⟨Z387,(R Z6452 u85 85),Z387,Z387⟩,Z1791,(R u57 Z3022 57),Z4716⟩,⟨⟨(R u1 Z823 1),Z6776,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2086 57),Z3422,(R (R Z5191 u84 84) u127 127)⟩,⟨⟨Z1115,Z6998,Z1115,Z1115⟩,(R (R (R Z2451 u79 79) u112 112) u127 127),Z3763,(R Z5716 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z7589,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u126 Z2816 126),Z4392⟩,⟨⟨(R u76 Z481 76),Z6532,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u104 (R u100 Z1861 100) 104),(R Z3120 u128 128),(R (R Z5040 u78 78) u112 112)⟩,⟨⟨(R Z913 u84 84),Z6816,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2185,Z3519,Z5336⟩,⟨⟨(R u7 Z1149 7),Z7185,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2581 u54 54) u58 58),Z3859,(R Z5795 u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z6232,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z7627,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R (R Z2877 u87 87) u127 127),Z4584⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z6644,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,Z1921,Z3231,(R Z5078 u84 84)⟩,⟨⟨Z975,Z6856,Z975,Z975⟩,Z2243,Z3581,Z5423⟩,⟨⟨Z1288,Z7262,Z1288,Z1288⟩,Z2646,(R (R Z4120 u78 78) u127 127),(R Z5834 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5872 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1384,Z7358,Z1384,Z1384⟩,(R Z2692 u36 36),(R (R Z4188 u84 84) u127 127)⟩,⟨⟨(R u7 Z304 7),Z6400,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1743,(R u121 Z2960 121),(R Z4664 u112 112)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z6756,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,(R u104 (R u71 Z2013 71) 104),Z3359,(R Z5168 u84 84)⟩,⟨⟨Z1038,Z6962,Z1038,Z1038⟩,(R u126 Z2382 126),Z3670,Z5562⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6036,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1433 96),Z7512,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R Z2767 u85 85),Z4332⟩,⟨⟨(R u65 Z415 65),(R Z6472 u85 85),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1817,(R u121 Z3046 121),(R Z4726 u127 127)⟩,⟨⟨(R u65 Z853 65),Z6796,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2117 121),Z3428,Z5280⟩,⟨⟨(R Z1126 u85 85),(R Z7095 u85 85),(R Z1126 u85 85),(R Z1126 u85 85)⟩,(R u57 Z2509 57),Z3782,(R Z5771 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6128,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1544 126),Z7594,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2827,Z4406⟩,⟨⟨(R Z514 u12 12),Z6560,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1871,(R u126 (R u121 Z3156 121) 126),(R (R Z5053 u78 78) u127 127)⟩,⟨⟨Z938,(R Z6820 u85 85),Z938,Z938⟩,Z2196,Z3527,(R Z5389 u127 127)⟩,⟨⟨(R Z1207 u32 32),Z7218,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2607,Z3868,(R (R Z5801 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6252,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1666 1),(R Z7641 u85 85),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2911,Z4608⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z6672,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,(R u104 Z1951 104),(R u64 (R u62 Z3275 62) 64),(R Z5107 u84 84)⟩,⟨⟨Z979,Z6878,Z979,Z979⟩,(R (R Z2264 u12 12) u36 36),Z3608,(R Z5430 u127 127)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z7309,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2661,(R Z4132 u84 84),(R Z5841 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5968,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1393,Z7367,Z1393,Z1393⟩,Z2697,(R Z4228 u112 112)⟩,⟨⟨(R u7 Z316 7),Z6412,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u100 Z1753 100),(R u121 Z2964 121),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u7 Z716 7),Z6766,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2021 71),Z3382,(R (R Z5174 u84 84) u112 112)⟩,⟨⟨Z1049,(R Z6973 u85 85),Z1049,Z1049⟩,Z2404,Z3715,(R Z5569 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6060,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1461,(R Z7567 u85 85),Z1461,Z1461⟩,(R u126 Z2800 126),Z4352⟩,⟨⟨Z440,(R Z6492 u85 85),Z440,Z440⟩,(R u104 (R u100 Z1849 100) 104),Z3071,(R (R Z4904 u78 78) u84 84)⟩,⟨⟨Z879,(R Z6806 u85 85),Z879,Z879⟩,Z2151,Z3446,(R Z5302 u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z7109 u85 85),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2538 121),Z3800,(R Z5782 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6188 u85 85),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1577 u32 32),Z7599,(R Z1577 u32 32),(R Z1577 u32 32)⟩,Z2840,(R Z4418 u127 127)⟩,⟨⟨(R Z545 u79 79),Z6576,(R Z545 u79 79),(R Z545 u79 79)⟩,Z1893,(R u126 Z3199 126),(R Z5063 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6835,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2222,Z3547,(R Z5400 u112 112)⟩,⟨⟨(R u57 Z1242 57),Z7226,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2613,(R Z4056 u78 78),(R Z5817 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6268,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1703 65),Z7695,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2926 u128 128),(R Z4618 u127 127)⟩,⟨⟨Z599,Z6712,Z599,Z599⟩,(R u104 Z1963 104),Z3319,(R (R Z5114 u84 84) u127 127)⟩,⟨⟨Z983,Z6919,Z983,Z983⟩,(R u100 Z2282 100),Z3632,(R Z5491 u112 112)⟩,⟨⟨Z1337,Z7324,Z1337,Z1337⟩,Z2665,(R Z4152 u84 84),(R Z5847 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5988,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1409,Z7492,Z1409,Z1409⟩,(R u100 Z2704 100),Z4256⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),Z6436,(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,(R Z1787 u36 36),(R u126 (R u121 Z2998 121) 126),Z4700⟩,⟨⟨(R u7 Z723 7),Z6770,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u104 (R u100 Z2062 100) 104),Z3388,(R Z5181 u84 84)⟩,⟨⟨Z1082,Z6990,Z1082,Z1082⟩,Z2425,Z3732,(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6080,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1496,(R Z7577 u85 85),Z1496,Z1496⟩,(R u126 Z2809 126),Z4364⟩,⟨⟨(R Z462 u12 12),Z6508,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u104 (R u100 Z1856 100) 104),Z3105,(R Z4922 u78 78)⟩,⟨⟨Z908,Z6811,Z908,Z908⟩,(R (R Z2162 u46 46) u58 58),Z3505,Z5313⟩,⟨⟨(R u7 Z1143 7),Z7141,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2550 121),Z3833,(R Z5788 u127 127)⟩⟩,⟨⟨⟨Z141,Z6208,Z141,Z141⟩,⟨(R u96 (R u80 Z1638 80) 96),Z7604,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R Z2872 u127 127),Z4548⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z6596,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,Z1903,(R (R u126 Z3210 126) u128 128),(R Z5068 u84 84)⟩,⟨⟨Z971,Z6846,Z971,Z971⟩,Z2239,Z3566,Z5413⟩,⟨⟨(R u121 Z1268 121),Z7251,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2632,(R Z4092 u78 78),Z5829⟩⟩,⟨⟨⟨Z263,Z6292,Z263,Z263⟩,⟨Z1729,Z7751,Z1729,Z1729⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4632⟩,⟨⟨Z615,Z6728,Z615,Z615⟩,(R u7 Z1992 7),Z3323,(R Z5151 u84 84)⟩,⟨⟨Z987,Z6946,Z987,Z987⟩,Z2295,Z3644,Z5504⟩,⟨⟨Z1347,Z7329,Z1347,Z1347⟩,Z2670,(R (R Z4164 u84 84) u112 112),(R (R Z5851 u112 112) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16584 ok16584)
