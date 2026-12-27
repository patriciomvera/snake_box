import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s33333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 1117015860944044060) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192781) (lf 999873891919446024) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 8191075027137100775446) (lf 7584194637) (lf 7584194637))) (node (node (lf 352267) (lf 136348770959388) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 15704342586) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 6124985639985762959368) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 1044925284241145888) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 83566507819032) (lf 10403094675) (lf 10403094675)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424395685918) (lf 8191291192222633558024) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3482023) (lf 999900283486847014) (lf 3482023) (lf 3482023))) (node (node (lf 828750302635278472) (lf 9150593950447406153752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 50033081294923) (lf 8855419056655101018196) (lf 50033081294923) (lf 50033081294923)) (node (lf 1044961022799544484) (lf 7674737324360576057356) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473719) (lf 1044943977952362558) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 15704342582) (lf 6912598055) (lf 6912598055)) (node (lf 16175079633) (lf 792721503602212896) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332567638062) (lf 1044931880639922198) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647185) (lf 14228217940) (lf 647185) (lf 647185)) (node (lf 16107577488) (lf 1117010363385823290) (lf 16107577488) (lf 16107577488)) (node (lf 66526963769431) (lf 8191029983444245594120) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800631) (lf 891813892027105312) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981046451145187332) (lf 1080947480969265176) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11953940565911115702338) (lf 139653681234026) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 140202699579551) (lf 7674512144379207122956) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293455) (lf 127555698245674) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 139646432886812) (lf 15944730714125) (lf 15944730714125)) (node (lf 8043708269824413548682) (lf 8412724221582542372950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805324288199) (lf 693635712381304852) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 127558247759960) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1035944469373550646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 855780694075883568) (lf 14430134467) (lf 14430134467)) (node (lf 8855513644349823500462) (lf 8781541974282720559126) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 123158993305676) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 828752500516749320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712122600) (lf 747687704002871332) (lf 16712122600) (lf 16712122600))) (node (node (lf 711652314142883974) (lf 136349643374616) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 117111747289221) (lf 9150548943038434689100) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025113761) (lf 693631314334793740) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 882809992917844030) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 17046683676) (lf 6375596055) (lf 6375596055)) (node (lf 100344827939109294114897932) (lf 9371954915616207143002) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404901) (lf 828753600833699860) (lf 132506789404901) (lf 132506789404901)) (lf 3244369))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 1351139265060618252) (lf 1144037459110920246) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 14295908500) (lf 999907976779907142) (lf 14295908500) (lf 14295908500)) (node (lf 132507124957360) (lf 828755800259641370) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 9731940489) (lf 963886877818667092) (lf 9731940489) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 119861129461846) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 7305703361494888349704) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529086) (lf 7674701308757696561188) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330573015638421454868) (lf 9371900836136794882072) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15637995717) (lf 9150611993433217990732) (lf 15637995717) (lf 15637995717)) (node (lf 15772475619) (lf 828755799320117260) (lf 15772475619) (lf 15772475619)) (node (lf 3309863) (lf 999910180299456586) (lf 3309863) (lf 3309863))) (node (node (lf 10625473221738958618640) (lf 1053958868151468060) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6375989323) (lf 9371981940512506298464) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176133265261609002) (lf 1044939577087213588) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359067)))) (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 1117024657037197340) (lf 12013854883) (lf 12013854883)) (node (lf 12396716473473078771728) (lf 720652914045222924) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 893005) (lf 7674584207470803320854) (lf 893005) (lf 893005))) (node (node (lf 1400971) (lf 117656804573238) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 981896874993221690) (lf 16040452267) (lf 16040452267)) (node (lf 122609976533143) (lf 7231790284410349322248) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 7305658338692754096160) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 981868287690506264) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 139653010145376) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 5534689831825006821388) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211529) (lf 8191210143922015158310) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 9150611964845915668504) (lf 50031738724379) (lf 50031738724379)) (node (lf 99739700883462732043010058) (lf 8855446078252865290324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 56631493189671) (lf 5903633724897170210836) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440955) (lf 1044949475510583358) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 954875276826345526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8855446076609906966672) (lf 936836691275677728) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 999900282413105174) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647215) (lf 14362435670) (lf 647215) (lf 647215)) (node (lf 1515699) (lf 1144034160575987770) (lf 1515699) (lf 1515699)) (node (lf 53332287332377) (lf 828747002958528520) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114800375) (lf 1071957877122252832) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876933) (lf 981868287690752024) (lf 10268876933) (lf 10268876933)) (node (lf 13758931139) (lf 7896161338824648720460) (lf 13758931139) (lf 13758931139)) (node (lf 9371954918371161129118) (lf 8781316788803793485836) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227925) (lf 101166881636400) (lf 3227925) (lf 3227925))) (node (node (lf 10478164982626875817996) (lf 136347495383068) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 9371954913417183887446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143526567) (lf 6493974571253223391252) (lf 131407143526567) (lf 131407143526567)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 128654538793098) (lf 1008923970718318646) (lf 128654538793098) (lf 128654538793098)) (node (lf 8043744303020015894674) (lf 96765278355504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 127553415872534) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 15704612970) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 131955086458956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 1044925282630533128) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712007864) (lf 7010555471708161441828) (lf 16712007864) (lf 16712007864))) (node (node (lf 963857191810515078) (lf 8265060162915189489688) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1630279) (lf 8634058123372137234508) (lf 1630279) (lf 1630279)) (node (lf 123709957996704) (lf 6493974566855176880140) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375389) (lf 104465953390654) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 1008918473160097820) (lf 12819112095) (lf 12819112095)) (node (lf 114912724033677) (lf 8855473103149164445786) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145191) (lf 7010555462912068419604) (lf 16175145191) (lf 16175145191)) (lf 3391829))) (node (node (node (lf 1368199) (lf 1138695) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1080990361923141686) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 999913474338046032) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 855785094605422618) (lf 974965) (lf 974965))) (node (node (lf 10805715081) (lf 1117009265149542484) (lf 10805715081) (lf 10805715081)) (node (lf 69823216705567) (lf 128657222615126) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820701) (lf 101164197281800) (lf 6241820701) (lf 6241820701)) (node (lf 140203773386943) (lf 828755801064947750) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094462613) (lf 8486466127796380549144) (lf 101715094462613) (lf 101715094462613)) (node (lf 15637995657) (lf 9150666036628746534988) (lf 15637995657) (lf 15637995657)) (node (lf 15772442787) (lf 7231916387398939181068) (lf 15772442787) (lf 15772442787)) (node (lf 3522857) (lf 15570763864) (lf 3522857) (lf 3522857))) (node (node (lf 123705863954585) (lf 1008923970718318620) (lf 123705863954585) (lf 123705863954585)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962027) (lf 936830092259754004) (lf 131407411962027) (lf 131407411962027)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 139646432919606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101206735) (lf 792710508083281932) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574823) (lf 828753600967917590) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000833945388945089052676) (lf 475147) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1144026463994478650) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 5903633718300100444168) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 958549) (lf 828755800662294560) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 10200989720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162911) (lf 6124985642184786214924) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195149) (lf 127554489614374) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 9372062965723380514840) (lf 120407194820755) (lf 120407194820755)) (node (lf 120410416455883) (lf 9150611997831264501844) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400242012121219110) (lf 7674521155976508391444) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277119) (lf 7674737355146901635140) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 2617548809) (lf 1035940071326974006) (lf 2617548809) (lf 2617548809)) (node (lf 6107619411) (lf 101166076616740) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 7674701301061115166742) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302673) (lf 14630871130) (lf 1302673) (lf 1302673)) (node (lf 1466517) (lf 1144039658134208570) (lf 1466517) (lf 1466517)) (node (lf 12691900403601495457816) (lf 6493974564656153624584) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 17114783959) (lf 1044939577892519968) (lf 17114783959) (lf 17114783959))) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377182403) (lf 8486457149184428113996) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 6493929530858903093260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 7453340386469849055280) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 14362001436) (lf 2214846491) (lf 2214846491)) (node (lf 42336231399437) (lf 9150639020528540401750) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 720657310145576980) (lf 131407143297191) (lf 131407143297191)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 3288686605) (lf 1117010363385823286) (lf 3288686605) (lf 3288686605)) (node (lf 48933972254741) (lf 12348989528) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171696) (lf 6125039693076896153626) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3288473613) (lf 16644104312) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730988573316399126) (lf 119860995244116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122060489244826) (lf 7305658325498614562824) (lf 122060489244826) (lf 122060489244826)) (node (lf 1007675) (lf 7674638258362913259556) (lf 1007675) (lf 1007675))) (node (node (lf 48929945346069) (lf 9150503878454858579992) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027736550504384708614) (lf 8486511192379956658252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181475939) (lf 6493992581253686394892) (lf 7181475939) (lf 7181475939)) (node (lf 3490077) (lf 909834889216999492) (lf 3490077) (lf 3490077))) (node (node (lf 14966579355) (lf 1080976068271767580) (lf 14966579355) (lf 14966579355)) (node (lf 112713499443340) (lf 9150666044325327929434) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712016101) (lf 1044931880505704468) (lf 16712016101) (lf 16712016101)) (lf 3359063))) (node (node (node (lf 1677860873) (lf 10200743943) (lf 1677860873) (lf 1677860873)) (node (lf 3154468903) (lf 1144050653250650166) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1071978764957499486) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 7674701303260138422298) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1117010364661170262) (lf 14027071633) (lf 14027071633)) (node (lf 12819218590) (lf 123159932829786) (lf 12819218590) (lf 12819218590)) (node (lf 69825498701915) (lf 7305766411889671651336) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203706269886) (lf 792724799788285990) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88520954912905) (lf 9371909843336049639448) (lf 88520954912905) (lf 88520954912905)) (node (lf 15638077577) (lf 8412679184486756958292) (lf 15638077577) (lf 15638077577)) (node (lf 13134604257418382426180) (lf 909828289194442764) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375405) (lf 130857454469230) (lf 3375405) (lf 3375405))) (node (node (lf 123156108132504) (lf 1053962166686400540) (lf 123156108132504) (lf 123156108132504)) (node (lf 16040730831) (lf 9150639029324633423974) (lf 16040730831) (lf 16040730831)) (node (lf 130857655943338) (lf 7674539171474529533974) (lf 130857655943338) (lf 130857655943338)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 14630469686) (lf 15369281699) (lf 15369281699)) (node (lf 14027432081) (lf 936831193717538838) (lf 14027432081) (lf 14027432081)) (node (lf 69826438324327) (lf 7231916392896497319958) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112159649513604) (lf 13691314252) (lf 112159649513604) (lf 112159649513604)) (node (lf 11879694480) (lf 1035944469373550650) (lf 11879694480) (lf 11879694480)) (node (lf 9076798001593970114710) (lf 828744803935240200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7674638256163890004000) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509573) (lf 981868287690719256) (lf 46731190509573) (lf 46731190509573)) (node (lf 15235375299) (lf 136354877866086) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 7010429357724455305228) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162383) (lf 792726998811541546) (lf 3162383) (lf 3162383))) (node (node (lf 119857170497674) (lf 119852807667740) (lf 119857170497674) (lf 119857170497674)) (node (lf 129207314784459) (lf 8412697199984778100822) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108608643239) (lf 6125012668180596998164) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178821) (lf 1071965570348023878) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 162730271342600) (lf 963886874261880886) (lf 162730271342600) (lf 162730271342600)) (node (lf 14698586323) (lf 101166210785318) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485263) (lf 7674728322658879438870) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433739) (lf 15033524320) (lf 1433739) (lf 1433739)) (node (lf 12416491669) (lf 1144050653250650170) (lf 12416491669) (lf 12416491669)) (node (lf 51133398212635) (lf 7674566185375712411656) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693419988264583256) (lf 127554086961184) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517438318590189256710) (lf 125354526933016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15369674949) (lf 9371900864724097204300) (lf 15369674949) (lf 15369674949)) (node (lf 12986944728738600517712) (lf 6272586616372495335436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 8781505959779352690736) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 15435874332) (lf 2080595991) (lf 2080595991)) (node (lf 51132458639373) (lf 8412724223781565628506) (lf 51132458639373) (lf 51132458639373)) (node (lf 8781695141208057757862) (lf 6493992585651732906004) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 7315267597) (lf 1026943867054456886) (lf 7315267597) (lf 7315267597)) (node (lf 102762974726246480931749908) (lf 936853183950094398) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074417) (lf 720660608680460314) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957257) (lf 17046683659) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 128657088397396) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 765686709349597192) (lf 6510321755) (lf 6510321755)) (node (lf 1711434936395595868) (lf 891813892295540772) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 18143619751945) (lf 8412670144302153367576) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503909063) (lf 9371954907919625748556) (lf 15503909063) (lf 15503909063)) (node (lf 15504023779) (lf 6272640659568023879692) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 108863999901766) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 981901273039798300) (lf 1318945) (lf 1318945)) (node (lf 5436465223) (lf 8855464099248444571744) (lf 5436465223) (lf 5436465223)) (node (lf 59930564976683) (lf 7453340371076686266388) (lf 59930564976683) (lf 59930564976683)) (lf 3178841))) (node (node (node (lf 684626317392527492) (lf 1035911486239457304) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 14630469690) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 5534689829625983565832) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 6125057710773940551712) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 1053967666190827620) (lf 1543675923) (lf 1543675923)) (node (lf 139650795946142) (lf 131956025983066) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364418591) (lf 1044939576281907208) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227907) (lf 891813892429758502) (lf 3227907) (lf 3227907))) (node (node (lf 6789122479188201341064) (lf 9371927857734559154200) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127556637982856) (lf 8265123246295321624660) (lf 127556637982856) (lf 127556637982856)) (node (lf 125909316706469) (lf 7453340366678639755276) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522861) (lf 1044942878440718398) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 1026943867054456860) (lf 2617548835) (lf 2617548835)) (node (lf 14966972615) (lf 9372063010803357253738) (lf 14966972615) (lf 14966972615)) (node (lf 7315742821) (lf 828750302432985110) (lf 7315742821) (lf 7315742821)) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1144037459110920220) (lf 12013838499) (lf 12013838499)) (node (lf 62127843418129) (lf 666609718516678668) (lf 62127843418129) (lf 62127843418129)) (node (lf 925805) (lf 1044923084546768918) (lf 925805) (lf 925805))) (node (node (lf 614411) (lf 1105974) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 16107044922) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631447) (lf 6493920521460625080328) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 6494001599448057430048) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 10200776728) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 128657893703776) (lf 5033746499) (lf 5033746499)) (node (lf 105785658223678075989245982) (lf 999873890375893000) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3514795) (lf 127555698212902) (lf 3514795) (lf 3514795))) (node (node (lf 828750302635262088) (lf 9371954879332323426328) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 58829174317131) (lf 9150566961834990714964) (lf 58829174317131) (lf 58829174317131)) (node (lf 125909249589412) (lf 936825694213242892) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522871) (lf 7674755366246876266558) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 6912663591) (lf 16107044918) (lf 6912663591) (lf 6912663591)) (node (lf 15101206673) (lf 101165808132128) (lf 15101206673) (lf 15101206673)) (node (lf 110621361574202983892762670) (lf 855785094336987158) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385035) (lf 14362001415) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 1026940568519524410) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 1044917586049024008) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 101165807894560) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268876947) (lf 1116976278525100056) (lf 10268876947) (lf 10268876947)) (node (lf 11953868503918561476612) (lf 136355548954736) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9371954918371161194702) (lf 666609716570521612) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326223) (lf 855785096081817648) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 475164) (lf 18143888187405) (lf 18143888187405)) (node (lf 8634004080183119200394) (lf 8486511197877514797142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805324288167) (lf 6051252713483388846100) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 130857453863000) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715875) (lf 1080980466318344246) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430134419) (lf 882802292242808880) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762365821102) (lf 7674755344256643710998) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433759) (lf 15704342535) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357895706) (lf 7010501413119470108680) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905708339384) (lf 1044926384021225508) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7895918115861830975622) (lf 139648178307096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125907840311429) (lf 8265123241897275113548) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101313232) (lf 6051252709085342334988) (lf 15101313232) (lf 15101313232)) (node (lf 3244315) (lf 891817192172601406) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 954875276826345500) (lf 6375858207) (lf 6375858207)) (node (lf 114912724082885) (lf 8855464095949909688410) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835916005) (lf 7674593213570546450452) (lf 136904835916005) (lf 136904835916005)) (lf 3260753))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 1351139264657915916) (lf 1035953265466703926) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 117112082825364) (lf 936859781019861066) (lf 117112082825364) (lf 117112082825364)) (node (lf 1085498367650955440) (lf 7010528444612839030810) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715085) (lf 981901273039798279) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 792708307113869320) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 855774095059959844) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573015638421438472) (lf 8043744270026546003992) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13356277897) (lf 9371972922318135263308) (lf 13356277897) (lf 13356277897)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363)) (node (lf 3408169) (lf 114361558040656) (lf 3408169) (lf 3408169))) (node (node (lf 87046200935750735069642768) (lf 1080980466318344220) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449731147) (lf 9150666047623862812768) (lf 7449731147) (lf 7449731147)) (node (lf 109412288176133265261412394) (lf 7453367392674450538516) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1144050653250650140) (lf 15235080355) (lf 15235080355)) (node (lf 14027448525) (lf 720652914447876108) (lf 14027448525) (lf 14027448525)) (node (lf 1957999) (lf 738672808166719510) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 123154362794038) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1026932871938015290) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068439) (lf 7674512142180183867400) (lf 135804653068439) (lf 135804653068439)) (node (lf 135255098540210) (lf 7674593220167616217120) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 1008889885857382424) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 5682263784414951669772) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227913) (lf 1044939578295173158) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 8855473066865280729112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99740291179273090748661770) (lf 9150593983432754987092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 65428391780423) (lf 6124994653782087483412) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473723) (lf 999903577189843006) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 981896874993221686) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 999887086058979360) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 1071957876451164182) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81605370723245044590002182) (lf 14630469639) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606373) (lf 1117015860944044090) (lf 12416606373) (lf 12416606373)) (node (lf 66526426865689) (lf 7010456377123196321800) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 7674701306558673305632) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 1035911484024504344) (lf 117108257235077) (lf 117108257235077)) (node (lf 14295802051) (lf 8043735291414593568844) (lf 14295802051) (lf 14295802051)) (node (lf 9371954918370892693662) (lf 5682272791614206427148) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3277077) (lf 999900284157935664) (lf 3277077) (lf 3277077))) (node (node (lf 10478164980977407000588) (lf 139646432919580) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1679437) (lf 8486529212276024311894) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 828750302298767380) (lf 127008828350631) (lf 127008828350631)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 128654337392778) (lf 1026938369496236086) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 999895882152001584) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 1071939182068957206) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 16107233392) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 136353133035596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 6494001586253917896712) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 7231916400593078714404) (lf 1040507) (lf 1040507))) (node (node (lf 1253401) (lf 8412634115505134338072) (lf 1253401) (lf 1253401)) (node (lf 56630687883331) (lf 8855419052257054507084) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101198496) (lf 828750301761896460) (lf 15101198496) (lf 15101198496)) (node (lf 3391773) (lf 999903583229689918) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 1026932871938015260) (lf 14966595743) (lf 14966595743)) (node (lf 114362968260804) (lf 9150621008329054142554) (lf 114362968260804) (lf 114362968260804)) (node (lf 16712016103) (lf 7231916391796985692180) (lf 16712016103) (lf 16712016103)) (lf 3424597))) (node (node (node (lf 1630343) (lf 83572212072472) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 1117019159478976566) (lf 3288719399) (lf 3288719399)) (node (lf 48934106587207) (lf 1071971068376105040) (lf 48934106587207) (lf 48934106587207)) (node (lf 958563) (lf 882806692369694746) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 1008923970718318603) (lf 11879456905) (lf 11879456905)) (node (lf 69823216672815) (lf 131955757547606) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241755165) (lf 999900281473581064) (lf 6241755165) (lf 6241755165)) (node (lf 140204243271902) (lf 828759099599880230) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88520954929289) (lf 8634040080386325397528) (lf 88520954929289) (lf 88520954929289)) (node (lf 15638077637) (lf 9372062994310682837068) (lf 15638077637) (lf 15638077637)) (node (lf 8634112179769926238370) (lf 792710506137124876) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195179) (lf 130854232637528) (lf 3195179) (lf 3195179))) (node (node (lf 123705863905425) (lf 1117010363385823260) (lf 123705863905425) (lf 123705863905425)) (node (lf 14027448523) (lf 9150639028225121796196) (lf 14027448523) (lf 14027448523)) (node (lf 131407411765419) (lf 127553281654804) (lf 131407411765419) (lf 131407411765419)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 13690830902) (lf 1351717) (lf 1351717)) (node (lf 16174948559) (lf 855760903269236748) (lf 16174948559) (lf 16174948559)) (node (lf 62129856897071) (lf 7674593214670058078230) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 79174300680324) (lf 1138746) (lf 79174300680324) (lf 79174300680324)) (node (lf 401455) (lf 963886874261880890) (lf 401455) (lf 401455)) (node (lf 1108007568553951382) (lf 6051207670890045292552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 828759099197227040) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 918817891968008216) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 139653278580836) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862863) (lf 6272559594774731063308) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 1071947978161979430) (lf 3244301) (lf 3244301))) (node (node (lf 86871821664394) (lf 442396) (lf 86871821664394) (lf 86871821664394)) (node (lf 129206509478091) (lf 9150621005030519259220) (lf 129206509478091) (lf 129206509478091)) (node (lf 13208400238163494748198) (lf 675621313871790100) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3309887) (lf 7674755370644922777670) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 1080976068271767606) (lf 3288653833) (lf 3288653833)) (node (lf 5839151171) (lf 855774097408770084) (lf 5839151171) (lf 5839151171)) (node (lf 140203773485287) (lf 855766398478565398) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433745) (lf 15033171975) (lf 1433745) (lf 1433745)) (node (lf 12013838485) (lf 1117019159478976570) (lf 12013838485) (lf 12013838485)) (node (lf 12691900407449987498008) (lf 828750301493461000) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781975) (lf 7674737335355692335136) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (node (lf 14295867589) (lf 8634031101774372962380) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018337) (lf 7674521151578461880332) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 7674701315354766327856) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 14630469660) (lf 2214846487) (lf 2214846487)) (node (lf 44535388872717) (lf 9150666042126304673878) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 1044923084412551188) (lf 135805189808295) (lf 135805189808295)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 2885984269) (lf 1144031961552699446) (lf 2885984269) (lf 2885984269)) (node (lf 51132995510293) (lf 12349038680) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657386792661942320) (lf 6272613645666841002010) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957261) (lf 16643981323) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 123159530176596) (lf 16711622809) (lf 16711622809)) (node (lf 122060489179290) (lf 747672310840082440) (lf 122060489179290) (lf 122060489179290)) (node (lf 1007725) (lf 792723700276658212) (lf 1007725) (lf 1007725))) (node (node (lf 18143619768329) (lf 7896161310237346398232) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736550504854511622) (lf 8634085144969901506636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7181492323) (lf 7010501415318493364236) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 936856486981271620) (lf 3522845) (lf 3522845))) (node (node (lf 12819095703) (lf 1117004865827602460) (lf 12819095703) (lf 12819095703)) (node (lf 114362968211596) (lf 9372026973210245202010) (lf 114362968211596) (lf 114362968211596)) (node (lf 16712081641) (lf 855785094202769428) (lf 16712081641) (lf 16712081641)) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 10201653272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 13690830906) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 5460866824533992112136) (lf 52232641470535) (lf 52232641470535)) (node (lf 974899) (lf 8191210137324945391642) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1117012563684425818) (lf 14027202705) (lf 14027202705)) (node (lf 17047216302) (lf 125358956118106) (lf 17047216302) (lf 17047216302)) (node (lf 69825498701911) (lf 7674701293364533772296) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148553160883421374) (lf 1044931881713664038) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715631349909) (lf 8265123213309972791320) (lf 101715631349909) (lf 101715631349909)) (node (lf 127557309087940) (lf 8855401042256591503444) (lf 127557309087940) (lf 127557309087940)) (node (lf 13134604257418382426148) (lf 936849886958714892) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391789) (lf 7674728344649111994430) (lf 3391789) (lf 3391789))) (node (node (lf 123156108132496) (lf 1080983764853276700) (lf 123156108132496) (lf 123156108132496)) (node (lf 13893198023) (lf 9150666050922397696102) (lf 13893198023) (lf 13893198023)) (node (lf 129207784521898) (lf 6051252714582900473878) (lf 129207784521898) (lf 129207784521898)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 15033172022) (lf 15369281669) (lf 15369281669)) (node (lf 132506252353741) (lf 82471224541206) (lf 132506252353741) (lf 132506252353741)) (node (lf 61030076833839) (lf 7305703369191469744150) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139275) (lf 13690830859) (lf 139275) (lf 139275)) (node (lf 16107577518) (lf 1117009263874179130) (lf 16107577518) (lf 16107577518)) (node (lf 53332287348821) (lf 7010438362724686807048) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 792721501253402656) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 1008889885857595416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1613893) (lf 139653412798566) (lf 1613893) (lf 1613893)) (node (lf 140202699612367) (lf 7231790286609372577804) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211535) (lf 909828291207708714) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 123151745204252) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129206509461699) (lf 8486484176279750525014) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726957799) (lf 6272586620770541846548) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195205) (lf 1071984267951456326) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 162730942431240) (lf 981901273039798326) (lf 162730942431240) (lf 162730942431240)) (node (lf 14295916739) (lf 101166210834470) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485231) (lf 7674737329858134196246) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695883) (lf 15301927012) (lf 1695883) (lf 1695883)) (node (lf 1351829) (lf 116561923440716) (lf 1351829) (lf 1351829)) (node (lf 52232909840411) (lf 720650713075810312) (lf 52232909840411) (lf 52232909840411)) (node (lf 206716307161204) (lf 1044957170078826528) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279848181766) (lf 126454038577176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14295801989) (lf 8265105227498765598796) (lf 14295801989) (lf 14295801989)) (node (lf 12986944728738600517664) (lf 828747003226963980) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490073) (lf 936845485422542896) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 15704342556) (lf 4228112411) (lf 4228112411)) (node (lf 59928551661581) (lf 8486511200076538052698) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076843046387410583718) (lf 7010501419716539875348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315169293) (lf 1035951066443415606) (lf 7315169293) (lf 7315169293)) (node (lf 102762974726248130400518164) (lf 999903578733396030) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507191877809) (lf 6493992588950267789338) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 17046790270) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 828759097586614280) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 101166076330020) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233365) (lf 8486457120597125791768) (lf 48930482233365) (lf 48930482233365)) (node (lf 127008023044291) (lf 8486529206778466173004) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 828753600296828940) (lf 15772459235) (lf 15772459235)) (node (lf 3277089) (lf 999907981276201030) (lf 3277089) (lf 3277089))) (node (node (lf 53328528793629) (lf 1008922871206674460) (lf 53328528793629) (lf 53328528793629)) (node (lf 6376005711) (lf 9371972933313251541088) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 7674701299961603538964) (lf 61030076604459) (lf 61030076604459)) (lf 3227993))) (node (node (node (lf 1138699) (lf 1105948) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 15033172026) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 5682263782215928414216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 6493992592248802672672) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 1080989263955099748) (lf 1812111379) (lf 1812111379)) (node (lf 139650795946142) (lf 136354072559706) (lf 139650795946142) (lf 139650795946142)) (node (lf 105785658228184424664186958) (lf 7674737322161552801800) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 720660063086346376) (lf 8412724187497681911832) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127557309087880) (lf 8412697198885266473044) (lf 127557309087880) (lf 127557309087880)) (node (lf 128108474179749) (lf 7674701295563557027852) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 7674737351848366751806) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 1035951066443415580) (lf 2885984291) (lf 2885984291)) (node (lf 16040714439) (lf 9372063014101892137072) (lf 16040714439) (lf 16040714439)) (node (lf 7315742797) (lf 7010483406417541988374) (lf 7315742797) (lf 7315742797)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1080989262411497500) (lf 15235063971) (lf 15235063971)) (node (lf 12396644407632502292496) (lf 666609718919331852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7315693645) (lf 6125057705276382412822) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155211) (lf 442379) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 16643981370) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 828743704423596040) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 918817891967795224) (lf 14161191059) (lf 14161191059)) (node (lf 5570617411) (lf 131956428636256) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195735) (lf 127552476348424) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 1071957877524906022) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 8486529178191163850776) (lf 1269787) (lf 1269787)) (node (lf 58829040083011) (lf 8412724220483030745172) (lf 58829040083011) (lf 58829040083011)) (node (lf 127558718357668) (lf 8191291194421656813580) (lf 127558718357668) (lf 127558718357668)) (node (lf 3359035) (lf 936853182003937342) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 16643981366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174948497) (lf 855771898385514528) (lf 16174948497) (lf 16174948497)) (node (lf 132507192090855) (lf 891813891356016662) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385055) (lf 14362402902) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 1080983764853276730) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 8781325793804024987656) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798647) (lf 999900283084193824) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235091) (lf 1143997876691976216) (lf 117108257235091) (lf 117108257235091)) (node (lf 11953940561512599404548) (lf 139654083887216) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8265145767599913156766) (lf 8191020978444014092300) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178773) (lf 891813893100847152) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 123151745237020) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478226456714) (lf 8855446079352376918102) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 128108608413863) (lf 6125039689778361270292) (lf 128108608413863) (lf 128108608413863)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 95668988559498) (lf 1117009263874179126) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 936845487368699952) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762097385646) (lf 936831191771381782) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695903) (lf 15704580202) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 126457528238156) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584816600607743361050) (lf 7305649318299359805448) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712122552) (lf 765702102512386084) (lf 16712122552) (lf 16712122552))) (node (node (lf 963853893275631750) (lf 7896125281440327368728) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 125908377182341) (lf 8412697194487219961932) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101313184) (lf 6125039685380314759180) (lf 15101313184) (lf 15101313184)) (node (lf 3277083) (lf 909831590682116158) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 963882476215304220) (lf 10805829787) (lf 10805829787)) (node (lf 114912724082829) (lf 9150612001129799385178) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 1044926382947483668) (lf 15638257893) (lf 15638257893)) (lf 3342673))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 1351139265060569100) (lf 1053967664244621366) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 117112082825364) (lf 999910175803162698) (lf 117112082825364) (lf 117112082825364)) (node (lf 132507124760752) (lf 7010555466210603302938) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456909) (lf 1008922871206674443) (lf 11879456909) (lf 11879456909)) (node (lf 34638576148527) (lf 125358687682646) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321693) (lf 1044931879700398088) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388959) (lf 936838888352776228) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954929301) (lf 8265105198911463276568) (lf 88520954929301) (lf 88520954929301)) (node (lf 15638077639) (lf 9150621000632472748108) (lf 15638077639) (lf 15638077639)) (node (lf 15504007331) (lf 765688908372852748) (lf 15504007331) (lf 15504007331)) (node (lf 3424553) (lf 999913478834339920) (lf 3424553) (lf 3424553))) (node (node (lf 10625756950164884652048) (lf 1117009263874179100) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6375989319) (lf 9372026976508780085344) (lf 6375989319) (lf 6375989319)) (node (lf 109412288167125515646877738) (lf 7674728321559367811092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 475190) (lf 12013887651) (lf 12013887651)) (node (lf 123709085573325) (lf 738667312957390860) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929895) (lf 1044925283570057238) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 136348770959414) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1080976068271767610) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 666607517547266056) (lf 135804116066455) (lf 135804116066455)) (node (lf 991349) (lf 747685504979615776) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 1026904284635299864) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 128658162139236) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 5903624713299868942348) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260681) (lf 936839987864404006) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 9150620972045170425880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99740291233317385788735498) (lf 9371954912317672259668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029808136231) (lf 828744804740546580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 127556100227134) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 126455515504774) (lf 1008918473160097846) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839167571) (lf 127554087198752) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 7231979443291280621590) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187979) (lf 14630838362) (lf 1187979) (lf 1187979)) (node (lf 12416606357) (lf 1080989262411497530) (lf 12416606357) (lf 12416606357)) (node (lf 66526963769369) (lf 6051252706886319079432) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 855771896036704288) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295441557) (lf 1116976278525132824) (lf 14295441557) (lf 14295441557)) (node (lf 15369543875) (lf 8265096220299510841420) (lf 15369543875) (lf 15369543875)) (node (lf 9371950412022486253726) (lf 5903633720499123699724) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326229) (lf 127555698294832) (lf 3326229) (lf 3326229))) (node (node (lf 10478164982626875768844) (lf 13690830876) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535388921925) (lf 9150621006130030886998) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 7010483405318030360596) (lf 135805726941383) (lf 135805726941383)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 1035945568885194806) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076869) (lf 104465953677374) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856716849) (lf 1071984264730230806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 16107044875) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 139651667968076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 828753600028393480) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007723) (lf 7305703376888051138596) (lf 1007723) (lf 1007723))) (node (node (lf 18143619768341) (lf 8486421091800106762264) (lf 18143619768341) (lf 18143619768341)) (node (lf 12027664488512300269574) (lf 9150566957436944203852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859683) (lf 7010483400919983849484) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 127556101013566) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 1035940071326973980) (lf 10671579287) (lf 10671579287)) (node (lf 936861435992506508) (lf 8855491117547673960538) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905372803301) (lf 7674638249566820237332) (lf 136905372803301) (lf 136905372803301)) (lf 3490133))) (node (node (node (lf 1122313) (lf 83571943850008) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 1144040757645852726) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 130850138996824) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007735) (lf 101165405241370) (lf 1007735) (lf 1007735))) (node (node (lf 14026940553) (lf 1008923973604081750) (lf 14026940553) (lf 14026940553)) (node (lf 11732412989545260630046) (lf 136353804124246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 127555697967112) (lf 1826911) (lf 1826911)) (node (lf 140204243271870) (lf 7231916401692590342182) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 101715631349911) (lf 8855401009271242670104) (lf 101715631349911) (lf 101715631349911)) (node (lf 14027366537) (lf 8043744303011894837332) (lf 14027366537) (lf 14027366537)) (node (lf 1876069) (lf 855785093665898508) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 127558248497246) (lf 3260715) (lf 3260715))) (node (node (lf 88521290481808) (lf 1008926169741606940) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027448519) (lf 9150666049822886068324) (lf 14027448519) (lf 14027448519)) (node (lf 130857656139978) (lf 1044957169273520148) (lf 130857656139978) (lf 130857656139978)) (lf 3244383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 14227767350) (lf 303139) (lf 303139)) (node (lf 15101206733) (lf 909804098797781004) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574799) (lf 747680007421476886) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918813498284261508) (lf 128652189450298) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401425) (lf 981901273039798330) (lf 401425) (lf 401425)) (node (lf 1108003719927611542) (lf 6124994647185017716744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523817079) (lf 7231916398394055458848) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190509587) (lf 954846689523843096) (lf 46731190509587) (lf 46731190509587)) (node (lf 15235342531) (lf 128658296356966) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862815) (lf 6493920523659648335884) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260685) (lf 1044957170481479718) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 112155286749212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 120410282221763) (lf 9150639019429028773972) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777123) (lf 1044917586854330388) (lf 131407277777123) (lf 131407277777123)) (node (lf 3350935) (lf 936857580050448454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 3288637449) (lf 1117004865827602486) (lf 3288637449) (lf 3288637449)) (node (lf 5839151123) (lf 127554355683364) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994831) (lf 8191210135125922136086) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 15033491552) (lf 1695889) (lf 1695889)) (node (lf 1515685) (lf 1117021358502264890) (lf 1515685) (lf 1515685)) (node (lf 12691900407449987481624) (lf 7010483398720960593928) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1144050661371723990) (lf 936836689329520672) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 47832447000599) (lf 119856968712216) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369609413) (lf 8855392030659290234956) (lf 15369609413) (lf 15369609413)) (node (lf 53332689952801) (lf 6051225687487578062860) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 8191210149419573297200) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 15033171996) (lf 4228128799) (lf 4228128799)) (node (lf 51132727140365) (lf 9372026971011221946454) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266394310) (lf 6125057704176870785044) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 7315218445) (lf 1026940568519524406) (lf 7315218445) (lf 7315218445)) (node (lf 102762974726248130400632900) (lf 15570763899) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792527724592) (lf 828750302701420570) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2214731785) (lf 16644137080) (lf 2214731785) (lf 2214731785)) (node (lf 16644513944) (lf 125358553464916) (lf 16644513944) (lf 16644513944)) (node (lf 120410617757850) (lf 1044926382142177288) (lf 120410617757850) (lf 120410617757850)) (node (lf 1007709) (lf 1044931881579446308) (lf 1007709) (lf 1007709))) (node (node (lf 48930482233367) (lf 8043735262827291246616) (lf 48930482233367) (lf 48930482233367)) (node (lf 98531217821735768159698950) (lf 8855446073854818779212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913024067) (lf 738667310608580620) (lf 6913024067) (lf 6913024067)) (node (lf 3178785) (lf 107764488273988) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 1144026463994478620) (lf 14966579351) (lf 14966579351)) (node (lf 1695823) (lf 9372063002007264231514) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465828) (lf 101165002588180) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424599))) (node (node (node (lf 10268778629) (lf 10200743947) (lf 10268778629) (lf 10268778629)) (node (lf 7449468971) (lf 14227767354) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 5682227753418909384712) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007715) (lf 7674737332057157451802) (lf 1007715) (lf 1007715))) (node (node (lf 7674638256168252833928) (lf 1035951068658057312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17047216286) (lf 126458467762266) (lf 17047216286) (lf 17047216286)) (node (lf 69825364451415) (lf 855758701897170952) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 855785095410728998) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 8412697165899917639704) (lf 101715094446217) (lf 101715094446217)) (node (lf 114362498449544) (lf 9150548947436481200212) (lf 114362498449544) (lf 114362498449544)) (node (lf 107598678076771388835266596) (lf 101164465717260) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 882809986475393086) (lf 3440941) (lf 3440941))) (node (node (lf 1008894837821472912) (lf 1117012562409111580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14966972619) (lf 9372063008604333998182) (lf 14966972619) (lf 14966972619)) (node (lf 1071985919098699946) (lf 6125039690877872898070) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 15301640246) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085556881) (lf 720660610626617370) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291503) (lf 7674638250666331865110) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (node (lf 131953275027600) (lf 1144030862041055290) (lf 131953275027600) (lf 131953275027600)) (node (lf 66526426882133) (lf 7674521149379438624776) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 1044931881311010848) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 1026904284635512856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55531042086981) (lf 131957099724906) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612319) (lf 7305577262904345001996) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244303) (lf 101166478983210) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 125351036895260) (lf 18143888236565) (lf 18143888236565)) (node (lf 129207314800843) (lf 8855419057754612645974) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407277777095) (lf 828747003763834900) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 127557308186704) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1008922871206674486) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 91267720216614) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017742) (lf 8191246163922941165590) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302663) (lf 15301640203) (lf 1302663) (lf 1302663)) (node (lf 101167016476820) (lf 117661435084876) (lf 101167016476820) (lf 101167016476820)) (node (lf 50033349713947) (lf 1044923083607244808) (lf 50033349713947) (lf 50033349713947)) (node (lf 206716307144792) (lf 828753601907441700) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 84023517546408279781031942) (lf 128653061865496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369543813) (lf 8412679180088710447180) (lf 15369543813) (lf 15369543813)) (node (lf 12986944728738600452128) (lf 7010456379322219577356) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522841) (lf 999895880608448560) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 16107044892) (lf 6375596059) (lf 6375596059)) (node (lf 100344827939109294114947084) (lf 8855446081551400173658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 7674584206371291693076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178833))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 1351139265060618276) (lf 1080987063388209206) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 117112149942421) (lf 127556100513854) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 828753601236353050) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436088337) (lf 1117004865827602443) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 136353669906516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869901) (lf 7010555456314998652936) (lf 6241869901) (lf 6241869901)) (node (lf 69826438225983) (lf 127555698196516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945329673) (lf 8855392002071987912728) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466157489704943750) (lf 8634103159368411021388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 7010510422517748121612) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 127556637884486) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777241) (lf 1026937269984591900) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449747535) (lf 8855473106447699329120) (lf 7449747535) (lf 7449747535)) (node (lf 58830516477995) (lf 855765298966937620) (lf 58830516477995) (lf 58830516477995)) (lf 3277145))) (node (node (node (lf 106507) (lf 229387) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 15301640250) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 5903624711100845686792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 828752502127362080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 1080992562489983082) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 139652607492186) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 1044943974328483848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 828750302635278484) (lf 8486511163792654336024) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 127557309071496) (lf 8486484175180238897236) (lf 127557309071496) (lf 127557309071496)) (node (lf 127558718603460) (lf 855760900920426508) (lf 127558718603460) (lf 127558718603460)) (node (lf 3408183) (lf 891817185730150462) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 1053965465221333020) (lf 2886000675) (lf 2886000675)) (node (lf 16040845519) (lf 630578722877046792) (lf 16040845519) (lf 16040845519)) (node (lf 893035) (lf 7674566193072293806102) (lf 893035) (lf 893035)) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1117019159478976540) (lf 11476983971) (lf 11476983971)) (node (lf 12396716465226540220432) (lf 693631316683603980) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 893029) (lf 6493992586751244533782) (lf 893029) (lf 893029))) (node (node (lf 1269899) (lf 1138742) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 17046683706) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068487) (lf 7010429355525432049672) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 7231871362397781671968) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 954846689523630104) (lf 10403111059) (lf 10403111059)) (node (lf 6644359235) (lf 136354475212896) (lf 6644359235) (lf 6644359235)) (node (lf 123710025195727) (lf 1071931485487562760) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178761) (lf 7674701309857208188966) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 8855464059666025971736) (lf 32437673631771) (lf 32437673631771)) (node (lf 58829979623499) (lf 8634085149367948017748) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 5682272796012252938260) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8191291221909447508030) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 17046683702) (lf 95668720124038) (lf 95668720124038)) (node (lf 132506252353681) (lf 909815093511405600) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735787) (lf 101165136805910) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 647199) (lf 14362001419) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 1117012562409111610) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 5903651732698609958920) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 127555698163744) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 10201022488) (lf 14295408787) (lf 14295408787)) (node (lf 11953940565910645915652) (lf 139654620758136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9371954918371161194654) (lf 1044916486805815308) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195157) (lf 936849889374634032) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875818004) (lf 125351036928028) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8634058123378647646346) (lf 9150593984532266614870) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407143526599) (lf 6272613642368306118676) (lf 131407143526599) (lf 131407143526599)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981793255562) (lf 1144030862041055286) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 936845487771353136) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 999881586957287446) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695919) (lf 15704342539) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 128656551526476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245066955) (lf 738665111585325064) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905708339384) (lf 828759099465662500) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 963857191877664902) (lf 8043699234030272217112) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8412670172895966150788) (lf 8486484170782192386124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709957996704) (lf 6272613637970259607564) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293467) (lf 936853188446388286) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 981896874993221660) (lf 10805829783) (lf 10805829783)) (node (lf 112713566560397) (lf 8634112174264247173210) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 6494019607249497178132) (lf 136905372803303) (lf 136905372803303)) (lf 3375445))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1144039658134208566) (lf 1433647) (lf 1433647)) (node (lf 14295793812) (lf 114357464399952) (lf 14295793812) (lf 14295793812)) (node (lf 132506722107568) (lf 7231916395095520575514) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14026940557) (lf 1008922874092453972) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705591) (lf 126458199326806) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 855785093397463048) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388927) (lf 127554355396644) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84122774184073) (lf 8412679151501408124952) (lf 84122774184073) (lf 84122774184073)) (node (lf 14027382921) (lf 9150639015030982262860) (lf 14027382921) (lf 14027382921)) (node (lf 15772442819) (lf 7010555458514021908492) (lf 15772442819) (lf 15772442819)) (node (lf 3457321) (lf 122058139484248) (lf 3457321) (lf 3457321))) (node (node (lf 10625756950164884619280) (lf 1144030862041055260) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449731143) (lf 9372063005305799114848) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962059) (lf 7674755343157132083220) (lf 131407411962059) (lf 131407411962059)) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 136347495383094) (lf 15235113123) (lf 15235113123)) (node (lf 132505178595533) (lf 747674512212148236) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574827) (lf 6494001593950499291158) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5167620109) (lf 1105978) (lf 5167620109) (lf 5167620109)) (node (lf 16040583343) (lf 1117004865827602490) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951430) (lf 1044916486537379848) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 958565) (lf 1044926383752790048) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 1116976278524887064) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 131956697071716) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862871) (lf 6051198665889813790732) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 999890383050309670) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 9150638986443679940632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 113813212455107) (lf 8855464092651374805076) (lf 113813212455107) (lf 113813212455107)) (node (lf 65427854647335) (lf 7010438369321756573716) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522875) (lf 1044957172092092478) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 3288653861) (lf 1026932871938015286) (lf 3288653861) (lf 3288653861)) (node (lf 6107603027) (lf 792723702625468452) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735759) (lf 7305766419586253045782) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187975) (lf 14630469643) (lf 1187975) (lf 1187975)) (node (lf 1466533) (lf 1117018059967332410) (lf 1466533) (lf 1466533)) (node (lf 12691792317210438565912) (lf 6125039683181291503624) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17114783975) (lf 8191210140623480274976) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 112160387203096) (lf 14295408773) (lf 14295408773)) (node (lf 117111747289283) (lf 8412670172889455689804) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 7231979457584931782704) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 14227767324) (lf 1302559) (lf 1302559)) (node (lf 44535388921869) (lf 9371981935014948159574) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 7674566191972782178324) (lf 135805726941351) (lf 135805726941351)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 3288686629) (lf 1080981565829988406) (lf 3288686629) (lf 3288686629)) (node (lf 51133264076821) (lf 108864000188486) (lf 51133264076821) (lf 51133264076821)) (node (lf 1657386792662171728) (lf 6051252716781923729434) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2214731789) (lf 16643981319) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 117661971955796) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244874) (lf 7010510420318724866056) (lf 122060489244874) (lf 122060489244874)) (node (lf 1007707) (lf 7453277329477995986980) (lf 1007707) (lf 1007707))) (node (node (lf 13745439023113) (lf 8855355973274968883224) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736546106338197510) (lf 8412724216084984234060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040483) (lf 720652912099065868) (lf 6913040483) (lf 6913040483)) (node (lf 3473693) (lf 1071961177267748926) (lf 3473693) (lf 3473693))) (node (node (lf 12819095707) (lf 1053954470104891420) (lf 12819095707) (lf 12819095707)) (node (lf 114362968260748) (lf 9150639022727563657306) (lf 114362968260748) (lf 114362968260748)) (node (lf 16175145189) (lf 792714904183635988) (lf 16175145189) (lf 16175145189)) (lf 3539285))) (node (node (node (lf 1140924421) (lf 83572212285464) (lf 1140924421) (lf 1140924421)) (node (lf 7449485359) (lf 1117024657037197366) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 127558247948382) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 7453340374375221149722) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1035945571099918422) (lf 11879587985) (lf 11879587985)) (node (lf 96114251522628260181950494) (lf 139652339056726) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 7231979435594699227144) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204243140798) (lf 7305703377987562766374) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 101715094462601) (lf 9150548914451132366872) (lf 101715094462601) (lf 101715094462601)) (node (lf 15637979273) (lf 8265105231896812109908) (lf 15637979273) (lf 15637979273)) (node (lf 59930162274341) (lf 882806691430170636) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309867) (lf 1071978769453793374) (lf 3309867) (lf 3309867))) (node (node (lf 1008894837821472912) (lf 1026940568519524380) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14966989007) (lf 9372063007504822370404) (lf 14966989007) (lf 14966989007)) (node (lf 130857656139946) (lf 5903651740395191353366) (lf 130857656139946) (lf 130857656139946)) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 1106053) (lf 1106053)) (node (lf 827429) (lf 14362001462) (lf 827429) (lf 827429)) (node (lf 16174948557) (lf 999876090942701580) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574767) (lf 1044926383081701398) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112159850864778) (lf 136348770959418) (lf 112159850864778) (lf 112159850864778)) (node (lf 925745) (lf 1008922871206674490) (lf 925745) (lf 925745)) (node (lf 1108007568553853078) (lf 6493929528659879837704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147495) (lf 7305703374689027883040) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 963853888912801816) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161633475) (lf 131956831289446) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 828743704692031500) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326221) (lf 7231916403891613597738) (lf 3326221) (lf 3326221))) (node (node (lf 119857371897994) (lf 116553870131228) (lf 119857371897994) (lf 119857371897994)) (node (lf 129206375243971) (lf 9150666041026793046100) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608643271) (lf 6051225691885624573972) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 127556637098054) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (node (lf 162730942447652) (lf 1144026463994478646) (lf 162730942447652) (lf 162730942447652)) (node (lf 14430150867) (lf 792724801734443046) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 1044939577221431318) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302667) (lf 15033171979) (lf 1302667) (lf 1302667)) (node (lf 1515669) (lf 1117024657037197370) (lf 1515669) (lf 1515669)) (node (lf 1794139) (lf 7231844327605877866504) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 999887084515426336) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 123155503644696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13758931077) (lf 9150539935839179931724) (lf 13758931077) (lf 13758931077)) (node (lf 53332287299617) (lf 6125012663782550487052) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 1044939578966261808) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 15301640220) (lf 6375612447) (lf 6375612447)) (node (lf 59928820162573) (lf 9372062999808240975958) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266394278) (lf 6272631656766815633428) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 3288637453) (lf 1117012562409111606) (lf 3288637453) (lf 3288637453)) (node (lf 102762974726248130400632852) (lf 130854232744046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 7010483408616565243930) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473609) (lf 17046757502) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115739) (lf 126458065109076) (lf 34638576115739) (lf 34638576115739)) (node (lf 999919527894007962) (lf 8781397851398063046664) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 893021) (lf 855785095276511268) (lf 893021) (lf 893021))) (node (node (lf 48929945346057) (lf 8265096191712208519192) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503777987) (lf 9150593979034708475980) (lf 15503777987) (lf 15503777987)) (node (lf 6913024035) (lf 1044925282898968588) (lf 6913024035) (lf 6913024035)) (node (lf 3211553) (lf 999906881764573252) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 963886874261880860) (lf 14966841503) (lf 14966841503)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 1925227) (lf 7231979442191768993812) (lf 1925227) (lf 1925227)) (lf 3490135))) (node (node (node (lf 10268844169) (lf 1008889888475185176) (lf 10268844169) (lf 10268844169)) (node (lf 4228243495) (lf 14362001466) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 5903588682303826657288) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007699) (lf 7674755346455666966554) (lf 1007699) (lf 1007699))) (node (node (lf 1204243) (lf 1117015862219309152) (lf 1204243) (lf 1204243)) (node (lf 139650795946142) (lf 128657491050586) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364451359) (lf 8191210127429340741640) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195139) (lf 882806693175001126) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349897) (lf 9150566928849641881624) (lf 101715631349897) (lf 101715631349897)) (node (lf 1044949476048404616) (lf 9371909876321398472788) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13134604257418382180388) (lf 127555697999884) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457325) (lf 8191237178713918963774) (lf 3457325) (lf 3457325))) (node (node (lf 123156108083344) (lf 1144034160575987740) (lf 123156108083344) (lf 123156108083344)) (node (lf 16040714443) (lf 9150666053121420951658) (lf 16040714443) (lf 16040714443)) (node (lf 7584194667) (lf 6493974572352735019030) (lf 7584194667) (lf 7584194667)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 15435874358) (lf 3691372583) (lf 3691372583)) (node (lf 132505178579089) (lf 936833392740794394) (lf 132505178579089) (lf 132505178579089)) (node (lf 110620845065368920025317422) (lf 792716003695263766) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385041) (lf 14227767307) (lf 385041) (lf 385041)) (node (lf 131953275027600) (lf 1008923970718318650) (lf 131953275027600) (lf 131953275027600)) (node (lf 48934106603545) (lf 675614716802023432) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800663) (lf 855785095008075808) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981044251920580612) (lf 1035911484024471576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412128261) (lf 136355146301546) (lf 46734412128261) (lf 46734412128261)) (node (lf 140202699579599) (lf 7453151215494289850380) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 999900283755282474) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 136347495350300) (lf 18143888236557) (lf 18143888236557)) (node (lf 129207314768067) (lf 9150566962934502342742) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407277777063) (lf 7010456383720266088468) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 1071971067906162768) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 7181131819) (lf 1026937269984591926) (lf 7181131819) (lf 7181131819)) (node (lf 14698602707) (lf 127554489901094) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017710) (lf 1044943975268007958) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 34638307680295) (lf 119860458373196) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961290) (lf 6493992579054663139336) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 7305658340891777351716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118208171532435) (lf 131951596797976) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377247941) (lf 8855401037858544992332) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944727638820388896) (lf 7674539165976971395084) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162395) (lf 127555160703024) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 16643981340) (lf 4228112407) (lf 4228112407)) (node (lf 100344827939107644646129676) (lf 9150593986731289870426) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870067985174806694) (lf 6494001592850987663380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211601))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 11068532859376584917004) (lf 1117015860944044086) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 14295908548) (lf 936857581996605510) (lf 14295908548) (lf 14295908548)) (node (lf 132507124957392) (lf 6494019610548032061466) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5436219409) (lf 1117004867103031372) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 139652204838996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869853) (lf 7231916385199915925512) (lf 6241869853) (lf 6241869853)) (node (lf 14093884496544902529118) (lf 1071957877390688292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48930482233353) (lf 9150539907251877609496) (lf 48930482233353) (lf 48930482233353)) (node (lf 14027382981) (lf 8855464088253328293964) (lf 14027382981) (lf 14027382981)) (node (lf 15369789603) (lf 1044926382410612748) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 936859785516154954) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 1035944469373550620) (lf 53328528777233) (lf 53328528777233)) (node (lf 5302214727) (lf 9150621011627589025888) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609034) (lf 8191210134026410508308) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3342681))) (node (node (node (lf 221195) (lf 1138716) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 15435874362) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038389123694614) (lf 6051198663690790535176) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 738678305724858400) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1117021359777448042) (lf 10134659219) (lf 10134659219)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 936823495189987336) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3449251) (lf 101166210547750) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 8855446045267516456984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663051) (lf 8634058127770183745620) (lf 1663051) (lf 1663051)) (node (lf 127558718603428) (lf 8191210129628363997196) (lf 127558718603428) (lf 127558718603428)) (node (lf 3424567) (lf 8191246185913173721150) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 1080987063388209180) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 74775045799944) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 720658409657204758) (lf 7584194661) (lf 7584194661)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p33333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c0b2875e831701fc07d819d031543fe2b38032a1fb071c0f64093810a024a87dc6ad0d811d1604081bb05b21d140c54fdb8a823f6a87cc05121ef0214071809286bb01ac1ae50f5839614b23a2c745048143ce21f84d4a137189c3784745a1361d123c9c7f10f251ed63ca87b49fe7012c7f94079809201e2878c41707951cfe424873ea1df03e40a68136a1db00bc1a350eb810e074487150e9838e03223b5c76b04813eee0448fba8e3f2a0c59282e7144512f625e84b91f7902ae38f80aaa1cf012c7e850e581e60fb406450e381e643861f780c8a10f05ac03381430036421a03cc16700f11cae40e872aa1bf020483d447788ee11cc7de50dd8f461c1a86dc05d01061bf486550d9a13a079a86bc4eb1f7943563d287b190961ec2869c08904fa03221d2c08b0749416607781ee8f4f1b74281471d8156416409c471981561c6438e884910721c1c3d38073000e0d321d4c08b07514346034827f0191433e83e81e6a19b06ec03f80fd058641ea865c3d700ba0c0c1a750c980ba0d3a863c7bd080d1c8e39180aaa18b01740a98138a187176c1c64fc58a6a3f12860c70b0f8142fe38c80aa90632144418867ca17b017401e8072a17714d420450b98c920a7a3c8c81d0f2142de32e829ca09702ac82581e6a09f0054055904f0ded1dbe3f8876e849b022412650b58506191a3cec8390f3942ce32c8fc8a16303fc84047ad8f2a1eb2857c659053d1c6e38d80aa9f8b02ac2048fc50e3142b6141865ea15700e402e80d5033a01cc854c7270235429e0ff9054a14b1c2c38950a389b210c427784c0a06f01a481b50a1846e1d9c42150918d1a424284fc85f0f0f21443c3509d8e661d6284dc81d0ed942663e287950e2d41be04280e520dd425e35d90958db220f4428884e8ecf20ac3b3505d816202f482e47038e061f3281bc27f206d424e3fb853aa1231a5435d508f90be1f8e42887e2907f210441f47218e4202aa846c7d70ff621923e4c8510f911b8e34f84f30dc5422e15182e705bd4226071903a90b7217442d90268e4f1c9c4258708a10f03a40b58078a10b0fc4064508381c241aa840c06703a6050283fc0e903d91dae055904f0ed51d7641c875ca0fb1d64385c8390e1541ee02f80ab20b204f23c2c85d0f0941e606282fa8e23212c3884fbd8cfa1b647de882ea0ef41cc37150758d1a409c839c6d91f7a216a838cb890ff940fe33e903f0ff941be0288092a0db212c3b5506b810a011c04946fd8f5a02ac37e8722a0d31c74055506785fe4196055834f0e3a418e41c87a6a0c30c0c23c8354a0bf03f482b505d809201e282dc08b07d6032282bd05701551cce41c8732a0b31ccc41c871ca0af1c7c2d08136a077021481d472f90921cba81ec0ab207a1c1a82ac28b044f01a41135053903a1d12828c06500f11d064258740849b080412647a390921e8a827c84b0e3541363aa81e2a09740f43aa4197810e065a824c0b105311d7e07f81408e6b1cd440e875ea08f078408d90458eae410e4258726a07f21744174fe5811240fa3b0c08b1fc91bee37d8760a083217c40ac851102940fe14382488337021c083819aa07b212438c503b809e024a81cc0b101660bea81bc1ff044d20a632887018e0220a281ac6950dc23eae7d586b8a0670ce422f5031810e066a7d6c3f90a590bd634a8fac85e70bd406182f2a05f18b437647838666117a382c7050f050826104820b0d1540b62e586c08e071c0c422502b89ca077429d50298312069a813c69520314096063852aa0371b6429e901b109d408e1028032a0431a84371477b90ba1dea80fc5d30cbd40763e4901b90a21fd280cc6cb0dc5405e09a82ca906720cc33e50158e9a1f2e42087caa0271aa4376473b8e061cea808c7e90ff61e323f0c85d0fc1403e3f0885d107540362e386c0a01703bc14c50098ba61b0237fc6ff0efe0b2a803c4c10cfa1f944208832a00b1f1c3e8c85d0fa1400e016802f0ad5400635384a3026a11f27ffc28704893ff61cc83ca90471b2c36f864f10b621744114ffb8d723fe629c87f7907e21043fb4ff7840209127fac489090204427f9c06501d601e224bc311092d3fc604583f306220ea27f7c3f903aa12242924fed816a03140f74fe99fb23fa424a4001800e001400083d908e20d3409c8feb8f52168640e87348b2f165c2d0868a9fd3072c7ec86b10a5102ee05d80c100653f9e36c88011082214a102c203040a1a2a7f2c3f507513f8e03586c10d561ab41ae4fe181d2071c0b581ec9fbf0ff40644fdd820a11227edc3ef1fb3072c2924fd78d561b1a7eac2b30d153f4e07481c702d607ba7e8c0e900ca05dc03c47eb90921faa7e7c16501fe04c20fbc0af017a07ca0f8c1f7016207c27e6c6a90d893f2e06181f29f9303bc14f4fc7880a1e8c7e2c8490f793f0e1418644892f022c1f983a08923125c34084909f830d7c248452781160c2c7e045238a4e03142914fc187860fac1d04fbf843608640194fbd90ba21327ddc28904913ee610382449f6f1a3435d85731f6b20f43ffc8510ffd3ece12e87778db21ddc41588549f631b3c26e838709893ebe208842301913eb635d86e11f5720ec5c4c85d10b50656087819496e72dcc5c4849d17492dce25084a716e53ea621d843d00653e9e26c86cf09de10c425f4fa5844608da35cc68d0d71) (ReplayFast.packedGroup 6 0x47f621b8462a3f70ce423351f98842152a8fbc837103217928fac43708c147ce19f8466a3e30cfc2c151ef8202064a8f6c41b0a9547ae27684d08bc7183c2f151e98ab617b28f3c399099d47963a88852898713c426151e38f96115a8f0c6950d71477e3cd87bea3bb100430083bca3b7157c2ae8032a3b310e426751d78c0601f4040829704c147560e78192a37b136c8de51d38836150a8e8c4210a85473e24e9094a39b134c34086ef2397073c8cd51c987fe150a8e3c35f08bd47162ad857ea12b425435c51c3810601f420083bca38320fc35c51bf8aa217928dec42f098946ee04280e3019146e6029809485df0b6417751b7874a0ea418583d2a23b03c488e51b5838a1322428c05f08f221447f5813ca36715842f651b1807a0d3c737d0dd00e537667378dd9034235e28d7c281216d46b60238094a35710fc26751a9839a041c0c944c9899206528d3c10d032546962bd8461068d468e21f8505099d46860c18140a33f04048cec1c50325466e0c98197021e133a8ccc1b301f211c409c84b10fbe1ce289dc0ef2275465e0e381f4a1ff15a487f5195850646222d6c02f020604141ae85a78b4e16b434551938db614b28c8c1c92319463e0a5918d81de07b28c5c0c303d9462632d829e862b0c54189868a8ed7020413982d90ed5461e21b845ea30b18bc37550498186412285bc0f3216d460e1fc835ca3030f6c3fd517f81ca40ea8bec03700e545ee358850f0ddd45e603990a5a14a024289dc1c7227545de0028072a2eb07540a051738c721baa8b8c0eb226145be0b7908122db006c828504d8e5e41328b5c55b0af945a60e9916785020bc28b2c6270be144c60249130a2c70a0c14c5161850642ba874c06721d144868908408a2bf0a04805515d84ea41a28adc70700e545660eb82f0a2af0a040eb90e29fbf075c7ef51558ac217ca8a9c4370f05454629b8404a29f0bfc1a6514d8c5203228a5c2810531452607f8148a28f078c04887110ead45061fe91409fbf0a3c7ef51458ab617ca8a1c7290e2541f683e81e2a2831ba489a513f8766024289ec53703c544ee0b681eca273081410e509d8a6611bc0f1909d027144de23c813ca18f1fec8635135851e1912899c451023944c60ba9050a247448c178512f8dd20bca896c30906b944ae36d82f2a25311a42c3835ca18b035c862512780964142892c2f305e21ac4891c28f0dd5448629781f4a23f0bfc1a7511d8a8207ca88dc3ed06b9446635886eaa22f03fc0a051158842199a889c4170ccd44462ff881aa21f1ef4202510d9fce15d2877c1e10eb243963858072a1b71f8425f50cd8e0a19f21e4c0e707920252187c30f061a1a2a864c1bd0ff5431632683dd080d430e35890bf8a1e1baa85dc0e9215705c4845c04920a11d160d08744a0ef214c3fc8538a0eb039c049474581f61d12830c0e303d940d63659076a0430f7c86d474584e61d1242ec0d9080921661ed90ba90af020c86147a787d21e9a42ac277219921461f09060909f03ec855484b8d9641d217ac6cb05e921260d990ee908301ac872483983664312419c3d9219120ae368908a90431b2c81a481f8d964082039c05d00e5178e36685e28bcb1b342f245e18d9a17822efc6cd0bbd130e36784c2897f1b3c25f45758d1e15d20c6c07f0319063e03f818e86a3018c1a8434f80c60d3a1c5c08307150d36031834c86ab018c1aa435380c60d4a112c061044904f602f813c8273017c09c413b80be04ea09bc05f026d0e260418388812301f4048445b8d22116a22cc69108b1115e348845684830204120438d81060e3235dc68d0d751b7e36586de85bb1b4416e44c58d9e1312260c6cf09810b8636882e085bf1b4416f46bd8d1a1af222ac69108a91b8636586e08aef1a3c2bb45718d1e15c22b9c68f0ae501e60338078903b2104419480d908220323eac8410fa91dfe420877e8ecb21043b248019082200240dc851109d1ede42887b68ee721443b9474b90a21d2a00ac83900291f6e41c87da8e5320e439447fb909242fa37ac8490de91ebe424881a8f2f21243d7478f8f2e1e3a3bcc7970ef11da63cb87688ea71e5c3a9473d8f2e1cf23fcc7fb0ff11fa63fd87e88faf1fec3eb47cd8ff61f323ddc7fb0f751d463fd8750903320ac40c480f9056203a3dcc82b0f71200e41588028df3217437c481390ba204a404c85d10111e563ca88208fe71e543f947df8f2a1f7a3e2c7950f891e863ca87a08fe31fc440f47ef903a1fba3eec81d0fb91d6e40e875a8def212c37b479b90961e6a36cc8590db1214e42b86d8909f213c36c484d909a1b6241bc8550db120d642986d88cfb20dc33e482f906a19f237cc82f0cf9005637c80148def1bdc00a46f58dea0052176c2d9037609cc176418b8362062a885c0e1008e4142851c6cf21451b8e36586e2a2131aac81651078d5a1b127ffc0891ffd3fde0448ff68743022c1d04099810a02621d1c08b07450e9e04583a6845701a4115422980d208a2116c069045909160448244848f02241234249811209227dcc0891f71092e044824a8283019c0a0414780ce051a0a4c067029102560428094812f021404b414580ce05120a1c0670285065604381948327021c0c94199810e0662858c16921614036355900ca20b1d640f0510382be078a880c067038e05b40a0475f838e)) (q (ReplayFast.packedGroup 6 0x1aac477822311114c1621f8494a607030405e9302a5f702f4057806702964bec982815702be07d46fc5305a5f6052c05e80af00ce389c0a981f51d454c0e362910726031aa429552fb829602f405781f525f6019c03292ff99d2055464c52fd829a326297dc065196536ae6d5815302b236326d5cdab029e37e297cc2250e6a04f297bc22311054bd67ad858d1edd4bce1178ce4a5e3019465e52ef80d601a431685bc90f3088c43c5189817e02bc8c452ed80d201946668eeb046a3af2975c23304623b1a974c5590b754b9e00b8023043900ae38687a9069a001c0394025803e0094015803125cb3ea423145f58ac217d2971c5a525194b8605a80b30dd2191a96fc3c725bb0c2c1d040d184de034483452db8412089a96cc4bb031d4b5e0dc80fd02794b5618c868aa5a705940a152d18996125a967c27104494b36085848502914b2e34592c987ee179c18c83a2a58f46a424951c78a1e150c21b91c7091d4b1696284db09be278a962cb8109d227ca3f3c8190fcd4b0e034822900520322960c83d0ffe15c2803c4df0d9e0a8c0c49006a57f18b495ec6af0dd5446e1bc911b06f94aee2a88570a573072492552b78bbe410436f521d8ab6451490e85eca56b0e641e8524d8ab24932959c7bb10091ee6304808f106e1ee41e052b189b213c425f52af865a0cf401950ed803643b2955c05301314556045808922a94aa67748efb0bb63c1294ec801104d4a6e1118f029e433c846bb82511e594a4e27481171b3549362e2857ca42f1a942a98fbca05f1abc817520f842e15da46dc5fb11b543ce2a7868f1f79425e2009076a0e7493429d5017882a152a417c82f200b1f3422a4e6d870e3e9a6cec60b0dc122c6312866090d336ac6ce819f1a2d0b4643482d105b222c2731cda3033e343a72bc68d05ce0bd269ecd2b1a6e0b0c69e48b1810a021c45882d09ca7022c042841b079d37be34690969b4f15442b94d478116021c28484d290d302244348d47033e06846d34d4790d202140448d13033a351a6ecc42f08ad22e604580871171367e35390169b3710b424f84569b0f13a43538135093e045c23e900508ad3536368920e91b7154411f83870bc922e621c84d4916322c41618d871bde068c69545958b2a1a2a03dc07b004e02dc0a08149242e2352458c085010e39446cc81a31a6d224e41b87010c9d1e2e40c878a905320a441b4887906e200c2b84869810a02240438d391ca6068c6cd478da0e61b823c4c08b0112459227bc6d125250b46042808704ab095494e407b816e009c0a490f300f622c212ad29b1b5a06846a6407b816e009c0a4825523ea224c05c82f1110e009c05b814102960524736807b05ce4aa445c407b826621fc0c484df0d360a8c045808500f602240438dd905be367c7318d3d0f121e3401f81a30efe1fa472b82d1114221a445c8fe104e210bc8bd8cab0982236c066807307c213dc81e4e6d90fe009c0c492ab220239b237fc6ff10c14a7694e8e56a55b211c16552ab810a021c9558da0908f1c1442352ab9cb2068c6a04255816e02e417882549097143c2a24255804e02dc0a490f31162009c05b814102d2224c43f818904aa212a954d17b11b5212e05b8027028204b405b8027029243cc458875f0226224c443887f0d1a1b4426f88a1085e212c45c91e2909745ec2a288db09da0b9c42550f38116021c8794255810a02240438d3b04aa398245cc8b9094e2282953c70308ad34fe0d1819d1a7d4a963808836a3c7478c41a52a3a41e1152736c085010e39b2950c68d0d7220f494fc7ff103619d42b9529d9b3e068c69e529b833a067c68c4d4f8342353a94cc5c9053d39b66ea8e6d034235d294bc285040e08a294ac27f25194a4e2fe823f109a1e1416e5291841a083c345528f8fc61fd429d528d83fe08a2945c52b016210a2944d0d507194a1e18684370b8a0d1a942c0f308514a0e1f183030b1a0d52940c58d06a549fe07e871ca4fb489c1d4527b81060f843fd52798a6214026bcc3ad076635e293bc5d7048d49d634e86e0a4e703bc938c1c9019149be32e829aa4db03bc935c1cb019149a613e8ff6a4cf03a489352658bfe48ca42dc85b1075498e2bb92619f6a1aea167c067059d497e2a88574a4bb0ebc1d68d1aa17f42fc16a525b8ca249663808842a17f1ab485f52579cde0d3292acd2302ae3422847d08f0981494e25986738fbe1c3a167c06b09210b1e1638673059d494601b83af0121493e25d8388a17f072417890bf016607d2926c7f910a544ce0219132a497022414380c8a4931144257524388a2490c0395247821a40c428b82f2a48b03e407e8d0aa4871c9c08e524183920bc291fc0b305e11c7602f871ca47b016401950bf85e20bcc14790bea477143c1795239816a02cc3748642a46f073408381488543073c14382f085370a84059829aa46b184432852338a9e15ca918c42d0936115a917c591245b20243fe522b8ff22192914c15919e9489e21f84d0a44b0ccc23352238672174422f86850af9488621c8782a43f10e422f521d85123fda90dc2b70d8948664008816a42f1ab49065215906e1c0432a52138d82484633f857ea41f1f34429520d85a61b12905c4f109b214ea904c43908c1481e1cc91a2a40b1f243ff85710cf211522f1c5f70bc5480e21c8464a403173c2be51ff8672) (ReplayFast.packedGroup 6 0x3caa5b6c4f109e62db2958c42f25614e06221868a974713d45d1537fa69e06029bec0c303e91fde3fb86bc90b7216c35c4817903a205c2f2537b8ba6444a9bcc4150a854dde41f9090a6eb184493a5373838a03229b8c81b26df20f484851f78d9a47da9b6c5ff0db14dae2fb8beca6d320f435c536783ba24e29b2c6a90ddd254e2508952a13f07140f948fda13e1b8247dcbf70bfe2faa47cc8f90bee17e447d48f991f217fc47e5363894242523dcc4eb0f71469602c91a4a34307548d0519982b6466284ec1b721391dae0dd876a823f010c08f46fd87ca1bf2015c0d90055034603e80d0a2070354881528b87de4a2a93cc3db24f1491e0eb924690a3070442842ef84e60bba2d6c3fb0b59408606c90209cb317e472c46f780c21bda96cc1bd25b14a061f39280a27f034c89f5273850249ca6c3c42d1b0d130e26c84c2a38718048e1485981ba216242bc3e310ad1e9e0e187a6909f056442742f58d1a0bd299cc05926714c6e1eb931aa6630744998536183a23e8298cc03f263142ce14190b2a5a7071c969525f8bf2497a8e3c6b1238d48c62709230a23b072c88e516f81d645ba424c05f10914d7e1438ff6899307442644fb9850a3ee29aec3a5074610e41858464a6b70ff414480c8a6b3100429c535783fe089a9aac2170c0e48ca9a9c27f045908e610b8607047248cc3b1c7ff0ec5047e228811e8e331c64001800f24ad4d460ff822a86a30bfc1a8534f828e45240c1534d81ce025a9a5c3f7051217ac32052cf83fa4b3a9a4c6b1087e145c24753478a2e489a6a7c4db1a9d396618e925e9a9f13a427389c69a8335046a78e58a68b1a8c34c869f17e925564aa84df120d253e4c3894f063a25729a1c0f301de15229a0c0eb053d4cfe5c9831d16c93eb62408faca53b4a74328533d8a6e10228d6c0e123594cee02480ff02ce04c299cc57b266f080410e533588721342999c1d123dd40a626f90288acb15940194fab8d2a3eaa98dc301075a0e226f9cdf304664c6a998c3f5099614a2997c10721011c9e2b383970bd904861a3844b00e61c9c090463f83a60be231ec63d018e18fa33dc6110dc221843bf880d059219ec2c8522f8a9e4994308922ea65b014c04951df8766010406983d905fe477c8a787a520c61e6c3e08323095210128efc3b30082034c24f84a30646477c202504f80fe03f40dc904ea657127c25184a517151bf603f806308da06f437e914ea65318142b852c18d2e153c96086ba9c0b08d47025327856a160a992c4db085e11527d5cfab0dbd4c8e25b8524a64311243454d41834606746a0531f83824c7623c8138a63708c4766531983464c6237bc08103fa1bda98cc0cf01214c5e340846090f300fc0678878a62b1a14232531389fa1fcc39c531180d6019c342867f09314c3e39c87f30a014c3634c86b8a617216c84853038d521b02980c0bf015e0a7a6ecc4db1bb14bee2f58246a5ef1ae437c883aa5e71ea483185a120d2002c09c52f18aa217e42b952ef8ab215fa93fc6850cfe1252907c0bf015e0a628a1d2f319a93e8626590308b7b153c2b845b98b7a19fc2dc4879834621e2700c6950dbd329e1cc85ec98f71abc9774c7786060e2263ac1b924fd23d647a8c7d18e6067c63d48f591ea31dc0d08ca691eb068c0ce8c7490f302448a1811c90ef00f403983250f361c22436c607241d07de05e8877015e07d443c81f710da23d436080bf015e019c2e9829f10e64c041198e1f02a63a6a436c0bd10ee02bc0fa887903ee01a40338e471e1e3adc0a98fa10b9621b243cc1f700d201946818cd311ea1b042e592f7117d21de43b8878911310b422a487983ee0b4c7b3487785a64c0a0fbc06700ca21dc16981f7030121de9858879046622241ff806b00ca21dc7008157261a21b2700c0bd015e07d405f80671c0237dc47a9009053d21de29b815f10ed21e6985888907fe02f4057806b00ce019497d82d303ea4bc4648853710f24c362e5837aa5f701949818ceaa5e34c2c44480bd015e07d497d88770a6e21b42e592f0a5f702f405781f5261622241ff80bf00d6019497d815102aa31f415c8cad045e0dec2e9829f19614c2e05e80af00d2019c032930b05a607d4439930d192a0554657530d80d2019c0ab815f1be94c2e03493031e0146c62388e049ddf0bfc8d84ebf80d601a40328cd11be73afc11a8eee911322241698df2a60b08bc1188ce29be737cc4394e7f818202f403580670a564c142944df3817a02bc0fa888900ce01946f993012616327c67f8cbb029a220c64682c3057233d473f822f19c646bc682530b817a02bc0fa8df32602019c985815302b208c46c982b91cfd4c2e98080671bfe053c6d882b9046239fa6f9c06900ce4c2c0ab815d02be36246fa82b9046237ca985c0bf00d2019c032930b02aa056c64a8c9d18f20ae4649822f194642dc64b530b817e01a40338065195e32e4648815118fa0ae4656822f197a42dc6584e7f80ce01947058cc702a639fa984c23302ba36e2983cc9702a2320a980c06900ce01946698e1502a63a327adc06900ce01947ad8c9502ba362a7adc06900ca055c0a88c809c5301ac0338437092923d606080bd0d5a4c02445c79b064521e6445822311e921b643c886c91df019c035849111492226981806700d612440348f671eb638a478084710d8a))) (q (q (ReplayFast.packedGroup 6 0x2dbc27a8b78a91f053c67a4973a91e25cc27a896492f325e4277897099b73bac9758cda8e33018c38c54dd94ea0b9c50a477f8efe2182a6dca7909ea29da081c103020a1a2aa59c695296553660e5852aa9af042424a54d583fa1daaa69c4dd274d31166229214975f1a5c5d753778c0237ba700d3771c015326a648adca997532c24e94cb095624caa68c4450745533e13e829c889b1a5434793f5089a4dc2a66c3f906f5532e56784a512615326576849f12810e3e1e791b7071e1d82a63c42f09b65192a62c49522ea123aa61ca21127a04d457454c18d02117aa5fd0bb06e952f62a885dea97704d471354b9885e10b457053a18d1e4e82a5bc50f257d52d6171917aa8cb5194426508d8d3e423436f54b38d3e1a84528508f8d3e13d4218908f0dbd52c605a852ca95f217c37054ada95a136c26e8b36a95b2e0c2738b4ca07f40fc93254aba4ca2c62a54c42f08622dd27dac60d1f692e864bd84a517411f9e3f38fb0a6c71284256896696e312845b845658d1a4d8a2b1c6b30d16158c2b250f1866643c2a53c49d1751529634d93f2a9470cbc232508da11a11f29f9c5510bf24fca42dc69510b5470637191c110c152860a582d4a7d74fac3fe549fa1321012a27d44f0ff94ec628f86ea9f6b181c347881b109a4ec441288130ca2093ca464da7842e369c35e4e598d1e1b3472c4da79f6a369aa4ec4ab093a2592a4dc6a10d4e2ea27d2c8070ed23e9286dd0db0ff9526605587ef09f9525e34f843109ea423c80c54958b9643ea947c4d909464a3c7d354938d5a4022a48c4f109e62e72a47c4f109e6258aa46c5510bc1522e3668fe7257552263bc88068ec71d8c11d5487844608e2a42c5530d4a1834a41c2230b2152061fa85248833102c20c547f8062112272cce5910692d762fe8b5ca8fb0c541ae547b8d1e4ec2a3cc31d264a51de9ce8576a7fb0c749fe547586364802a39c0b50a5551c62e89302a8df174487d546d8d5e1bb2a35c0f103ea0314214544b8c061844a255259a4b21952a34c14d0a75519e14b8650a8cb1f84260544f8fc2513aa31c4f3270d400621884ef2001518619e8580a8bf206c42f86dea8bb0fd41d1545b8d9a206aa2cc843101e1642a2bc5592769515631784130cbd514e14682268deb1bd43cc8324a8a315642c053b586b24ed28e7c699239d513e2178fb0a89b1a6c34b8a40a8970a5ca14467b8d4219eaa24c4e109b62efa1c8c3ef07220f2aa23c4d9170529b634a869b0d2e29b2a22c5530c1a1782a21c4372755510605a8524a87f50fc7c385371d5d50fe29985311d5550f67568f850a6a3e2a4b5c69b0d32285a4a2c96b070e2512a1dc6cf0d9a2bda9d2d3a507a150e634c869b149150de0638524a86b047482281e2a12f138c84b543386160e8aa18c60f1c01417e02f905ea85f180c2fe8bcca84317f4a10542d8bfa18245b3542b8d021b02a14d25b2121509e27984a11f550ef6200808f077950968418376a8470c642be54218c062fdaa0fc4f32055507627284e3139d4b0630392c0a83713bc5294b9989e22e62696c1351a59506627a84f1174d505ea0b8bbf09be2802a0bc4d909ca27d2a0ac9b309b226d284ac68d2129504e27a8ba0a823424c35c540f960e13944df540d8ab217042be540b8d661a2aa04d40913a6138c500540989d613945ab5405a80a138c27289caa80f501c56084eb1369501e27184e5135950165a784eb13f1500e21c805900aa1192a00d40109b2137c4ed540196f213944ec4ff99ff247829fac5f924c24aea820d3d920824fd29ffc60710354ff695d9005a00a20129fdc42f27f310b45cf53f789d24fda3e7c605063a1f3a9fbc4db09c227b29fac6190d3a1b7a9f9c2171f6d4fc62538a58a7df108433153ed8ba61b229f5c42d0df1116e22d8804a7d313cc36f53e789ce20da9f2c4e113354a8e2a786971f6d42b68568666a16b42d433347cf8d224a8a39ec41b0a8d058609a87cf0e7a05829f1c4170b92197a80fc417203d4ace35486ea877f0efc9598574a7c31a5c35d53d3a7a60e8a9efc05101314b5618b92d4a7bb20dc40c93d8a7b712742538ba0a7a7031c05a93d2a7b3154c30c85dea7af03cc14c53d58842197a72cc8011cb12d76303860916b94f4e14c93baa7a3153434553cf8eee098a9e6c08f2797214c3dd83bea793173c2bf53c7a78e4f244e184e313b54f2627284eb16594f1e27384e109d227229e2c05101294f0e4f284eb166d4f0655d84eb135d4efe1f5854288b71f3422d53bd8ab217042bf53bb87d60fdc33253b987d60e8a9dbc60525814ed635985b4a0e713cc83953b386220fcc1d149e9893a27a29d8c6cd0aa217e49d7cfe70ae54eb63af8490a7571ac434553a98d6616fa9d3c69f09ea40d2915d22b0a714e961d483eb07a54d9e9b389b6a01f403c2624b9989e62e628e0c69523814e8e80882e0a6c71a649b153a18bfe4e3220cc419019146fe2fc91bea71f1b342a9869710624e3a9cfc459273b1f34402539787ee0a249cb539b8d5e16fa9ccc319061615f29cbc24700620ea29cad38726ef4ddc4305393866a49329c8c1cd03354dc63659370a71f20f435d538d903620f435e41ada3ca06b29c5c7cd08b14e262a785ff110d4e1e34e86110dbd4e169328651045e16429c1c6ad091d3cae58e861116293c9e7938e930a6a) (ReplayFast.packedGroup 6 0x17406b82690155578621c959ea86b03e40d99434a1b7136c2178551063a4ca41c390daabb347d402b845eab9b0b9c15182dca9ff1584a7f4d3babb2573469d55df8cb24d2aaeec101020a1342aedc625236557660d18d3a9a6f068c0ce8d36abaf2c6c53f82e7143d575623894bcaba706d406e8722aba318f432083fd0ddd573e76e8f2d045e3c0a6d8c54301e215126d0c69109d2206a6a5cd4b1a2136666918da1033e36c26a5cd99033e369269dcd4b033a34eaae6c1a11ca94bfe97f815f02a6389aae5d5cb02be054c70f55cbab9a325a705d5cb02be382aae6c15519c5572e66381551925572607e8138a5234a4412255c787ea132c96e55c587ea4b72103c2070b3e08a2ae1d2911ffd57062cc868aab7f1d6c0f355bd88e212baaddc30307be0d3aadcc10b029150ce1f5943285bf0a8c16f55b783a2064aadac1d5028d56ce4a88b41026a28d2ad8c1b321b204daa1fc36d0a951e863d08716a27b037489e543da87e50f24fdc99b044627eaad7c0ff20ba0502ad6d581045a042c0618140aa27041ca8955ab81d207d2ad4c3f306220d72ad3c93303ba26c2ad2cb09128607744e05589ab12135426885812b470c2ca2e55a187d2188aacfc39909a9567628484d0ab3705a4accc0ff0289565e146822cab2b074c0a353bf8a0e4efc2675593895613a484a47038e064c32ac8c3d7080d563e35686c6a38312848e052a18d1e4a84337866d275d56360968462ab171a543659094ab131a1426884d506325172ac3c6b10dd6145c9ddc3f5074118a69dd86290bd9218e4078862ab0b110c24a5071a6ea41c4932554b8d1a13ac9b855478c1e551a808c0591ac9130680884c0a3c31274aa591e09ebb16347ae46ff8d421bfc40f5583838a064c01091baab0308241155527807203ec0ce80d5031a549c039557f838211bca82557d87ca453aabdc3d908e2453a870c0ed00ca075c870557981d2152aabbc089050a0322abac3df06060d328bcc0fb03620632124c3b122f1083e1248245041e17b2ab9c533036e440aab8c10726c1490e01c9242a26f070489b556f85fe55b62288322aad7156c2f755698c4e17ba705c1531c15559e3868072aacb1a7c37f86e2aac722d446881f70d521ab446b84f3114955860ec817a886b03e421a847caabf3d3c2c68f429e1f01a40338f0f0586391aaaec5eb07454d662719358aab70624851555985460b22aabc42d08f543be06a90eeaaab0c6caa9c3ff06e9554619c9200a8231384253941089331ac40358067087e145c24c554f829e053465e554da45a164a720c6111c814a9e95386b8aa9720f475fc7c911110a461488213045e3afaaa4c80b0ffe4d529c2c54f0bfe217c43088630ffe20343809384a62b4c542c15547852e180ca1455458672487aaa1c339249955069488246a45f1a74917402b87b200aa177c1bb05dd52f60a69540a91b17e4a5e54018bf252329fbd3f728014e5e2f59396a57717e495d51c389c6470a554c6cb15514b4e07f92d2824300e409052178d9a485a25ec6cf097943960a890e4a0af017c82b52f380be4bca984c231261155060d99504a4af054c01585a11072004c0029256a7ff1a3c9ff529f8d1e4a7aa9fc4dd1069496692c86baaa7b4afc316902f0b82455c330553b825a1182a9cc6a9241954de0e49122a4831bac377828f2481405626f842f022e115c80a9028aa6b0a0c93655338a12151a85ad0b50cbd33a66ea8ce9029e389aa98c0c3018a190a794c5ef1f7216fa76dcf291db608bc77f552f810a022c1e8552d810e022c26a552b87c212ec63b55298d021a0c08855278e821c222d7c5af0d1554962768544a6fb02cc9be5419838a40c25bcd41916f22efaa91cef50462339a9a2c55f27912ebe9a28baea0ef13cc83b55098c56546c332425d847e097297ec505244d36ae6d58cb325fa3212554c6cf0da22aa2012c331004953fe31285eea9cf18242fe8ac6a7031acc9c04f1d847a53fa78ccf191716138c59b4f1989c2139c5ab4ec59e3a3ca41288d749ad7539c3314d65811654226aacd551e3235ac1298ed29aab355412782571ac935566aa82511d8954861f7852a8a7f138429f551f815a02e414c551d84fa0922a87c0c72a1d546e13e82830bdd54662ad93bd0c4a49a42f7551784fa0912a8ac2d51e91544e0e68142aa233c8c6b682571dad22c62e088b0aa1f02d414c513f808244faa86c20104953cf60e681070281340e6818f0f04663cf2a85c3170891542618580329b2713b49854c8d993e36c464681531b25541e09c800b0ff5541607c8138993f32ec64f81591bfd32ee0a6814f1975540e18b83a0aa0333a479482331dfd52c605894b0a9ff182c2f754fd851e191a63ac47918e94e36346938ca953156c8f485f3040253da9fcd4a927f22e0a956c695255a4782a47d48f1bb953eea7a868aa5d718241324cdb90261782660ccdb19824bac75e54f982161a2aa7bc5f30c560912a7ac2a5054e00ca1e4c053079153ce0ea8180a9cf02cc05a8646a71f1a349c74cdba9ce336aa78cf3719f208cc7854cfd994611e467e54ef851a08a2a76ca8505ce2892a75cf470a6e3a7a5bcc4f3173d2db65b68b78a9d3288430c8a1ea9cf08d41178ccca993532ca6454e599da3cb4a71c2331e0553862768e00a91f523c71954df99ce374c0ac8e9e96f3)) (q (ReplayFast.packedGroup 6 0x347c68e8d251a52122496695a89f8b0f6c7e2523da47a3482b36c3691a4d541e3e087bd0e66541ab35c08b1a3e349c1b88d212cd30da48578d1caccf019407580c8accb06d413687faacc7064c6855661810209cc834565d82da345ab12c2331a2148f61b28d26a47308cc68a5191861e48f2857c0dd0606018c1eb808300ca42bc68a820723221ecc3e09069036a06dc0d981b11a3234946848d0b24724cf46915239810e0f5c324864d1a523f7c91c85d7071a12dc9c850af81ba0f5c1b7925d215e06cc0d88d091a16348c8a887c120c655d42349236a15f0dbc68d80eb01ba0c0c03183d7010642bc1a790630f8241a4ac88267217142be1b7925d01d6348c06e830300c60f5c04191510f7e1ef43d887fb0716099c30d90af1a5157be0ea8142aaef11b46915191a0c655d42349191036606c46848d0b2cb2544a8c8c20700c6020c1eb80dd0ff61ef406e83d71a4646448a8420784ce09a4135826f1a2634441038d28a3230dbc92e512187ba34a2870c3e521c23492873d1211a22345c873822f1a1d44863d58d29051a167c114801d2bdd1eae30591211a121eac68a96252aed1eaeb12836f1a360f9cb2e914f0f561bec0748ff320a2343c00e919104fe08a42e48fc8a323344413c858d03f2089416191911a3155de074905101d20dbc68d965d07ce01940258d0f045e34446918371229e3484831864d01be1f0420384091bce14c469281cb07ea55dc1278d12a2434a340b581c72242463468a565f8dba49e2890cd2907ce5974074816b06de346c17f834d20c61f040e3864d01be4482b2ec4692cb634240e39086acb711c4691562582ee345aaf7cfd11a2d0c5e1fa8316a8670c0c1808d1d06c6346a037c22f0466349c6878c7300de4a361b88d2080df16341f380df0c9a08cc6398d1721ce348c686933d0f82418c1a78353060601bc2368d1f251a34929e5c3c3286543861ef83d91a3e348404590e0a3ab041c8ea52cd82924b3408485a6a51b06cc0d88d0b2ae234228d2c0351a2d01be1818d1f05fe346c00782fd1a4e09bc32680df07b2018c39190c70f8a1e541d5840900de187c2c3858d1a224a3469295c5098e4694687824f252e344a946c0df0c9a10242988d229cdf4a3437bc2351a1d01be271830305fe300c60285fb279500d60d780351a1a44040b68107028e342c0dd90bf1a3100d60d881b7036a342c6928d19246e120c24580352bde344201ad23709120a846898d1d1e7a05bc6398469029600d48978d28806b00d494080071cdd00d61f3858d010209e40338061069e08cc11887a520c61eb468a8d0f0e1e01bc8349625029605b477780731a1a346c01a81b1036e06d46858d251a32021c08392370916120c1029247061e00ca037c0d500de343437b80f72201589679e8d0b036244ee89d8d0ca2df349c1b48d1d06de346c040827900c216341f382ff1fc2343468b916f1a320dc41a796251a4159660b78d168b2b166c2ca4d3b9cf614dc76848699a7621a2b2bca1d05ce29f2104c481090e08226fccea31966055c6fc5655a9da2c9ab29ca1b05ce29ea6c4c15702ba057c6c4533f891a1a2a6f2d25d1bc9379e99f8de70762348299fc3b3075a347a5f4d33f17d159460d9847102754cf61ec933cac9f03e482b564d80b20d1ab25c3ad2b22176cb24c7bf0f620e2aac8c3ad2b21591e06c8409218201cab22c4791755426684c8406ac871c749798edd80260d32676cedd1e0608c4676564183d21522b1fc1e90a8958f6562808f137158eea8d862b0cc1502e15a91c49cc713a42758b308b6b156431686af1cc616d2476c4372815239e19a858491c3238424e84a711d9238647084a111cd58e6216849d08ad58de2178d99822e115a6b1c23f112b022c0428089010e023c6b18d39070e062444a4d419a823662b1ac33f2a5d58ce19c9186ac6308fc44b562f825a47eab16c31b230d58ae09691f49cc750341af865e9c9f094c1288db899b718b49ea45f5811602242fa425d84ba08fc66d87709b47053c6e94d979cc6365a6a1cd431c9e06846d14d4583423512b14c19f03c5589e831834eac4b1eb4ae95623817202dc1785113882e0cd42e783d30b0a41bc88956218d9a17ec275881aac3f00bc22295b789aa56dc267561d937a27049ba89b8a82b2b4c27289ae90f722d4272887a978327942708a0093ef27dc2728bc095e3505427284df15e1586e044808b2289586636685f7212920a63468828ac2f139440d5615863a4aeab09c5ff0ca1584614785ee9023204416352638bfe498a408c7051021583e3d187d8a1bb4374aba560d8f461e62b05c3d91f8e55d2b04c1bf2a09581e06c90bcac0b14442a2548b8bf2522a28fc51f2309580ea9a865eac031094333556f8846260e0f5854a92f3010cab7497392e625e44c155ff86b24ea2afec5610bdd520e3529482abf7565c9a98660abf31584afbc6330bdd57d60809360abe7075c29254d7a9ae5312af8c21725e157be14592da862f0c5c26383a8abdb10e4230936989aa4ccc2675205a40a4da2af5c04f013157a618d924cabcf0cfc22f553d8c5a1704a9e865eaa6b0ff4a9a55598d621484377484785ce1a6c76a88472121450e1fe83f523653bce35786330b6d3b5611195589d873b0c8a18cc89d873b0c11982311da93b0e76182351de5579629a81e4abc7) (q (ReplayFast.packedGroup 6 0xf541f483dd1a4a34847d7852a8edb175c2c38d291a1606ec03f95530e4202ac3f8875b0c461b746929143029606ec010802700220324295852f03d6079c68645b3820e342c0dd85af1a22018403f955301ee00bc01682471a2607f416c85b30482345c2ed816f1a3e31cc3b680ab20a608cc0c78d15096e543c1d455b19a52041c68581bb05c616bc688806100fe042c084955301ee00bc00d802d0d1615842ac82471a2607f416c85b30482176c68f876d0156414c0c7821d096e343c3b082171a4a1bcc36e8ab08edb00bc010802700220f541ee83a3083234822d9c07f2aa603dc3b6906d20a61c6c0c783e707c612dc68e8ff11a3d16ae2d585b30d1549de93b838caaa7554c13385af805a089a2d4c5a90b5d554e68882771a3209c4689802d1ffd52be37385e90d154cbe375867f0bd949f61fb85e724f94a56639853107b65a2c69383611a3642f492287070e1e1fac3e284fd10ba12dc1d58496a48b01ac298968b038206f40db81c31a12342c6868d19010e041c99790bd0e1e1f1492283f324e6345494a846906b252ba997c14b265d52be1f9803d0a620f6cb4590bd2c8e1c1c38786490c9a1fac3e28d2910ba44d41d586db092e12dc27d5295802259740a1513b80ba14c41ed968b002241a43fd870b0f7a42f442e9245029649541d58497096e526423481469f8b0f741ff8d1f1bce49142ed83012c9139be0db8fc490830f741f383e31a42347468f808b108123ae68a828d1a4e167c73746fdad1601ca13ac0611a26020438387fb1a2e066e68c81bf1a1206d489d40158a6a06dc68e83d90336161c2c68d11252a348c6879689002a184442c419b8a6a06dc0ec84ed1a3a0bfc1ec968b07fe00441a787a920c61fbc3e088591a4e348c2a4846d2d1213f430b84b704ea1bf44758d0b03361242979cd1b1a3a0bfc1ec806301165a2c00883f525e634a4a578d0d2aa60194075966721a2434c1408d111a2634642c681b52c4e5982a57c3ff0f560dd2979c3f507fe0044141966706e94916b4583ff1a3e379c1eb8404a10b0a0c842509da13a344437d90a780de345284ec03d05fe0f9c2c3834f0f5a1c3c8318063213a345406b823500e6343c92a90a71a323ee401a96611a25427613f90b71a4d419e06a882982be01ca37dc60b069249bc2dc4275ad16018c3d5836f1a1a346c0db9066844b4bcc1a641d38df64b3a051d0bd1a35004669182751a225944690801107b634940eb8d1903aa342416181cb1a1a0744922968b0a6e0554ad84011aca23484b4582751a2206bc60288292d06343405180111a32074c0e781d71a12491469285352d22348c237909d0e3a04e413c87390f8a1f7c3f98859080a12cc25792790c02368434a94ae80235944690968b1052028cb418d0d04ea344403081af04ee02ac3ad80111a120754692853503ce0754b428d24802309d468880612ca23484b4580a3035e09dc834875d05860894008969120ad028eb288d212d1609d4688807f0146342c0e681cf03a2342468c8d2525f25a3e2378d22ad075944690968b04ea34440d787ab038e07140e48c731a12342c9228d1900fe09dc161968320ad5a2e06c80dd2d1520a64148d1d2d1e5a76b368c72ad1f5a3c13a82211a215a3e4148d1d2d1e5a5e68d83611a4d5a3eb4182751a2201840d790bd0e0e088c39787fb00fe002c6858137039a342298ec073000e0d3a414d6511a420f644148d09039a342c03f81af04ea344403081c71a1a03740e98d1904ee02ac3f7906920c6075469280c501863f143248d2308da49e41a992810db6161c3228d289053348cb288d2107b209d46888471105234343d581c5039231cc6858d1901b22152414c4712ca234841ec82751a2201840d78c0501ba14dc0aa931d0e721ccc3d687c50fbe0d349408405267a12bc259800f0c02139c834826b10515946b478d26a63b055413a8d112ca24c74b4b568fad1e0dc4639569b818642dab47c2751a22349c06182332d1d5a662b085eb0b6d5a5e1618d18ad2b4bec68f569381b6035cb45cd0d0f5631ca98ec1af03a6073c0eb8d09248a4c74692568187ca5a0213ac0b1018609d4684968b044e0074b37d65920a109d605880c3044e007413a814b20a25a0c6394275ad1659b4061822d2cde3474b458fb91a2602040d78d2907ce09d469387ab1a1a0dc46918d2108e20374b21569182aa348ab47d0b71a295a361f38d28ad1731cc05880c3044e07fc687823505323452b42c0b10186052cb418c7320a20074b4282271a215a16691968318e61eac68681551a12073468582772d0a349ab44c46d2afa1404b43c7ef0f515a160af8c7306de346c1b483711a3a348406e86fcad07348c92a815f038e3432b40c47906a559fe2d28d26acfb348407982351a2959eeb2d8d08acf30fec1ae50e783a605220fdc0ef21d101161eb83010715005602282ff07b2018c3e090632af6453c1a78d0908d211b42c38d25252e0754689808103f6005407b8148a1670c0c1a747ab9a4e0da468e87ab1a52439c8598d14acef161c1428d1300be59848318d270b4a59d61a98d1cace70b640c752f9837e017c161800d20d241ec3ae801104490036005800d25f14b5e133827f0502344468c81fd0586089439a92d6ace303dc0c9566f8b3e349aa7cc10929f14b360798d2101620f5c1ec83db07ba) (ReplayFast.packedGroup 6 0x1eac639962505160b121a7c0611a1203dc1a7441f80c2342407b81bf069f04dc177c2ef24aa31ca177c7ab2d223432055c0611a12017caa980f7005e0bbc13f828104fa344468c8d13037e0204055834f20d1106639a92ce85df0184684955301ee008401380110192599c06580ef18e634340a981b3026e415c176c5a10006559a162c0611a1200b40e081b3037234946868d0b236a04342d58228857f210469485b10451042e13f85ae81571ccc3ae813d22524b3a038c7470f260b0c1764061803602ac05980611a520a0c68a828d00e23442083c16f20a101c6119966f18e5018615f80ab020e342c03f810b0212554c1628d1504fe0bbc0388d2700c2165c68e40619a2201841f3871b2d161bec690407185de02ac1628d1504fe344403081071a160a0468c827d1a260b6415f807f2aa63fd438d84191a3a16348b78d1718e603540388d0d02da24aa20cc0ab058a345413f8d1100c20afc0838d0b00fe554c1778ff50e360d3eb45923c85df041c68580ab058a34541408d1904fa344c16c827f1a2207f415f80c72aa603dc017906d0e8209040c785d70bb612dc1d48d1e858b0b14688802d0212042c693822b0b465702162c23300de31ccb368d1c857f02ac06381071a16008401381b10376343468c87ab24e60a2c63996251a2902ae013802100220b1406480cb057e34642d78d1100c2041c685807f2aa6349c0558d1d06c20d941b48d1b1a4231cc691803d0466345493990391a1a06c4833913b0e0e34943fd86e9224102ae15f8d190b5e344405584731a5102ae2d78d11058a349c15f8d19021604242ca80ab1a260bbc32286470cb2195c2f58d151a42347c1198c730f5642bc68642ef8212042c01694af048d02ae01781070212042c16280270042004406485af1a22349c2ca841f01960afc68c80611a1601fcaa980f7069e1a2c20c86e91a4a06f4055872320a61fbc3da82ef1a3e179c93e441980220bea1a7c6e705f50bbe0de8c03180a0c0c25d92d9071a0e240c682db0bae17742ec84eb29fa1b6c23b8502858b0afc68c85af1a2201840838d0b00fe554c07b8c03180a0f5417782c51a26123468e84731a520ff41fb8d251a3e06f425d8303015641a4391905320c61ed496c818d069e55d41c6838905b616242c7841888e701bc239448d8b5e344417782c51a260f5415f8d1900c2041c685807f2aa60fe41f983fb1a4a347c69481bd09761c8c3da8857286631cc1198473a2d2345220cc4730bb2435a177c2bf1a3216bc688968b0b66348469483ed1a3a01bc68a91af1a4d0b168d283d5016a16bc6888061020e342c03f95530e421c8c3f887b5058a34a417783f31a3a16340378d150832175c213d0b90c3d10660168246869f0f541a742ef820e342c03f955307aa16bc68880610e461ed4162802d048e347c69483d500fe554c03087230f6a41a483185d705de12ec69283f91a3a163485942ef87aa0e3418183012d2e3472162c3d5005a0fec1fe83f71a3a349468f84bb060649da15fc5af1a2201840838d0b00fe554c07b802d037610642d987a720a60afc1ea83fb07fa0fdc3918d1d1a4a347c3da84bb25b20c0c16c876d07190afe20c810b02120afc2ca8d26857f009c010801101921e9c82984190b66041c68581bb0b5e3444085810901ee00bc016841f091a0afc68f9143048e1d8468984b72ce50afe0178419091a4c7468e85b3020e342c03f9553037616bc68880610212042c01380210022032420f87230f6a1e9c3c8905301ee00b46018303084e091c3238d130db61b940fe82d905de1a2c3b5818f058a0afc2a685fd0979109e03080110bae0e3425b933f0d1617a4213533f8dca122c296448d883216cc0838d0b00fe554c0dd85af1a22018401781090216009c01080110192107c39187b50f4e414c07b802d1a4a4cfc68f84bb25b20b6468982470bd2175c345838d060634742469678a67f342c8a1927d89a20ea28a1c0610bae17ac213d4d51a25107e20f8d2507ca0f8468e8d1f2cf249f499f441f80224c7468e83d91a42107c1ef8d1e883f450c20f842728ba4b24313868b091614aa98ec4892cf11e9e20c85b3020e342c0dd85af1a22018403f810b0212554c05587a71a4a4c741ec83d71a3a347c24485a72b514c7620c81071a1606ec03f95530b5e344403085b30156009c010801107aa03243d38d251a42438c07692839a2a49e61198c72a287190432285e70dca1a2a3d3c3db07ca48f468e45b38042009c00880cb2d1603241f88d208833041c68585af1a22008401380111a521064065968b019234841f683ef07d634746928d1f097655dc2d9476d8bae091c68945b3a5065a1c3d344199a52041c68581bb0b5e3444030807f2aa61db47fa80ab20d21fbc83185b308d210649408d1c883311a40838d0b0376008401380110912349469186dd0f4e49e425b84bb1a42347c20c84968b67041c685807f2aa606ec2d78d1100c23fd439187b50e421fc48a18d250b66163468e8d272b520d9468f83611a4212ec98d8d1a8b671b74aa980112b42175c2d98146a2873fd401791831a3a345c2d78d110b1a01840838d0b00fe554c0dd90690e16418cada814b02de4c746394ff58212041c1f483e707c6349468e8d1f1fea56a23b6cd290b5e344403081070042009c00895b10d661abc0a385b30eda))))) (q (q (q (ReplayFast.packedGroup 6 0x346c3d580151a190bb61fb82832ccd0b1600680112cb2050a104c209057f0da468e420984120dbc68d420985fe0f64103968b1a2e018c006801102de050c234834d20c641a403f966283a706cc2388224831f0f6488f413da6a60fe468a813d06ba0824115413dad1600c417e83090622346c68f83d7252e53bc6898d290c9a592a085d1a11a4902ae01d90671a1a08d40778d1480df4d4403740a38ab6160a04dc1b503cd01c60db927a80c303cc842402798e6009c03091891a29009e0388011004e0a0c87140718116347c69383df06ca3472030c0692c49009e6398d15046623ac6884021a6ae1bda006c02f014634740388d0b021a043c00683d507ce0f941ef83d91a52349468f8d2109960ea41d085e70d161b9420a9330801b074c694810b1a2200346928021004e018468687ab2a6a4a0a030c13d03a634a40c7800d1a4a026c05580611a12554c07b81b30589074e0068d25027a026c05580711a16028c68e80611a12554c07b801b0042009c00881d31a2a43ac69082bf1a1a06cc92b8c732cce03ac1fa90511a3e052c041871c857f04f40068d250042074c68a80272a1e49b20e9c0a31a3a042c037c06f1a2104f6055810b1a22028c68e80611a12554c09e82ed1a52163497c8d190502429a09ec0c70156042c688800d1a4a028c68e80611a1203dc04e968b2d26348468a82bf050609f409e8d291a261cdc2c681d285db02ac0858d1100c23424aa980f7051e0a2468c8d13037e0b0c86f410b814634740308d092cb60d542c380611a12017c2d7827f1a2a5a4caa982851a2602041458d19037e41a483180a32ce902ae0518d1d00c259ea04dc021004e0044065968b01920fbc690400d805a003468890551a320034688810b1a2a5a4c0308d090382028c68e8479005a08acb3b8226801b0184684800d0586026c68c400d815634540518d1d05da34a42c6841900c234240e084792aa603dc20f800d20f5026e04d8d0d015634540518d1d05da34a42c6841909da01c468580611a12554c07b8021004e004468b82a105f2344c9598081069e032cb4580d501923484639841326810d3e0e0847929421c7204dc0ab1a2a028c68e82ed1a52163420c80611a1211e4aa98011069e026c97c8472869f02ac68a80a31a3a0bb4694858d083201846848011091a0d3a20cc0a31a3a018468480f704fa0a046898d190586106489b434f814634740558d1500c234240e084792aa603dc008918f0e390bb60558d1500c234240e080a31a3a11e4aa980f700220a0c2d9818f08ee41ea0c7c02d0102020cb4a8d128157018468481c10146347423c955301ee5a4c1198c730f5634340c78d2901560b16b48871c815700b4055418f814601bc68e40ab8102020c6898d1f05124bea038c07105da34a40558d1100c234240dc807f01463474aa980f70042009c00882830b66063c064966701de03cc6398d0d1a42054c1ec8c7520ae0b14692418f85da34a40308d09037201fc0518d1d00be554c1ea83f707fa1c8c68f8d250f5a0c0c23c834c80e334540308d09015634440c782c31a3201c4177418f9a2a01c40558d11014634740c78d19069e438493c434f9a2a5a4c1a7418f80e25a4c0558d1100c234240518d1d031e596c42a418f81463474010802700220f541ec80c91a4203b493c4071ad260bb469480ab1a2201840c295291a1206e40518d1d01ee00bc00880c7051e0a2468c8d1305860b64038834f031e0f941ef84b71a4a347c1d4863b2b0a14b2176c0ab1a22028c68e90a705da028c68e80ab1a2216340308d0904fa344cb2d92d685db028c68e80ab1a2216340308d0900220bb4246c41f08ef0b0c239c2f11a310bb60308d090156344417682c305de3462176c0a305da347220fc0a31a3a018468480f70042009c00880cb2d16032469083ef07d634944288d1e815702ac1aac02d045502ae01690550b0e346469385990b3e02aa176c3e705d90d3e0518d1d05db0184684807f037203dcaa9965b20f502ae0518d1d1a520f9c0308d09037201fc02f955301ee00bc016801102163454b4982271f721c6c3908723018e344c3a087f10f5a0b640c784b70bde0ea468f83030bb64b641aa86231a4a11a48c940a380c2342405180ab1a220b0c68c966d18e6004417682f085df004417842ed850248e2055d67f01550b16161912f1a310afe0308d090042009c00882be815702ac91e42bfa2ae03cc68c90d105863442055c0ab00c23424010802707fe5a2c1628d252cda31cc92a82bf014e06cc0df81b91a1a346468592731a2a349c1b08d1b217a1c3c3e282ed080e0eac9688de685db192432691411a510afe01780ab06ba0184b368c7324aa5a2c2348d0901ee04e42d0870d057d0b16b4580611a1207041ed969d005e02ac1ae846900c23424aa980f7058a04e4176871c858b018416240ab80c23424aa980f707aa0fe41f983ed1a4a347c69081c101065a2c055871d058b0bbc68440ab80c234241fc968f1a49028e0308d092aa603dc05183d507f20fcc1f68d251a3e34840e080832d165a3c83d40a380c20b142d0870d2cda31cc0518d110156345492a9693057f42f4b4b40ab805a0044055827f057d028eb368c73058a168438682330146345405080aa81470184693836124aa028a162c0611a12107c68c834f014e06cc0558d0d1a2a) (ReplayFast.packedGroup 6 0x4cac23984ab095a2dba246c08b07ea49aa242c4ef251d11ce9958473174d11de20a83d288e74cac2548b74884f13bc5da441f973613cc5dd4419977a52445e943d187a226044af849b12dd101e0e8948087ab33a41ea8d8d02ba32621eac15702a232121e8c3d1293a255a1e8c4a712a506b66048c0b03590d5697f8df8869f10dcaf342ef8c124f32162c609011e13ac9e742bf8bee5112147c33908c61a1490042858c1655aa13fc729023909d68e2958884e30b9c1518135094a4ab2135c23f2b99097641582e7030a47ac42d4247885a0c7427384548483075c2954221873217ca103c0930166039c7fe824683fb2f0427484e5171504f6a249447171504de1e5907507a1042e3678691298d02ae301860d0aa60972054c3db03861fea037c28f24e1009e08090308043036c10340159222250c1738926802303748c0400d8c7a19141fb85f28017002c0068d1104d609e468a8d291a4e196414d400d801602a40108d1904da02ac68a400b8216002c0138d1d001a342403780b501660054639801101e603bc4208d211a1a34a41ed83d7026e054c6928d1f1a220c448978d190586349c2ce865906ba3f0c691817b22f614dc48d410b8016042c0fe8d10821701bc00a8c730216343cb3e8137804e34741ed83dd1a4a34a42d8813c804f00541ec83e707ca348469480271a49042e0ff806f016608a469392e30b3e5a3468e400b8016008603780b305dd002e0068d0900de032c00a8c7300ba34640df80211a2a03bc686815302163444161800a8217008468a8d190157005463990371a1e00ec037800d1a1203bc686815301e634840df80cb00ba3ee468996610e161bf2010c01518e60084b12400b8462343c693800b0ff6415c3839176801701bc0068d090196005463980810016344c09b93390b42346c38690bc801b01bc00a8c7304ea03bc686800d02be348a01ac5350a01003613a8241001a34449a986b304fd0036037827501de3434120800d1a3a122469281b701e634841ed8d230a6e005463993430156032c02e803506b2296c460821f0ff500d6037827501de34340798d210482003468e8d2309123494055846901960054639805d252a347c1108070801b02ac3d1806f04ea03bc68680f31a42090423480cb002a31cc00683d9250255d41a98d291a3e161c69395df1a2609c438c81b7006a042a13fc0ab0f4601bc13a824108d202cc9a9858725b6121468e92cd06a502ae691806f002a31cc13a827f1a221c1c05590371a1d09fe383806f04ea03bc68680f31a42090423480cb002a31cc1188d271a1e345c691815f217a346c99c8d1306c209c468e83d9006a1c6213ac01518e63454b128d15004301bc059802084830034008814883fb07f468a419b8942129c567406f833601bc68881fd802a49e2037c01518e6066c0fe8267050a344c11a8d0f03fe01bc6908081017201a40068d271a2e0afc68e827f04ea168c12042bf8b4a0b1409e8d2484ff0054037834906e901be0fe828d1a52066c00a8c73046a343c6938d1706ca0dac68e8d1b213a01ba13ac01518e608d49a88d0e84830aac8c841fd8336008600a802118e5066e68a8d2704fe066c68885a526a5066e1a78d211a2a09fc035801107aa066c1ee83d71a52347c141808b0191066e68a8d2703364584694419b9a2a09d415f8d1304e20d3c690968b002a31cc02e819b010241a43ae92cf0e461fcc1ea827f00d6003400881fd1a3e022c06482811a320b0c684814908d21224691965f1a4907f668a8275057e344c138834f1a425a2c00a8c7300ba066c04090690eba4b3c390876f0e461e540fe83550bb60a04311824105ce34620cdcd17033634521eac2bf1a2609c400a8c731a2e0d3c690968b1a2a09fc13a805d018e0f541fc83f307f6349468f8d2906aa00d40e08d0886ab176c04087230f2a109a15fc2bf1a290d3e1a78d1484ff09fc1a7d26f1a4d09fea878d1d04ea349c00a8c7300223484b4583d9069e347c86590630f8209fc689808921a234441aa8649080e497499c82311a1d09fe1a78d1f1a3a3484a878d2700221064688827f25324b0a20cc275002a31cc13890211a2e066e8a5819a86ab004498090d2869f543c008808b21a2344400a8c731a2e08c415a8d0e857f09f414c42759a4e458469482bf1a22163468e82bf1a22349c8b08d2904f20044035836506c2348468d834f21a609d46898d2501020b1213ac01100d6434c689801518e600f4690968b1a460afc688858707ba0d5404595a901921224140925504ea01ca1aacd2107ba5a2c00a8c730022347c6f38fc50602176c2978537071634343d981f50e16052c85e434f87f20fcc6928d1f01060b161b08d1b1a460054639924522750afe2c3801104fe543c9614015802a349a104c04d20a1081e1379068802b0afc00a8d15040e0dc4690968b0f5634341048d091a46074e1ec81b302aa11c40e9800f2c85074e0aa81d2802b1eac686966b058a005469442c586e234843d58d0d002259b41768d1d215e347a00ac36f1a360dc469087ab1a1a0da468e8015215e34949798d1e84134a3416287ab1a1a00340088209036e06c46928d0b091234748578fa11a3d082616282091a2a0dbc1aa834f1a4a122497943558f563434b348d1e869f082468a87ab1a1a59ac00882ed1a520da41048d1506de)) (q (ReplayFast.packedGroup 6 0x557292dc4470221495e044935aa19301fc864525588de40da927c3d701ba01c48875245a8262f6a91fc5d326053dc602683469ebb3dc47ae8f0285ef061491f82f70d0a567417942f7830a0bdc1439610a4874f0c27484e713a548fe07481c903e50bde07481c903e603a40e48065247a03246a382f6a47b0e7491e4923a47e490c491849d122d490e24f84ab14a148fe48a8a39094a2912727ce4f001548f628384d2a47712241ba5047807e068c06790469fd73fac81b4bf5810209a48344bf397e62fd286acc7721aa55d291cc41b0cce0f3c072921a88b7139c18e845b0b5d38be236846f1c5d486e1e7932d07954816303860916c147c621091f919d2150a879c60521e546ce1cc91b2a3d7579c34291f0a3cb0dc41e951e38bfe43ca80ac1dd095240528eec68f0bfe21028ecc16d03e1473e347948aa36b07440cb51af885e0624368810b23c614cc39351a5943a181450951a1880219528cdc62527c5465619a916aa3271714977518f87ee0e82425c6b10a1e1bbca9b884aa317321c0ab8d8e98f3055463c5189863a2aba8c2c23d29fd46064d184df14f113062748189085e13028bbd1770eb1130626082dea2fb01ac1bd5179892e540c24a516fa2de268a892d23b224945de3999036a2df270417389929b6336c40f68544a2d30764a92515789ca21028a6c6d1271927fe27184eb13fd452e356843f25fa14149635143971249d26d9cdb32a9e380a89ed41509d213844da513b8a0a474a89cc43f0a2e4d1c35892c6a26f1bbc0e78794a25f374c74f814d1c4509de13b82731dd140868108b02a2531a0c24a5123a592133a890c1cf234d447eb2b8b12a20b1a0c3449540a1d7042487350e3a66646742a450e1abb659e42f64bd585ce207a529c69b0d2a294a095cb7917a90496092812b006541160d8904480df03c403750df89b658da4c0c1b1130105a607f816883a703740e950d781ba4cf22e0c69f27d116d62e085b499b7170466d4395872a587a868c0812bc531de1ef8c76808b0eb40224501884614023d9c0650f65432e1ec914e85db022c17650bd81e64652779c5611de542e6066917ca167059cad750b182a255fa857c46d2af9429e0ce9178975f1adc5d7451f8d62147a84ec4372bb111362fc844ca1271a448e7482f8d2220ba842c5f927f939663028e58877b13941de43bf8c0a0efa827c05f209d3ed63668fb4a0f71814a3c4cbb82a232ea5d7c695175d41d627191dca0db4c4ca8250558a623d1a829c0e32371101e2658406a04701548115045819e58a281bc1b92b9140ae14485eb049940a620a833507950a2e145822c886b153c24e8434a04324f40ee89ba977b138c18e84a724091fde25687f720551156215868528ea115237ac54f177a4e742d745578a9e155c37a47b986361ee276ac6a51da93fd62e796009f8b13cc17390349f871a5c30390949d0704d47414d13a1264c3228dc51b230910d66898888823710b434c84a709c21ae4a08883d107621143e487d10ff258e4444847d086a14e402181b3029a046c06e872922093e0e1be912d06f53a0e17382a32ac939e63058e008bb718042ed4df98d3a36763089385270d36361518d9e9a531a448f14d27ab7245242304d258656117a691c4df03125192690d25b0d7512f634884bc9a3f153c5f3864e9a3b1a349b84d1ba43e4f2c8ec4d198a9e520a68bc603106901be1f8806e9a2b1294a5d4d13a73a15c2688c5cb1fad2fee21c940322712fe62a5836d02f52fce5fc8bf30c322fda5fcc60f0c222fc25facbf517f618345fc4777a336134a132c08f09d61ddc1324623852e188a687c6092c2d343619a92009a170e649b484470262015c02792b492e32ddc25589709a1317cc2f682890c8933a6b018666995f53ac7a44cad892a03fca6248638c224dd4431859099333a1470881531999321677482d91de931d6145822898e71a0490d4c0b8a9e16ba602c6d1054620c2601c517087e479a5f3c827101a520a3d0c04106461e840484bd38a9a19bc6ce85ee97834f5c32f4bbd8936091a5dac3d924ad2e9e0d981e29737056c89e4b6f82b644ca4c0c1592a4d255e21c839926d21192103c55b0442028c95a820100a2081a2cfc59f2b2d254e00e802d026124ae145915891d702cc8c5485587660ec47c1485181c6025a420c6d110351fc62e791c48f6703a495c47ab87ca14cc236834d2c1e12ba3d3c6af0ddd1e5689186ee81431e94384834d014201ca3c9c4970f220dd20b4d59b02d242c4aac81408f230fac1d0478b82b644f482291328edf03ec921476d87c2493a3b5c0c501621974214475d839248fc0f94747815a02dc0f94737847e0afa39ac8350cea15c22f0c5e10f160b72393d1e520511c8608094188e37038c38cc04f01291bf622384451f7d1bee31386b10dd91bde5bc8be68dcf00c4122824b05121c9a363c39922c9196625390948c8f191c32c8cb104623a0a32cc235045e32ba323ce7b195a08cc73c462b805a006c10e46238c06184494e93548bbb1b4484a4581a3b616022edc4010c9d176631386ec8b6718ac8a645b18ba2484436345af863a4ca21a0c34108c916ae33a8fb68b4b15642e294608b47044cab045998ce219b427491e28b2f0154025817e8b1f0d649744589856e47d2281c69b143114060f58548897b13a408b91e288e7) (q (ReplayFast.packedGroup 6 0x129c44484550a7222942768fc083ef21ec46b80bd119607d445f8065084245f42e788bb25c6234434b806b06ea0c6c930886c83eb172463d40c18b9e4d5445d40bd8522192405f80af053e07dc46882cf114a02f406088b5094201a40328d02818302f416788a503ee234405f8649015e0a7c148806900ca030444e849d1a05030643d88d7017a07dc46882cf114a1a6435d88430e02150c1ff841511321804327860b0dd61a046ce82d4817b02f414881f711a20b3c45286990d7620f43e4883b0fa221ec46b8509115a030444e87ff107e1a3415b81f48933137c42041f588ce47ec912831b117622642ff84dd0e690306218869900d6019c032849d09b64a9c444847d02260c6c1ba854102f632ec43940bd83ee0b3c14880c1017a22d429288d1114a1a6435d88450ff212849ac8899107a1f240338065244222740fa84e1085a4a9c2d19410859f07dc468829110f6235c03580650d62126445682cf0a1e22d426c8e29113a129c35e883d108a1f243fc93252aaa14e20fbc29110f6235c0fb8557114a143c1674557a21222fc05f8649015e0a7c034806700ca0b4c4418873026a088c70a8e0f1eb60ae47028c9485230a44468887b11ae155ca3888ba8aaf155c45f854f09da0a4446882cf114a21ec46b92b30c164d9417182d3110621cc09a9483044620422abc29111a221ec46b86a920590a46276887b11ae155c45f85bb118a0a4430592bc8b7701ac03485610c664e6a148c557117e16ec2e288bb09da154447785ff00d2019c03286991f6e348411a822f052211e464a45bb8aae22fc43d88d70d5e13b4324806b00d2019c0328ef30b724ba42dd860b117623e42a69311114a1a6467e8fb7046a34822abc4ed0aae182c43d88d7017e02f49384d9d88c205cc2a24c9f994e1a148f341f5914a02f429780af03ea21cc0338065113a327c918455789da23bc2768557094236722abc5870aae1a5c35d88430e0220f43e484ed1c0236766ce88b49c03192405f80c10c8213b42ed84ef113222b48f38439113a1384444831b1ffa0ffc301864e8aaf13b40358067092222946ce88b5094238022aac5550aad380603580671c95367634b86bb10861c049bc88990c0247243274d07893a222243dc87b1a0e22d436d80c1017a3674452852b09e607dc46891c109423c3c4414d9d8db601ac03382cf24fe13b473f8e792ac5341e43d8d071ff62292683ce3f10f6367446886490db6030405f806b00ce380468385870c221914725cf9908f2392a683c695117e39343058d069c9b01ac0338e4d1c9211e47cb4e4d917e1ae4421870100d601a403285c5117617fcb09864f07fe0dd418d9263045e334e11a8cd29a0f01ac03480650b72171445d85ff1c9a50a468382331e25393627686db017e02f403580670dba0be4720cf7d1c6538062348e3f10f6367446886950d7220ec5c4883d0f921b6c06080bd00d601a49c386df204e50c445f860b118a16e42b085c51176220c16a8f0f1c0214b444e8ca7048e22626cec6490db6030405f806b00ce442445f86451ff61a7430888a51f32392c23c8d9d1f4538fe43d86490db6030405f806b00ce3fec4528e3f11a2442472688bf0c8a11b42378e409c7f21ec7fd88a5094a21cc24e889d25b61a7c03580670d7620ec5c48e0109ea11b423788ad1c7e482490f817306d61522700c87b00d601a470093872862182c45f88c50ac216fc340953aa5b721ec7fd88a50db6030405e84ed0a5a3934468849d094a22744398f9b825a4822726c87b1ff6229432486db018202fc88488bf0c8a184434f806b00ce36747cd84711c9936762e88d9d11753fee0358067059e49fc2768e7911a243eca4a85d1117e37e445d4e799cf24e5445f4e7980d601a473c93a8911f10e4199846490f7232c44788a52926234434a92db116a21ec97783ff059e13b47fd84a7095a2274b158872a5df524c46892db0d2a1b6c06080bd00d6019c032917d06ea0b3c93f85cf0b920c6c2768529117622fc70093f5276e182c4628ca711314b6ea4988d100d60194210917d06ea173c2e4831b11764b0445f488f91964b6c44792e3884201942e9917c911f220c468842100ca45f42e488bf108e223a96dc883116a13cc0fb88d123820b9c44752d98d1e4e2296bc4e5212948662f685f305124a42882c28722093e4e19a857c9f2313a408b96388abf08ac0ffc55f03fe15fa6cbd2bb2432523269acd351b2d350e04393729a6b350c0d1819d1a6936066c08f9307623e42112d643001e0892968c1b3037e3aaa7d0c1011f41417e03f905ea59f131c1fa9502a49f14d492752cd8312525a963c3e706a54b0e4048592a56b1cc43cd832497231a3c3488b9094a71a645294f7f85ce2a0a239c2ff20c90f4623983d09efb3dfc23c846f1ef93dfe7bf84711f15419603183e720c94ab622887aaa53b065c088529988622b42193c45100860c9a712c46d1c494a56345928f888e1114019528d8dda14b24e2c9c313a627146a79092a5070c2c19a956b07454a061ee864d081141760b380ff20ba050a8cac5d1232949f62a581cb0a8549ee22e8fdca4f347e421094be80df1bbc2a2806f0a8549de06283a081eb07ac07a527185e21bc255cc6cb0da22ae25f1cb7317c62ecc24d8b969b47368c673526b8ba2563a4ffc9ff13a213945aa525d87ee) (ReplayFast.packedGroup 6 0x4cfe047933ea6e30c6c8fe535b89ba138c5dd51238cfe448a4f9c43d1dbd27469ad89d109ba27ca9adc4eb09be2d2a9acc50922421bba515c4eb09be28aa9abcb0d047e29f29a3c9ef09ba272a9a1cb0d04d629f29a0c4df16894cfe08b800aa67b13a427389d0a2e70a8c8b9533989d24f92808d0110322135299ac0ff2bdd448e342850922462312996d67923061baa995cfff265355ac8a2931d8c720e82081c10302614c5eb338f828b0b0ce42c253138da21b345405311867e15f28d5c51723552b263048ac8a61b0cd420a902922d63fc41b9429d818602c414e5301818e0d7297fc29b29c942d605980c7085135ae6b88546971b17f440d4b778c122aea59dc4a7093a2cea54bd50f21692a4e54984a1152d27a65c684a116ed066e0cd8ae3093a2b4a4edc9e913b5239e19a916b082e239c9c9821b07a6024c8378d6aa5f713bc5f052f9816a03140f952f3a55646b41be52ef885a1f3a4e6c4e713994bb62fd838727b94ba695c921aa5cf00c400f821ca5cb13ac5975245a48a2ee2971d33507ea4b6296dd291074217c296cc43926d14af626e89d8a57302c4a39445d88ba1a2a957c6250cbd4a9e21c868aa52b49c42324413882610940644ebf9d7e217a5b8cb711709111e8858376888b111422383a3233a134a938c12f24e125c629581d109a925864b8849d094a2582947c101033149ce36893fe92ff49cc5d284a512fd49ce25684a112d901be287806e84cb18241325271824e00ca76cc42d0979260e46d8ed91305142e2a585450a163b62936c4df2599498e27484db13dd4986a588500a4af0c0c8324ef39de6492e7dc95f8a41f11042b151f1820204c28edc14d2869367e1cf85ec8dff04d415182e70dfe367a8e4c2e717121e148e4881e8dff1df437f8787239313b416f8185266947060ce882a97a708f45e951bb9c6633d40a98eaca2e708fc8b9500789de401a0d6c08f03593e967d293549f974afc7e5902ea32314943ca517d842e4a8a40bc23f102d1f9e0c484310fcd45ce1c3843103124e8c262512989ca37ba46dc5152c7d12161c384848fcf1f9c46d44b9897246fa45fc5d9117e1baa87fd5d10dd943de3fe88132801260e4c180c8a1a739fc230406f80de1baa7d8c1891f61416e30588c49f97075ca1b82f09ebf02cc7e54f538d5e18cc3794d73838e051a6b8c0b5018a07b26b7cd731ae20ebc1d68d6e9ae33d441d98d709ae735cc7af83b11ea540fe0628640a05b039404b4017802e4b92813c01724ad350e00b8d42a047005c94a5011802e4a3a037c01700dd401600b9022824b005c0924ffb802e47c2674c01719d1160600b85808dfb005c37e448d802e12322b1c0170ac53f7e00b94fa8b67005c2d94fc1802e416a7dfc01723213ede00b901080c3005c0304faf802e476a7d4c0172a793e8e00b95349acb005c6b24f99802e53d27cbc017255d3df600b92b89eb7005c8694f59802e49b2794c01724953c9600b92729e27005c8dd4f0f802e3f7a76fc0171f7d032600b80c89db3005c7d74033802e00ca73fc0171f51091e123939d0b791b1e284959d29a2134a107c62707321b1c653820f0cfe39e614385d88f8f1f1c15186f89c9b189c84d86eb0d0219fc26882a12ad123be3138509118a23bc84d86812ad20a84ace4e4b8a9e1a8c81f406989ce0c74034866f0ce24014994465989c2196271fc2012ad138a63418687054a17647ff95688ec3486c3b080929c17106c8e9854b071e038c87b921b0ec3007c3b04e058ac23ca2700c8010cf215ca6cec83d27c1365e34d8dee917f22fc143820f19fa570a45fd165117e55a2689c3871b2d341e33f85d89a0700b4a3f4cfd8d02540c9679172990718ec1224c7b863a4b625dec0992556013c23248f981324aac02880a291df1424342867f099e179c46248d78d16234600b90fe9197005c2848d4700de231628486ea917f159c9dd48bb8c664af245ac5090a8922b63da838c865f0cbc22f414381fe050a452d4f90285227617f8322913319b433b92a6910710b4694487b9eb23bfc2c68f6a90e71a24894467b89de348a172c2230cf5087e151821f05ca0b22408cdbf190608c46dc4703992a08bc64946bd8c8e572c0af81551c1608bc64a45bb8462383a2d1d3170d81155e1ec834c88ab12dc0c642cf8d1211920fbc1351bfd07d62ea8ec2817f1b3ca9f40bd9efa38d2057c4a11a2501ae04e807280d318145de4067893a1c0c2748d0680cb06dc0f1402388e23bfa00bc017117e008c4688697017a232c05f80af053e019c03580690c060a5c7928eeb0b1a3482011c023017e02f4057829f002e22fc46580670ba2220c45d822325da084c9178fcd11ad005e00b8023817a019c05f80af00d2019414f94e4802f02f405f80af002e008c2e2829f043a019c0348065198102f605e88bf00d217240338065241e539205ec06700d601a405e81f703ea3b6475e858d1dbd07d60fa85cf042e22ea148c4210cc907de00b802303ea173c10e41f580ce02f403580691eb903062a79458817b220c03380af00d24a6c11185cf22c24b9c9764067817a232c0fb806711a2558c804406790f6235c05e88cb03ea22fc9f0883d0ffe030443d88d7017a232c0fa88bf03ee22d49f088450ff220f43e4806b00ce01948be837907fe105c18d8899276e138c45d8339113a)))) (q (q (ReplayFast.packedGroup 6 0x1ae41609313137620fc35b82d50d1a2c0c2728d170b0a2c72165c2c113761a6c35c883d0f921ffc586939d10da085c2b9831b0cf20b2c8c38ad909d23662165c2c1161a085c34d86b9107a1ffc9ce85730cf24d5458a8a81054620ec3e8877b29862ba4165847d04e20b8c27687a71641069e4dd9021160613940d342c185821b342fe88c5143a4e344c993cd09d6137c50991ab143123162fe8da682c70f6c0b142c19aee0b0434d86b910861c04407883f0d9a1a34481893f0bfa5214aa382971a2e4b5c49d89430ca2137c357860b118a24d2160ca030bee4a6c6bb869b0d72210c407883d0d6e0b5414d82c12c324f04a4293931ad6516456b42c18d6e0b541604f2d8d5e416a160c69b0d72210c40783392c663da499e845f1a2a1714713842b05822b9a6b5c9b9052e17147964a039aee4a6c34d86cd0bfa280c35b82d52c664cf46b5497d92fa10044a65357852e3cb294dcd7728ca4a6c34d86cd136e2b5458784e90bee37ba94dd4651aee1a6c35c8843101e4a6c587948516154d0e4d1962114e54a6e49c86b705aa4f9468a8ae4970b2cbc2008b84a35747ac19f82bb2405431e8c391c7069e4aac8d5808f1ae935de35b82d5218e173c7b445858b9e1614aa1940104364d4404c929b2c7a35da8abc3311f31431e34d94650d7220f43c390c705bb26dc53e935726860a8c16e82e116260b8c0c2818915e6567428486810ddd431ea32869b0d7220f434689b7273a2bfc8ab8a7c82c7058c06c90c6a8cb1a6c35c883d0ffe57c2a30d4e9144d516608b84e911323682801d0032755515e9898dee96731a0c59c53a38bfa37ba8dfd39d1b4226da8d5d3a3159912e640a8787174629d411f9273237e12e41bf91aaa5af4b5c49b54538bf628ca9c7c6cd270a2e32160c69b0aa618349c782c10b21151e0a395b5038e151a515d21f1231266620a845f07960c5c2a149959456265405f8998a8931b344d88ae527fe588426f8abd24422b824efc9df138d4d9e11e8262a5034d9c57f4249819a09221a0c689068101be358806e80d3129c03440df81be4a022d5c66d0b5500d61ed8034a2a303748a8508581ba42125dac0d517694d663419358a88f1714a2b45858b9e1612a22c1cf032d50e620d83d2a4f71444b20430d861a49eaa1bc2811f912e463468b90a86b10eca5147358d1e1cd2393c6d10e4d19a61eb964a85df13ac17745998cd21662872c05f2a0d092602082488da700e487245ab8da616aa3b7c15d0edd50ce06d9664802306dc0084035836e00d28a8c3d922a142160db95e49cb3139c84249db89ce39621dec6090779275e4ed84a70942275aa18c14f00294b8e96c83a3018a47bc97153598d124d64ace5425861e015c1a3541d8c0e447a84ec33b08bd158e21b91f5213a049c2b15419938213ac56652bd884247e495e85431ae243d25c3d4dd15bd280e49f8adb2b2626f24f0cb8709ca27824fbc9f709b2137c5014a3b89be37ba4f7c4d909ca27ba4cbc99709d2136c4cc49979476137c4cb53bf8d12528c1a053a9933a137c52a51378872142489b959ca72b26dc26f8af286830a9493883411f314d8e2a583d089730a8c11f82e109722b4294cc4e913612d2694c8ace93e314249209532939f2d244f884dd139d2d2626f84eb1691434e9c68def0d321a6ca1c84ad122d2d4ea0e939509d62d4a19dc33b065649c486953478d1a20d46f788010cde1a6434d8571149542d622f90b508cd47f61ac86b3086e32b48fe50b5887649c2321d0b50c85345699e8d1497434d8c5d053418c1e17028d1c3492aad163e2c7945328ad35ae49f8d1515d5346e28291a31a3635ac1d1533d828a566421e8460a57b487c9108439277e57b419583a29a4710c427a8d229cc700bc1d14a43948612ac4904227851a07fc11345a5843616926a2d34709d64d025d1d3a915bd28f65d184a7095a245251cca391a8a28f251cc4a7094228e2599ca5d094e290a36acd4f0daa13ac26f8b2a93bf13644e449cd93be398c4e649c5938a278427389ce938b13a42758b328dab1b546a792bd1389278e99e89e2a48b28bc275899c949f293c2528920a2331a6434d8a4e93c72cd427589e28c870fc43214d2586660f4a092c4611a4a04925cccb992489394629091189a971a6c34b8a629a8b127452449e993d2129ca534d379a9634dc6a28e50a787154c1c388168ce319c484a52e5a7864b929edca4d212919c6338869b0d2e5134a0c8a3096e34f6c5b854198f9e298a526c69714992e8e48d84ab1479107e20f84f11745505634382a5054e504e7cb9200a8232b5c255893aa5cb4b944ee49df9cc6277aa00c41722a60ccc8788a5b87a656a4a124a4194b6129c5204fb1885e3ec29fec43f244e133c8d493b309214fa619d832b1f314f963598359086e32b48fa4441805e1104a624b398d12535a4f3ca61094e291a4cdc99b09ca13ac51649d59672279c27389d4967313a42758b38a7834f0427484e713594f7648a84e912014f364c984e914294ce699c8a3d09ca265a9e1c4e909ce272a532c5fd0c0e29929d4ca7504d62b629d1ca7304d62b1a9cec6070bfa2c329cdc0550065266e4ca84e313354e56a0e89fca7130c745665385a70a28a42758996a70b13a427389948b1f1acc2c75373958613ac4db52f3a69a4bca40bc2a3102d293634c869b1499) (ReplayFast.packedGroup 6 0xb7c437850310961134366939314da4e8a281c06f0a06196416f886f0d9a1a3441b8def1a3a206451386930cde430c465860b1142177a281c2df10de0b740378503270a44ec4cb450382c60b7c226886f05ba01bc34687d10ec24e3c3fb883d0bfa1b3434686bb1a3a29b42818a37134250341c3831b05dd22865098387143121be22682df05ba01bc43781a7270921be36685fd12d637ba16ec2dd089919662fb9452889b01bc0b1844d0cb222840b1806f05be113432c886f1096230c34a93f29187291c27489a090df058c037844d0cb221bc450ca3f09d22672437c16300de0b7c226865910de294c9f9486f932e4e14422c50926f1196636b868d1f3604b4233831b27524aec4009225132910768448093083a152a2fdc28d0dd916d650984eb1325113616f806f089a212c4228a6714ca3472226c44d0d9a01bc4228a4b147e2994849444d82c604b4233831b2c561b340378a65268d0b7e226806f02c60b7c39d9338889b0b7c03786cd02c611343a588c32726290434b93a2889b01bc36685b514ca11349c645b590de0b7e037899b05be1b3403788a1118619642fd806f0d1a20dc3808a391bde347434b89e7148216d4a238b330c16176c50d48c38d9a17f49c648a185be1b340b1812d0bfa37bc8ff896a85bf01bc4cd82de8cb328a42538a2c859f0b3c15e42df80de0b7c366938d0cb211362268845842e51ea32cc06f0d9a0b7c6f7869902c604b450e8a1726e2473a226d3f1147d0b7e2fc85fb145d01be0b18845089a1d2c16f806f15b213a44dd444d85be01bc0b189c51f36273a16fc8a100de1a6c34686bb107e0b7c58e93131a2d0b7e0b1884505be1d8422642df908a01bc0b182df16a61d2c4f084e109d227f216fc8a100de058c46488450d362c0c98982df15b21964301911316390b7e09682de91431a6ca73945690ff085c94f484580de2c349ce88450d36058c39d8ad9137613a4a2b486f8e76058a422c06f158e1a6c4228ad909ce0c7439ac6bb107a20fc3ff8734908b01bc563869b02c63e6ca1d87a71bdd02fe19c931480df02fc36681632c5617f442286cd0d3637bc35d883d0f0e21bc274887f134601bc13589c090df22840378ba2908b1a6c42244b989d212e2422d13d1bdd1d868f6841b2276474c0f58761071d163e2e2858e8fef14149fe47d18a1e1f4421096408fa31ac428787948f4f13ac26e89b28e9704b48f9473b825a489236ac6d70da919e615086f08b0b0cfc29fc2190436005a256cbb909be27e212ecb2d09422ca20d3d393066a40a420a84772b52420c1ba418786d6150a05fc69b030e097425680bf0d9a1aec41e8843101e17f40d3853f1b4217f43668adb1bde551c14b84df15be34847968ad08a7f17f436689af137a551c14b89c124b21abc1ff89f11bde12e626d89b2834f069c2fe86cd1b4212e205fc1631f3604b42fe8467067e1a3435d883d107e4d0c05f84992c422afa25ccadb290a2b5a05fc9ad017e26ca256c163030e0974226c4210b9e445485690492a3e543cb33829920163e0c280850b19b652c212ed4a515ca097456a869b093a1ae441e86cd237d0d3ea5c8b4884bb058c09684671f361a6c18d86cd27ea4e5412e42df867e47aca1a89f308c909769ce8dee830f061c89e825c830f061c16ed62f02c5061e366869b02c61a3435d883d030e44f45c641878d7620f43f186cd025a3e6c9128af1030e17e46f741a7937a52144dc418795862bfc5728e6d15e5058e0c3893d030e058c2558ad9034e061c8a993e5230e2b1c58a963306364edc58641a782c61294574818782c61adc0c381a705be248c51e834f123a4f742268a3d0d6e248c2fb85fb14860b74489444d90de34740378924869f069c0c3816305be245451e86b7124621bc037844d12490b7e0c381a70d9a0b7c256834f122617ec48084eb1bde1a5c48f833923f912b616f8187034e1b340b189170d320ce490f845f12321a14aa88a4f0bee28ec48042df830e069c48e84ad12020b7c34b8695123e24948e3891b09ca47f418d91ce895b061c0d3891d122e1a6448082df8bf21b349fa8def0636137c51541a7830e058c25581a714290b762e7913b2619069e0b184a5030e069cb198a16834f058c25684a5030e285c50d8a1d230e471c8a993e506360cac50994611a36344c50c4187834e240c0c3893109d209762fe869b0d9a37ba0d3c163095a12ac0c3869b0d9a1adca648ad3114217f435d8def034e20f49e08ad5102a01bc814939315be0dfc9ec9410834f1a6c35d84b91079061e0c381a70d361aec41e883f0d9a1a3419c921f0bfa365c22f91fb020a10ec12e963505973b7c8f542c18666266212ec25d2c42137c4a3425d921202fc48241a7830e529449c4187830e058c25286cd2c661a6c346833908be487c3428ae124022bac35d883f1362137c68b418782c612b4252869b0d1a1aec41e87ff0f0e061ca24918706364aec16e418795c6454c56096211369058e1608a21058224f4160869b0d7221143fc873b10761dec41e87c90f0e20fc4dd93131502087c1658ad909d2045c7c890df08ae2ba457b842b02c64bf40c2825d05be52d459041639376045c27488c711861d2c34690211606069c68b8d0f0fee14fc0c3816285970b2c16089bb0d361ae441e87870d6e0b542c290c71a2a2ba22c2c2cb0d36)) (q (ReplayFast.packedGroup 6 0x57145684b998b6617ba53bd6792b5229da20fcaa90cb22ebc84a8b631f56107c7e18b9896c7181c5b14d7f938a02244688d9f00652e563138b95117e199433f95172ad1103e313841b081e35f4ab4867f0bb257cc3754d7d9fee3ffc061852521352e5645f879117292b1e56392709907152c2a1837507f243d2285c0c903d2142a5eccaef093a2b7a5d5c8d117421a2c0188fdc9743234401992d50bda320c2f94699a542255484a86990d2e2eaa518c66f12ed16462a785908ae31a346cb88351bde20043378697289a15c418e8a3094f34d6445a88cb057a29a6340919f2b39298e0378a7918064fdc4bf8a631742181c53484a70c062e3a549c60715252e8652093f71bdd298e5318957212929e65268a7903362ab635c883d0d1a44f454fc95710352a4e3018aac94f31b446298a73952612742538a9e94831a5c34d8a4080d31adc1e8806894d3180c5ec47f78fee35f44ab939514d125fe36786d114f10ef653d83bd14e51fde5d0897f0bfe2bc43fb86cf21a535f63038af11afa434c3678a789afb293434686d12742288c57c8b1715d60a8c218854f25ed35de3688670917f189c45f4a69a29a29f2034d3c714ca19c43688a7d0da229ec53a806914e5298e34b869b14c619b434b869b274229a24abc6030c0e2c3a2f0c06f2caa2c6458f8a25164e17845424925a2de01bc68e8a4325822494538831b12ad1bfe37f89ea9ad74694ae68a7d0c0a29ca69bd653161134ae312856127692cce1798b3314da181c694d4071bdd34960378b1096c718245b14d1b8c122d12255c941095626fa687c4171a4923f60378b1f144a343c30786a111f9345e7da8b1e993f2c9c64f868f1621327eb2a86f715722c6440d885f26ea2c8a4f1ca870546289a4e6d30b05ea13b43058c9f139a18444f14d15863a4e7c2d748c5a54623125c6d2431719344e24f8ed89a1f01bc58f8a2504d62a12647cc8f02be055464d4c8f996a055c6fd44a5acaa00542528a16976f45bc5c38a1700ce59522d4c5611f7216a42f74a71a2de137c57e8a1905ce4602521d54b177126465db8991026a29c24feca4313fa323a66dc1591bb933567df82bc99a71894a7f95170cc132060e38d2698ff108c2a54c2586d6152a609d27d03da152a5f6c12f16592e8e88f941d124a2e8a0b1c163002902e62b480b897cf53cc9bf4345868a455a5f2d1c914e52ee650982e714e52d0ea9092e88173234405c8089138902ee18a80bb28f91b9e5a18bb917d90e5e2b386e7072d2b0605980b50c8902e631e88d10bd202e45604a778ace25ba50bcaef142e0b9c53b4bc38d96517a5d8c60717612e5e5c58b9708022cda5dcc5ff0c0a2da25d8c609165d24968b784e9170d16664928b8309be279225cc4b90b312e8eb2a95d7253e36725cac67f12dd2e365ca8b6725de2ec25bcc6cb0da2304c4d5808f152128e66cb8a3884b73b8c12d8d7c96bf028c6b2921896a704ac2918c5b1ce6377c6bf81a113d6282c9d389f49693313484a4b478d1e1a444ac44ab83ba2c1a0b1d655170e12ac8b7911f2caa2e1c30384e9022e058a5a1c6010bfe2d82599c1f10d96569461241639132058a596ce7f21392ca60aa8e22931f02cc049498989ca2d0a4bbc68f275d25bea7b85ec8fcf263c487896f12ee24b44c487e712a12c0e4f28a9b166e2e0c4a3808f031234aa571d3fb1a512b4631c86f0958f0e7c96c4aa58d6218e49d84aa38d9e1b445534a05940a261a4aac6cf0da22a8a47bc6cf0da22a92470c8e111d223dc24d88f0801b0914006490992aa13a426d89089583159c4e280bb0c890e5e1cb85f28bc30a8c11f86190bc1299e3c8849706e5299630186070c122d7a37bc6030c0e2fb2095cb790dee04ac2778bb6930f180c3038986940b180c3038a0517b22ab45c790151785293e6d18e22949727fc84a4a47a04e47a24f6c08f25d523d64f688f4948736cc0ac81531b2928fe2b09381241e00ca51ed2dd1a1128ae6f38de51bc5280e63f822f190127f6aa78ca293e7189470249ed9a6a08c469b49e7842e0992161cca305863352456c8ad0e4527867dc859f2ad5277677f81571c21273e2b4821c93934cdc4e2400d801a17ba144c289048927162f785f1011623424ddc2231a6d269e75c8d0502a639224cec99d260a331c1198ed2933b3bc46698ec08207015c081499b8d6a3f7a4ccc0cf2095094e75e8d5b04a63ba24cbc02f003e04c24cac039006e002a4b5c0d503cd109e1f785448833109c20c494796ea04d4522493dab2a56d4377492589d2136c4fa4923aa620ff42954419974a2f9427a8418884f52442138418923f031c83c42fb83ae090406382fa81e303c4214491989d21b4469444bd8bfe1a4410b8d171c0212f2480cbe70bb5232621091f924fa4632462d35b168e13645a848c389c6137427589ec871f47b420d838f114349f483047618ec22b52437c46708be10848e8927924fa3eb23fbc935094a2b823d3cb3d093a2cba3b0c49d15c919663d38abf09be26b22efca8b09d6269a2ccc9af09be2b42281c9c109d22b7a280d299159d11369318b7b09be27721c7c41b071e474a16fc9b703122bca16ec4df09ba27220b1c599212901be0378a21089a177c281806f05be058c43782dd066a105423b927b132e141497e85010126006c0c945df8a0601bc16e93848a07) (q (ReplayFast.packedGroup 6 0x1614a0183d110d1161631589c88a8f0af42228219043616141e885472952189c7268d7f2b6a101c92d44458a121f1c315844508361cf44f888c5a33a37ea3e3d11308891b9616a82bd003200943728e730f8e21ae0378d168f8f18ac3e383992b6e1a1470047c7a41221aa372c2d5057a006401287c703e216141e8886b111a01bc3728e27128237540a68ea2911b0e6490e486b87a24d449ef886983e235d477f8dd51d46068c4c9822313711f1e00c8e7300491c9e14b8d208cf319e4ab54019810e006404280ad016e01ec0f6905105aa36ac434886a895b27bc25646e5ab2a56d450440ab852e02aa34cc8d118e918bea0488c5280901a652f8bdf13762802028cb5516963e9c59f402585aa0af4028802507a201a41e9854780de11967368dd487a7189c207862b25ce119420b866520de49a41e980591389103e31382190ab655ac207839b1af901a61e882d500d201bca10872680d3084c317854700d118be9fb83d1140a1a643e34547872e0a6c1e8935105aa086490e86e522d65404242d10b23c901a69fb83d103e20b549ef888d149a01a4629921d07aa00bc18581450332350484a8d751c4e37547518f550776053448243d5a6524eec9af93970de1009601283d50a8e1f9c87884850c5e0ea23f3c06f156d161610c821b0672005a2a3c0250c4e1194242cd0f082e41bc3324465917e2e5433f8e3e87ab009423283d500de1212012c02525cd119610985850baa30b43fb94170dee23a21ead35105aa0f5431585d525fe012c468933718e90f5610c821b243a4ca400b935f15a1014616a82bd00a200c401792e70aba00941ea9413128d0f5602882d5057a4b9c012802f028a157400f8031072e0e6c5d0921d25ba56a48b593df111a0f541b88b8a87ab1a4c16a83d5121224a46cc8dee80a30b5415e805108ca251c2a3838f00de1f9c9ef8a6e8a8f01bc16a82bd1dbe444c2e7842127be44542a390ad15c63fcc805810f1b5621a4487494780de2b74a108691128d1196028846495c7199c2a3904925391196037844785822ada028c2d5057a111c2ad8569043a012c02c805108ca50e45ca44658baa446a223c46505aa0af42238ae3043a18ac02c805108921a2c23b8dde95c70b5415e8465088e2b8a207cb95081e55a4a848ff695c74874ad486e515c62e2e1ba8b75aaf2304a571c4150f211b9619a932b15a1111e00e802d040208642248c752ad217cc2f7868b0baa56a43728ae308ee10542234ae38a4e150a232c2d5057a2b8c342867f0ab615a4232862b19a92b8e16a82bd15c647ec10e805908cd2b8e16a82bd003a00b4100841d18e9257e8bd92fd039e44924a3c5991bce214c3e68bb2890b12144a049298d9e1b4449448fb887e4eaa478c8fb0bf24daa09ec13d07a2214c57187d7148a257c5ba8b8b20022e0a168c6911836251c4af4229854a4efc11482d08fd32a8c0fe88350fd2214a474caa3173d238647888e911c2220a628cd950b052efe5c886f7173f20dc4018c5095572e4437b88350f962bb4583923115b91fa63e587e915562efc75c8de3173d2efe4f289eb246228025cfcb9f24622efa75ccb751706556c5c54aab95362a849188aaa98a32c8ca558b10976725047368bb2883b4894199841d08ed0d0e3438f990686160a393cc510e4d39e66f28e790dd518c6861917b0a1e18c417881c90e791c9e0fe89bf150a12ac57d8e6d0e4d1f1e5c88aa30b322c444a08a2516322a1456e94b91cda2ecc352854f0f8d345ea078d169ce7232c28488b50d0236c40e284d09cdb26fc4a0811715b9398ea668f829c971a4456a450baade142a5c6d3690746517406291ef09a12d96347910c947b00340638a3c960719d458149db9bce2e3456589db15b9281e5598a07175a2f2c535917316c91bae31386eb0bb138161518e4a8bf74be42fd46f596222c645658aed160e1bd456e4e018be617b431d8ff69ac74b8c96a92d89a5b502468b489791fe220444b88df1ac623ca63dc0b1016a4642581c6cf0da219dc4aa8a891a2a2a524c6ca65154652b45918b91162226345818acb10a64fec18e938a98eb271498e85f2931b25444c68c7b12bd2fde2219002911b29bc4a042d180f6588c440889705a222325f8caa3144a2c645658add150a0d3c57d8b1f0d4a1a449e14bb395da366c56e45758aea497c2a78bf08bf73f649204229845231d42fd46c783e226fc5128acb15da12ac0478d2c888b23bc45a85091ae2111436384cf16d3398c8ce4ab7937e28945658aed150a196457d9173163d29be4df8acb267e2b72504c1470de2030c81f41ad83e250240d649d197ee2da45378bb3141227445e89173156d30b60f8868f250230b26fdc6812b39121658f8acb15da12ac583848515f5379e36886cd1569345e5918b111a2e2c626d9d1751b6537967dd8fe50dd9378e8d78b068de709147ff80c3018e18ec94686f2835b26fc56584ab0359377e00f867f175e377c99785ef1b461bc26efc01f003a18ec31c8245074217ca6dbc2870bde17c42b383a09b6742043774da7832e073c0e886ee8cf319e42684da39ffe0a1c178803124ed34f656589bf144a2a1457d808f1a79367e304860316d10e6e1cd86390bd91bae8ac86ea9a7b062469e4345868a510a6cece4f1b6d3666304892e9b2b0c3c9904baf8dca4eec2f64ad18742) (ReplayFast.packedGroup 6 0x1bc90e837f149a0c7c1a78be314960e6e3688a82869f4f1c0cd86b9212a20f436887b7077a268a18fc6031591087e01991fb043e01bc33d89d0843f00cc01282bd23f648741bf83d525aa1a4c02880899b3e1192019c025057a0064019862b0112087c20d831f13e22314a99431f8cea382a10fc019004a0af4019808925ce18ac10f850911de4f4c8e695b6843f006401282bd006623a4044c089108a02243158415202e55bc46d854321f2486c0a48513091a165c8db863b0b0902262ea92e701121424904964d043e236c2a193b90eed087e8918e01073a351c973850b223618ec025858481134f7c2ea829b0112543479040898baa4b9c044964d25ce446c533804b139e3802019c033034e0c7c10f806f112e241218fcd471209087e3c489048067009415e8019034e00cc8fd82151a8e142437e84cf09a248dc0be8543233a00bc9dc421580de50845f84033ac3648740198215034e4874b0d855b26a24f7c1ea956f005e0e6c46d80c90332052431d817d02fe55ac3d98d3c842b069c526921d06fe586c2ad91fb07aa55bc017839b11b603240a4863b02fa05fcab587b30de213b436a86bb107a1f8c4bf834f1bde12fc3018af88067142437e839d0cf218ec285402580320094405821f0066083c0378de71f362e440bdcadd162205be5128b1915da2a1415186a50a9e4fac9aa4033803200942088f9b278e00cc08dc06f00d326fc03782148067006401284111016087c7cd87890c4e0b3418f839d073e0e1426a82b51c9a13b428e8407023600cc33e89d702f601a2019c16f00ee01d492d80c9138a090c019411b8c4e13546a089bf278e293435c883d0e0a26bc08d89b08e0b27e493989a48cfb23d42658e4c89ab40b49a68664870b08ac7dc820b2ad10c7e313875d1ebe402c84d911d0cc90b3631391650bda19fc73c421f9016444c10f4295a3521354269851d2b71087e4058a09137e009400c84111016282490489e5281208566f3942d15ba289458c8aed150a2b2c5838b1f0d2208fc15186a50446154c216849b011e205c33e882f070a0e0c3bc87050f1e0c7c1318261043e0b341708215052a413a52fd11d19d1291e10d821924b629167d79412941301bc4f2c6270ab655ac4f285cf2c7527967fb93450489202e00c80250822202c2eec5dd241207f45888add144a2c645768a85164610b415186a50da2478a2eed209149a1aec41e87ff227a255c0cd85dd14fa4d5453f480b8032009420889e500de50846f38a050e962b740fe880a940b01bc6f3942128123e6c56e880b8d22206c405806f144a2c645919485163d279601289e5040f0cd410349e5803200942088f9b13ca27ae4df89eb0426280656e8a8515962c8c34882970da209924f5c29b13d62b74576849b160d27be24d8b4093d747144f089da93cb502c00c8025082229347cd829b13c21aec41f8947056a276e051836f1339251e34693c717c629cc30186d11069104620884210a12150a208c50908224de42ea92090a12232c45a88db0d0205dc3bb959d2b52467487683788823142420781a70a12232c45a88db0a861a043bb841116d25672207c2b5238a061c0514025804a103c4a38955139201bc9128b9116222b749fd8afb137e289458c8aed150a2c1c352854f200d272631384170cca543c824852522ce426a4aac7e70c4e22fc33f95690bda368c84d83f52776149401880c30489251e01280190cea382c00c802511d31f9c33ac7890c4e19d420d86652a1e405c4c1915f1a0e546a33ac627117e19fc21095090cca55bc14c440f804a444c33a80250fce103c3f84675834e00944748675112e10842e78667215a51548249316920b173c7fd48e980de189c2ad867508365424332900b23d919d631391e92ad6156c6d1909b2b8a4c9a012c0250cea1bdc4829417125248945c88b11042e23a2480caa315f62c445128b1915da2a1459184310d1e2402494caa3162226fc565868f042e0994484c2971645241600c8675004a17544478b2317222a8c5888a2516322bb4542834f1203085c702488f88c21a0423388db0f2a349c2898bf902ee44747c14675804a293433a897f0f8e48949fb8aad1bde181c5b8486992ae2bc46f747c794ca34a233aca4d004a19d4912868d0d7620f44bf84b9153d19d600c806f004a29940448639949a1b542d7c6bb1bde20f436786750da225543ff8a950b5e2a22044c4610d0a33f42f985ed011218ec31c89828dcb2c8c33dc60308c915769fb806f149a156c700837f0d7620f43f1897f1bde180c5758b051f4e2be22a3c6031bdd11965518afb15ba26fc5768a85160e0d3c348867a888b28040bdc9e5093627aa028d3c70d7620f43f1897f1bde180c3048050804b0ad400c8025088a119419a85830cfe157463d85fb274a024c841801b02f6052487380c321fd119601287e7088b028c8e2836f13c247ec19a832d278e23e499484451546151c0bd91a900d21cf48f4860b16461b94348866b08ca2cda372cd9f106e1c04372473d9b462b42372c5db1595151e3ae91d91ebe091401681991a7911965228901172511160cd829b133900960d387e7014647141b5956f034e0cb42a1927d26524eec52340198032009416a82bd04261b9422285470e7a01bc58887c7111e0f4423247c780de48241e889da8e7b4d44313820f27be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc0c48e5e843b01bc107c0190d5e083c73c94fe841f006431986af0ac2492c2df8ef305360d841b4921f2bee1bcc1008467025a0b54660417991761454319946d05e20a1cafe405180a2283c4cf8a3514ae0624a27961480a30144565820f02f22c62107c31d0aa22acc5508aa7044616f472c90db0ffa11b4961417985461a442a9881d0fca2bec7d889be827b27bc5ab40afa7d25632055ca4d15fe02ac2508ae481571ae45798ae5107a1f8c85182df14f901460288a510d4629aa028c6a50d4e2eb200cc05100321a2405580af00de04f41ca952d06822e440bc413d80321a0c02880ab015e04f4435806f07a617ec1588228827b02bc055801926b2382c00c9359015e01440378900815f006434180511c521a24ac082a9055e1232055c05100321a0c05580af00de04f4107851b02de01bc15386892b6e4d74096838e841f04f40558954827b02ac057806f00a234b2057c0ab00a2006434482a71c5202bcadb808b027a08741528ac727d2480a09ec2ad0bb902be05580191c52014410f8928815700649ac87e700324d640288e29120202ac02880191c52175414d86830d12560405784610566573a057c051003238a49ac841c8157014400c8e2914ca17549ac82ad05aa223c31c890080a30064157801900a20a9c152868700de23547cb85828097012c50282d4809701bc02582d080a30a9c15286870d061a24051833d16bd012e6cf804a803302ac20880190226014405782cb027a083c0b7cb9116222a1456e86d102dd083e037820f00de0b34ad493c7070a189c52684bf0a262dc453986d10ae1144e3388d7718ae30ec627858d11322a6225fcbb108ca2dc43028b3a88cb1ae441e87c92c720a563038609167904f616580af0156104400c81130baa0a5409e81fd15561b4461a8217155d04f616580af0156104400c811314c604f2165c0af00a202ac00c820713ca444c037942d03fa044c1c781290246379c4708faf27920864522420782260b2c232820728422c64591803380662c7a232c113059607f46cf8b0715da2a1456e86911a9a48c20ffc22b13c207fa165c06f040e04f652693c7063e066c84a86d1113229d2057c0510156104400c812d03e204f416580af16220aec10b84ab1cf90e3eacc95eb0d8e2502057c019082202ac028813d059604b4097806f149a083c3138e4d0b0a13b405794071bde1b44618821714f902be36b860715fe4a040578ae4859722e409781271f5e554209ec29b027a1754165935716450b2e09692d900de0e64532940718aa434a0d6d5cf1f72565c4e2413d9172049c096813d00de50840d68395059506b608995eb035904f645c8ac70432022619c80a280a302ac0288089027a0f4c4aa413d80a2444c09e42d180de2c7a0d3c55b1a1904f6055895500a1022602880ab0822006409689550576105c687910b22fe1994acb8cc080a302ac20880190226069c0288b910112298c37b87e881132e449fb8a6516061fa451c93da80a3069c0558019027a048c028808900de50842324089ac360e5c76f850880a3069c0558089003204f40918129034e02ac208806f149a156cb0d8bab00a201bc14d9211014627841b78cc080a338041bf8050827b069c0558019022656641e8838f16462a8c168860302790e3e00c81a712a6265c1c780ab00de1574284438f8fce4ca412280c70c760e848f441a78156006409681a70fee24020d3c019034e0aec8f541a780320ce425f87e68157006405588b514d2232a055c019071e048c09481a7084247e42a190bb0a2602ac7298e0b13062344a8440ab81561f9a0d3c019071e04b40d385d50a3a405c20a90bb1cc6150a28ec901083b299431c438f80320aec0d38411003210744a9822b091a14741c784210c4e2324332451d8822069c20e801912a608ac2468997172a1f9a246c29b0baa573a20ec019025e107400c848d0fce22fc3c48627059a1a0433f8bed0bde117c018873c891b006409781a70baa05ec24695a906f2149c1bd448d834e1754208829b0fce12342f98fb92b9d1236342867f2b02573a0d3c1a70032104424687e71a8e22d453c919f0dfa5672246c4110032123415d8a788a130cd405144bf8576028a246c0190576156c05191c5061a1a2c196836b175e150a208c2b700310f567408e0d02a633221e9c9c9069d0e7610b839d0ae90ef64fa808f16990e769aa8be882f742ec63f905081571e2431382cd11a217bcad48da321361084ae28374809750244e88a0700670a5c3068651104a209c40a880d0e6e5214507402993d6009605191c5066a278414d8a4d0d7620fc4a389da8033006401282bd006602ac0148b91052a012c0bd434f972205ee03781799bce05ea025c62b0c4e0f4c72685850a3a012c0a481791ebe44748058664852b084c2ea821d14c607f462a8bbe843b175437a93c714ca293462a8dee805300a49128f9b12a900a69128f9b10d6175414d92e70c564d44a72804b266e08740148698843f29344bf87c6815702ac8898025006602ac4f280190fce0af44f2821b0432173c1a78295043e3fd40be8747213e291a1a7c08b27a600bc522421fa092547c3bb8a5f02f902ae0198025057a084c00c821f0e960d3c372888d16462c6454280ab163d0d3e037888d0ab9087e0128033057a084c00c821f1f360d3c50089be869f) (ReplayFast.packedGroup 6 0xaf400c86b5009602fc1c341e9857a00645548291072a07d40fe81e900a301bc6928b5d15ba4fe402882d083d3006416a86b50416159c93091f9084207a42a185b3277617c2105c68b2a1617ca0fec291072a07d415e82d508c2119c342839d02922fe40f58b990fcd07d600c81f50456565c10585ef00de07f464f429180321ad47dc839503ea0e941cd8291077b1a2c2248d0325aa25ba148c3a50ad217a4a8b829087370af416a846108ce1a141cd43a59f765474148439b873a05245fc81eb073616cc13e829083eb006453281f50daa327c52985ae83eb0af40fa846684970e1c9a2824a872b24141ca439d83d258fc0ea8bf8873705245fc900b03d618a4064439580321ad48fd8215070f156c62843858cae0dd2108cfaf0422408a1b9cfaf20450d6ea0282170c5d0d5e303821c868b442c1b883cc86872f04330417b809205ea081c55b0206028a166c5cf222907d616681f4867b02c4a2042dba236414405a80ed28fa0dca16cc3710a950b360268fd1287d0b0e1618cf8855f37cc668822f19c107d614d81f4850f31245ff823318790466ad4811884c3180c3934229a1ee4bc208cd6790be104565658b1f070e2bea034c06f1e3201a2085c30720c900ce30486031519006600c86b10066145c3778795039e489a019c0330452042c08a806f257e13b400c902f2c560b8c56e8287150a28942608afa821700cc00c82290fa20454037810b2c562b7416891131622505c5428a250bf20a8c3488afb085e485c58c410b8066006411487d1022a01bca0b943b0d62369c1308add0d2239e4a16828702162c447f3839c821701bc168942d0b9e57ec9798119047e042c5358a3514ae154c1c391f682172b2c0478d391ab20624085428780de26fa130c0192c5608a600c9139003200cc11494b704c240bc95f852105e20a1ca7f806f0d620aba114c26100660064358811500de08a431882af950a01bc2cc82d51b4e39e415789be8453045403782d500321ac46d38229022a0064019851f074a01bc16a86b1218645ec28791252b2e02c4166806f1b4e39e404b82d1047e3c6c7308d611e3e12ec1de42cd951e2acc5078aa7156a088c1c38efa822b00cc00c86b10dd61bec31381150502105c3324261803244e4130422984522a12165c6a5044655349aa42618032454c13042af83e212ac72a8e911846062416c82db09ee2f3a130c019238e1ac4019811500de0b546d38119045326fc0f884ab1caa062457d411980de2a1208ac6b1117d042e1118bca8067042c019801902322c8a085c0330032098408581151bce23c458f8b111096503c157410b80664e4c130810b137e23546f3803300322b2c1148b0708020b2c56e858f0b8a1694348802d04321ee42c042cb80660b2c00c422984c2042c00c86b112be369c6f2829b04510b2e2ac88ed054a163a085c0330ab200643588633249655ac8f4810b0b7d09860198019023301bc08ac5610c66492caff410b821604541438e5105e104561ad86330bea15843588f5309024eac7ef821b0685042e1ad86332b0d00ce085806f1646042c037942100662c62085c2cb16460b2c13080190c060cf41d58c03282e2c1c5518297150a2c6451289bf119e234c57d82a30d4a06241668add0d2210bc8d7810b106a48547de8119022a1f2c298855526490cf616582610c060a6ca048a8516322c1c5128acb0da2088c14b8401242a1a3c61b81ff16210b2e13080190d1a0b2c1a28c0311ee0e141ab833d10690e1600c834518060b2c1c28b1712ae2b6c5118af9137a2a0c9f08189054620f43c387e305c246f411e837f22890e1600c9153068b0984165868d13fe0d141ab839b10690d5e41f93e1162d0d161658ac885bf182451942cb803244e4130801912fe0b7c30182cb067b454c9fb42df84c225fc00c86590c060b2e16f82cb0d1a20d441f86bb14824e3216fcdef0cde08746a542cda2a60062165c4370ab6586c1a293ab01460acc8fa426190960062107cadd16222c1c5658aed085a126c3e741fd83fa27d426e89d283fb13ac26f8b4c82f35404155899c803300643578179257e40bc3168e792c46075c49594ff1f520bc414081fd1f9617249f186630b6e16e49d983670d0a3b0c31595b683fb40bc95f81d705e20a0431685c927dd05e6107801902f20b2c1668b232842379c0fe8add052e1a444df8a25150a2bb458f8b070db20a8c11f842d09361de43c782e104c2068448c42cd82f2083c00c82cb0d5e1584319924b1de616fc2e2835706c20b346538b2305360a5c16f86d118862a6c8c48a8e85bf2e4437b829703fa20dc588921510062e5c436831d15950b362b086af2bee1bcc1219291005a1122165c29b0d5e01bc2b0863324963bcc2df82cb194e4f1c166836505be1b4454186d114e63124633864d18d90b7e51c938c859b171453242cb80de3bcc16588f722322dcc2e28aac8597180c9fb819b12fe4e320bcc0190d5e232c0bc42ad8d0a1bf42c1417982f20a6c03786af1bca369c5918229852e26fc5428b1f04522bea107c20f003240bcb118fa9257e075c357892b05e2031c14082ad0a4a2fec7cd82d50b92573a157c551043b085c4bb420f855a08741078f9b055d083e156820f043a0abc0969225156d0abe14d82d503e22c8c14b84ab1d250ab600c86af041e087489b84468453)) (q (ReplayFast.packedGroup 6 0x420c660409985aa0bcc05f8c4d049501d65b18bb10c0e1144410885b0b1a591202dcd65009a0462014c01f05620b549f482ce804b007c15382a500de3e5c051401f8032007c00d80990052009417996550096016c107820702dd016e00c801f0036026401282f32caa012c9de93c90a9a156ca1685e080970a6c4848d6700962b2a012c029003e00b400c806f004a016c1088a650359016e01493c1003200a402d801f02460094876801b01320bcc05f8b7914a601d40058dbb1bae046c6f740758052016c00f80250032048c15e80750036026417980bf16f21ad45298def21da01bc179814b003602640178b6317620bd4985860b07d202ec8d4810f020612dc12d8451093a129c71681c120d9040e0cb80c3018a4b6a05dc01b0132040c088925b0d0a02ea081c16d04b647e412a89d6817700bc016896f0bde1e44a84824480eb01bc532819b01761b52012c01f00b6048c0378029005a00642ad80a3238a4f242e28a3d00ea009202dc029003e016c00d802d003201bc08190ed042a058c16a822b02324144074842501d64d8c76d4103820647142e286b480b70b5415e4029803e00b4093843d057a049416a401f8032007c014805b0252464caf582f32caa087c0f4c1e9296648145c89655248640d427691d1041f2ae4921820e843f282c5b581fd011e354a094c05b0052007c9e0806f0032044c8c9821f0d9604a4532824b94a637ba10fc9d516c6294c5ec868d0d7220f43e4881b0da219dc22b8a9c842b006403780a302c608462e48cd282c70b54532816302eb4f0468e416385e6294c4ea896102ea2d2202dc0292bd6007c00c812d028a016c10a821f02c6084417982d52caa35b471195b3011e243c37f899e82c7282c5b5899103fa058a10fc21f003e04a4037421f803e00a402d8439025a0b5414d806f0b523304ae7836f243d08562e291c528a20cc49714211941e26a44968aaf15422a3c09a821702c7023c697405b803e00a402d812d00320bcc16a81632caa082e58881f5842e3b5a0b1c06f2bd604a416a82f314ca0a6ca888a53155229c4252909480b7007c014805b0b8a4842014c01f003200a48c9816303e9081e2e48ffa83fb085c5f741f5a48607a455c85c91ff6083a0f4d65505e60a6c5888909042e3b220b1c163035b4f040cdca5305e605d46f786cb0da230cc10b8ab082eb447c50b8b87176e424c18e86cb0da22a420b1c06f14ca04a62e486250ac21984b1d93d7255d0146ab591e9048a031c96e4029857a0b5400f8f9b0051012e04789be80530064179819900965954028920508c21a040948029156d04a614d890918822bec5938aed29a62b2a028d3bd262a0a6c48492ab1ace39946e481a1137d012e00c91930cb201bc5298aa908c21a040148a651bdd00a64f984972bb5007e01480190d6a012c028801f02de006452982f30d6a5094af58113017e2de415b8f411dae35b408d8def042e4b9208dc6d7176215bc1dd87a708c902ae179813112a60b54024822b02325954055411984560b5417980bf0157548c76b401f80321ad4025802905e60464037965501564d141b9801f00ae0ab45c6411980321ad4025802900a2040c0ff80a3238a04a41b5837304221fc4121820721c648f42854051825e4a9c4688d628053012c15e805100520d3c02582bd00a200a40b7801900960af402880290176046c08c809921064d3426a801d14ee0dd208cc04b057a014400c82f3005202ec52980bf02324f1c5bc8def00320af402580510052294c17980bb017e04640cd825a8233046442891f8817f447ca0e95d7170e02fc49293888237294c179831b255602fc5bc8119278e4d1c5b18bb123c20a5208ccb790842150c276930b13aa2d8c6f740bfa23e5074aeb8a17170e4f0421a40bb8176490c64f40bb94ca17545c882f314a61aec41e80bb18ba206c4e689d48177447c10b8ba28053012c15e805101764f1c08d87f1005102ee025801905e601d40379655120a02ae14d863d12122fcc79c407580320af435a855b0d1624142ad8019081e141c2638d0880a33e6c16a404b815602fc028804b0226006435a82f3017601d408c812902c60f44a8a40ab809602fc02887e7003204b40fa812f0d6a2344345843b061a0b6c0ba905106e203ac332860b071e02ac20f84a5166505d63c985ed21c20e1205fc0510096044c00c86b500b60e1c03ac52305e601bca1696550256316c3f44069aa2e1992028c0690096006455486b500ea02ec05f812900a2046646883bc817f006409884210092015c64140bb809657ac08980190d6a175414d8215284a02fc09488d10d16340c05d81ad02ea0de205fca65003206645548145131a12e4a65867080eb0064034804b0d6a04b40978075017e1a2c46892bc817f0064186886e80eb04b409780190d6a17543f388d10d1610ec18682da80d3012c00c86b500b60e1c10a82cd0842173c54b405b825e3ebc22e85828097066400c86b5057a0b540f480bf009607f42338069041623442b380750232016c9a683748097006435a804b070e1f9a025c1e9051e012a05fc1e9057a0b540cc80190d6a02fc0fa81fd08ce01a41de88d100ea23442f484d500b507f6179831b255607f4a0b92052caa2d4a0fecaa90156181c1ad934683eb299410f835b193d02fe0f480190d6a012c05f824a8097) (ReplayFast.packedGroup 6 0x1fe4a348d9a88231a449f3435986b21acc656418f87663f1c0c7440f87ae0eb442e43e58e5e1e8c23c83e51dba4c7a1c2c03d00e6581c06a8e8a820f05140a3801b0162041a157c385081e104411782af08e23252208ccc508e2324a207cdf3046a08cc8d8440d8392072c9b243e982ba4c240ab8d8a87a732346c483d31976056c64843d39b1231e463e43cd852e2b6a1d2c3a51c36387469891df1c310e960aa83a4877b0a5c49f4315862a4cb21c2c38508e2381c2dd8c968777323c8dd40bd9c5e02f21dcc3750a860fe4a3e43a59d32352474a91df1d2d0e76ad3896487371af44ce4395852e2baa1c9d48f231605740a88c9a871f41640618fc8870f02c48d34385855e3b321bcc28b2b2e404a1b9c3f10c890d6e77c83e51e010d3eb1888fe8683170c36143318d961594a1384a10c963fe2197d20b203a376216dc69d10c50b0620a8543058249f416d852c861b2b2c27589be85eb4e4c20a9029066a296a170cc4718890b7e3018611254a519a16ec5b30cbd002e0058e4f04ae371a16dc0b50726103490d42cf8c322f0a166c68f0bfe0a3a165c6cb12ed0ac63659076855b3afc2e042958d961844449428f8d4618442798bc282ff230c0bf425d86fe17ca0d6cb3b04b905fe0d6817f1311098e1cc8ffd08163424342959f23ce0744a904261ac1a2272092ce7f0249087679e8492840f0dac22f40f58d6e0064131820701ea087413042078d6e00641318aa9040e1adc00c8a270d360ac207ac26300de0a542b086b70032081c07a8221240e08f452986bb107a1e1c5928a8713c647741708503030a5782130c6b70032081c07a806f052a1584653860b04c609845924263851e01bc14a856101ea455435b8019040e15b41cb82ad04c62a4c68e84b914e20d04985856329b50ab61479091107a081c156428fa12220ec5c4806f052a158435b801901ea329c147860b087210fc17a8bb7142e0c6c2e08ffd082a34da158cb2513822bf42ff8a3a852b1adc00c829514da1aec41e87ff05b50ab63478a19144628344c985ff09310a5614a86cb0d6e00641038a6d01ea15b443486cb14da01bc1cc80290d0a479cacf84ed03a24c2c1568d37225245ba14ac2950d961adc00c820714da1aec41e87ff0ada17544ab82cb053601bc1798def14e20ac479b84df052e2be214ac0f50d6e0064103806f240e00a434291e709da4c2c20a92211ffa0c6c5db420781ea01bc8cd82950d6e006453686bb107a081c16789f705990b6e9aa8b1a859f0a5410386cb0d6e006453686bb107a2bc49ff429581ea1adc00c8295040e1adc00c8aa914da1aec41e84b927fd0b36303887e85233e042c68f0a840f01bc07a8417052203d40378ffd063603d4910913d0c0e081a165d355143d0ac634d86bb10762e244e089a32c3a158413142ada83a364c3bb421d8cde19b434d8a611342181c272821c854b1e5c8874295866602ba148c41b07320f3c7fe92392436038c612428f994e479c30594e084c7424441e87871cae3c74ae6425b97a65732125d23322861ff210fc01f01ea083c561421586fe08f42f94211908e29f2107c01f01ea1adc00c8b130d2a1b2c9b986091bdd082e18e8458821f085c13140f581ea284c0878acd2122082c41d93c117ca1962105c6071a3903d635b820b0d3603d427593c10cb21aec107883b2392268a07ac605042e03d2107c0191381082e30286b70b6a347400c8a26840f1a3439a866f0cda221a0fac29713cd07a62a782ca835b230c4ef40b7803602da0cdc5c91a5505fe26c82dc82eb10ec197416faa7200620b6c6cd25d9058e300909682531a7c7e2411b81ba39ba08cc3010cd102de05b9010822306e482f410f8d6e0062081c29704c903d62d58a311bdd02fe4a589cb00b62cf205dc297234102be90f886e8157108c03b80f48147085c69a4099884e152a044c609169501d6af69209243e0c2c971404b89c64852019c18302fe071c0a440298732329c6848ac107e2486a012c8eb2b05007e35b8025003e14240374025ac3601ba00fc01f004a00640198029212220ec03a93c10032012c179962b05aa07d203acd450bbe4b948e49244806700a468e860714ca01bc01991a5212220f43c388472b9a08f4a7f860916b500ce3048a8a8053506454386d116c637bc34d8a26804b00a400c8025006601bc34a86bb00960bd441e860b0f0e55ac3f8823d2b9a4e1468e860305bd00ce03787f1006605d2025d16f177218245214029803200944ea806f11f2028c8e289e10052289c368869b1bde18245664029942226ac5488609011e365c6068c0f04620dbc5fe4025811201ba00fc0250096007c014801903d1016e251941e803f012c012801f0d120064a9d965505e60b54105404b80320094014801f282a5954179804b11f223f45914029804a006459340258032007c34380250052016c0d640698c4a17249ea405b8032294ca0e8b6300de1aec17a883d0c161e1c2f7823d1ad500a6014801f0d1202ba014c025003e0a9c15286870d060064037802902c625bc02d80ab29fe3ee42e4969880b7007c152806f0032009401481630d06016c4f994ff0c4a334c1b2806880b7007c152868700de0064012802902c625bc16a82f3054e051411580bf2b52374c7118ef51e86016c7a08075017635b404c83b9034a114c4e140bba05a))) (q (q (ReplayFast.packedGroup 6 0x18c0798efd07b6032c00787070e1e1c2c3d187c517ea07ec20280df1dd20bf41d5925d1e09003e0718e85036e0394775806301e63bf41ed80cb001e101420480df075619247818f050aa63ba45fa829320c607ea2a9d25d2696166c96a429381c63a140708ccd000e15a20fdc0f31dfa039477580df1e0a0f6c06584050756102432480e31d0a06dc0708ccd016a02c41a6883308d211e42c38e1126962b0477486db21a21fbc27f84b7074200bc0a4400f81c63a140708ccd00c603cc77e83db01961f043de9063052600442a990c9001e052c64c8e5d069a11a4a8940a59e0207ec2b28efb014a356c149c0e101ca3bac13782691e0a3ba48158cc0814b3c040fd85651df603cc77e83db014a1c4c38b870b0f8a146c77580ef01d615ba052cf0103f6159477d8311015a029466680eb01d23bac742826f04d23c14774925d0bd60eac7f8825726323af46e095dd04024e6a052c2931dd603bc2b28efb014a03cc77e83db01963a142b587070e1a1c3c3f5875b0f8a101420483ab092e12dc27e84ff08d2185cad48f050b4e3bfc26695730ae3067c72e456b8ad63a122b2c0f31dfa0f6c2b187c10f7e1c2c3d885651dd6039407780eb1ab615be7428ccd0ad700dc2b4d0671dfd15960798efd04da3bd42b28ef706c2538c2b3c3631999159698d84b70976511472e456381e63bf40658405075a15762aa8ef683f703cc77e8f0107b607ec6ad80e101ca038c6668eeb0aba146c7818efb06c2103c77b455d999a3a140798efd019613042a9451b81e63bf406584050756146a2a9c05d0f821ef43858011000601ca28dc49701e63bf4065840901be19247828f030b3a4b24ad488fb158107ee0798efd1e020f6c065807d03f6384402f81c10ff61c8c3de87f3080a0eac1d78efb092e12dc27e846f1dfd07ee03e80f31dfa3c041ed80cb016a02cc056851b1d0a03a40fd8ccd1dd601742a990c9015239748ea8ef48aab0d84781455381e63bf406587bd080a538c1d983611ded146e03e80f31dfa3c041ed851b0022017428fcccd0a3b0da4781451b81e63bf406587070f7a10141d98ef71dfe0d8c6668037105114666e085178a1e3bea28ac1a3209a52f218bc5eb220a0c5c2ca92e08a274cdc77444a79dd602cc12b8251094e3af2287c19f1f423972284c2511dd1141e9b08e5c8a07095c1288ebd20563ba227bc5331e0113568f78e5c898f397407b93608983057c77f40f381e603b40738d5b097f330477580b304a2129e7fb8ee8894b4754708449d8286370224cce85199a32640ac91171b81124e35492b322b21bb206bc75501ae14dc0f3448f852e085c7d24425884a24fa12ac25512750bb60ee82ec83eb1b2c34781f4891b3d2c7a1846d1e91110e24784910886440223dcf0d1e7608cc67f42af855e267205ec0bd1c811166236845888cb13cc91585c088bb246c48984011241116685787a90fba12ca229c4cb2775111e87d9379082a398a060c69701824f82005c00b1b391116040915c884f186c1c543a7896e148a1d1c6f717850646096819108c10d063558340865f1a84164877f103d0bb6254832e85bb08c42c8429985363baa13ac60728cd0646340920c82fb0a5c58740c5811606449cc817d074e0e8405a80c505b905f60c88667053209d4824939905da46a48f7817c85db45aca8783a282fb15e49349399084e543c1d192832a360bb480582b502fa36ac00a8f4c886b26540394299832215fc964865e84eb0a642bf808b04ea1bf4268441393ae111214cd3990d0a156ca2e84d084eb132c967827508260644213808b0cbe42b4964857d061601647ef82bb1dbe0a64a94848b2571104e0458ffa827b04f459b419181160fac223855b238a45ac96e830b00b2064437e8fde8323111c2ad916b238a10d410c868107d64b740458fb709a2064420942058d1608140868fb6888f4ee49e59422886b10d42ad808b082758ec209443587d645ac96e91c50ab64b3c21380c30a3210d43308625088e112615a86c8888f0164185808b133510d68e2855b0cb63fdc2f74427884e17643548018884f109c18583190afa173400c4427874651741fb86f08847036406a8eaa85b303fc1879004820f0b6408394a085b3052c8858f4902b605546e98e2300f203b421182d906de3d32211c3691e99041e0a5910b020e10d407684271e92056c6e9905d0846563a21ac107029641440248dd302b63d22213cb291e91108e1b4836f05b33d246b68f471e82477c7a14107820e052c16c90fb028a05ec21a42d9820e076416c410783b2041a12ac9b903ba2c020a2c147028a02c48b64107884e11240a582b7086a3cf4223910b04aa1afc08383710846414400d9175287a26d2211c14b088e1744940836908820dbc59c85d3084a0dc44dc8435221602c40a0802d08861a2c247856b09da37e4ad290130bce0d144d684231456056c7ba44498b96109a223c43d2452377221ec15b02be321a21ac435029a05546ee44359b1e056c71944279f1a057c0ad815519f237848598e36884b26f40ee8b048147028c4de442390aa35e46bd441f99d612ec654441d82aa055c65e441b8d2a37ba0b6c4dd02d90d2e216869d09c213cc24d85c1055a423442f886110ca1f243ea87f9246211ec29d804310920d2c95a4417893613cc270842d0b82423442f88650f92) (ReplayFast.packedGroup 6 0x3a140748f59199a3bac1368eff008a06ec0df8e5d1c22122477c809b21721c1c3d195751df60814660409b82ba467c6e04045999a017403e800701961fec3838cc1217205741598dc080773bd477f803b199a03ac775826d036a000c6ad80f31dfa02c429b80450296056c0aa8dc1222e3842022c07d133222cc0558870807706d40018d5b01e63bf40658037001e3bfa001c0f31dfa032c07080e501c633347758e85036a3bfc007800301ad003e29b815f219e419a003c0f31dfa032c0078eff000e33340228d5b01c63a1429b815f014e3bdc04d811b007602a48338ef50e1a06d4adf411b87ba0f641eb8f051df23bec2408487078e4b2a054c09b008a356c0538ef700a63bfc0038ccd01c63a140af80f31dfa14dc0728eeb001e032c01d90672c8e1c3c324864d0f8a3c14781840522820eac94385948077026c23480a71dee01146ad80e31d0a001c666800f01e63bf405680390076370475e80a91df22ed4708848b09060b6204dceff000e01146ad80e31d0a03cc77e80e51dd602c40548ef901363c1413781d3269e384204dc0f31dfa02a477c83d9008a356c77f8007199a038c74280e51dd6003c04d90670006035c08d8ef481af057c02e81b52866035a04dc0f31dfa01146ad8eff000e33340718e8502be14dc00780cb0e1a1d6c08d809b1de9046e05a86e90a960902054c0a71dee001c0228d5b01ca0d84a7240a79dfe001c66680451ab6038c742815f01e63bf429b80e51dd6003c01083850e1a1c3c3ad87c5081e3bec28d80a712d501160038ccd1dfe003c0798efd01620ed477b8045029627740ae91df1b823be42448142808b0ed477b80a9015a02d400780b302363a147ac8eeb000e33340798efd21721c1c387825704a21e5c3e28ebd1dd243141268f050bae17ac0228efa876b02b405a800f0166046c7428f591dd6001c666825704a23af47748059266e15eca71437787ae3bea054c0ad016a003c059811b1d0a3d647758007199a01f402e84ed01e63bf40658c3907560ebc1da83b707663bec77b830b2b46114c2eb8e5d01523c141ee826f0c9a0ddc85c87070f5e1fec310861f03761a7481a4377800e333477f814b13ba05741bb8dc08153003c0798efd075e3bec05680b50166046c7428f5901523baa1bbc0b1222d046e0038ccd006e3bfc00780f31dfa14dc833815f0e121c3438787110eb61f148228e5d06ee3bdc24e83ab075e046a24ec0f31dfa032c0589319012210146e083d70a2d0dde0038ccd1dfe00dc833870f0f8a1c2438880f31dfa14dc00780b1076644fc20793190a310c5e2878dc0854b3bec25b83d7054a4c6a003c00704d3147477c41e586c63be2003c0e11ab603a47428eff001e03cc77e80cb015a09a477b804d000e0eac1d78efb06164b3cad195c508a612dc72e819f03620794853818d1b8203dc07e88d71c22122c0b395ee83cb14dc39f875503c9001e0798efd07b203a474280e11ab63bfc00780b122a21f043df90630f621c4498c8dc1014a001c1a6846908e238440b38142814b03846ad80e91d0a4c646e080cb0162024405282fd833e12dc149c0271cb909a60748e8501c2356c0798efd076601048a887c120c61e74abd889d12f23844225933b1b8108a672e811bab8e3bea052c0cb01624c640488c770a3100860718e8501ca3bac0708ccd01e63bf477c83d900c6032c05a80b3007a029477780730b0e1c1c387870b0f2e1f1401086490c9a3c148a086411dea175c0da9661008a3ba42f58efa804303cc77e87a3219611a40718e8501ca3bac1ec8063019656442048efb0a5e101c72e807f036250cc0108bf51dea3c1418b8ee8814b038418d80f306ed004607294e4801f03cc77e8f01001e14c477f400f9e02029477c800f1ab6004474280e901de12fa054c2930a11004603e806301e63bf41ed80cb036e02a400890690f7a046c2028ccd07663bdc0fdc36f1e0502a605480f31dfa0f6c0fd8ccd01d63bac1348ee904521f043df90630f620bf477d8303075e55d43b6838908f2109e72e84b72722384217ec0b30bd6095c1268ebc85270eac1d9925d06163bda114c0f31dfa032c202840907560ebc3248f030aa63bea0fdc1b70152182c0798efd07b6032c05a8c391876046c3e087ed080a0eac1d783b5076e0ecc77d8ef706164b7492e84b704ee13fc27e869f0f19046e01b870b0ad102a603180f31dfa0f6c0658f0501523bac07780eb1d0a333408d8efb06060ebc202924f0f821efc0fd87b1084d046e78280a91dd603ac66680ef1d0a018c0798efd0162046c11488590f821ef438581fb0fd642e430e8035029632640ac8469093908a60548eeb01de3a140db80eb199a03cc77e83db019602d43098617031e3bdc0fd87c10fda101427f83ab096e4b720fdc0b120c61c2c9639681217211a4708814b02b2127208dcccd006e3a1403e80f31dfa00443838568815301f403180f31dfa0f6c065826f01be1ef43fd80a92192070477a84a51cb9003e0528ef900c63c040798efd01ca038c7758e85001e3bec04181fb1e0a09bc326811a83f73bec18180e31d0a039477580e1199a018c0798efd1e020f6c065860b03f63bdc95583ab080a493c3df826d0f623bd4a9591cb1cb907ee01e840f075a1f043df924f046a1e743d88269064a08a4022400f81c63a140db80e51dd6)) (q (ReplayFast.packedGroup 6 0x1f7425781e78a6e14c47428f0107f23f620dfc0e51dee3bfc03b8efd089600441a490cb06ea1ea43ee84af0a6e14c47428f0102e206fa072c02b1e063bfc03b8efd0896000c199832b06de0d846668ef9021a02d600890b90e1a1c3c3ad87c5016a11b42388f011c224b4c7428537208a454472e83af08a63bea05ac01121721c343ee87070e5e02ac2578efb0a6e14c47428f0125a6114c05a8e10805701dc78180e51df2454c2348eff1dfa112c00880030e32356c0f38ef706560dbc666802b015616843ee8efb095e14dc2988e851e02072c22981ef1cba059481b8e1083cf432c02083b304c103968a98efd08960044001836906c2333477b921f007a581c24b87190e123bec6b7879b01c9074e23684711e024cd470841bf839656aa0a7d607075a0c04445870882870ecc086c7191ab501de096811b02863bec8c3921f1dfe3bdc03b844b0022053c0868fcd037e074c6ad83b1129212844a841d380ee000c38c41bf928a258a086ceff1df60044001814f1e060dc41b28ccd1df204341ef8f0107de3f6c292933508523a140d7876b1c22189c06a8eeb08e23c141378224829f004429189731e01050e03b83eb0236487ca81845e82370dac781410d8606004423687ab01563a1438d8d5a80ef01dc07ecef901e70d9478140e586020c8a03bceff0756112c00880771d0a0ccc77b845f243e0bfc21b87ab1e02102c29281af03a2075472e8e1101fa11c409c87310e721e6c3ef832101ea12c205ad0371cb901de1998076815b11c4055d0dd217101de77f80111dee117c90f84371fb61c849698f011cba38442378feb215d01167e680188023000c0a580111d0a011403b8ccc808b0114054cefd014b0dc4781404580223a140a5800303da01140a5910b00223a140e38e11008a33340a790891b810116052804513ba3332022c0451dee052c0018208814f0a0c1fb90e8814b0044742814b0137000c87e4077a1fa2772027c0d321320242022c04f199a004474280451b821d7c4ee404f9ab63c0c1b48eff23be3be201dc3dd07b63c147d18f008023052c00184c1199a0044708814d21163702010c3b30f4100460088dc102b63bfa008c4c1199a000c03c4007875e1012001c0b1009e00446ad80e1004200446ad80e1199a039477580031e02013c74280f31dfa032c01d80071dd100ee0db853507b656fc8684007800e02cc01d402182961262008c0031e02013c74280f31dfa14d41ed80cb00ee10143e1875b210a00446e0804f1d0a0084058819f052501de0798efd076601dc77b401181e63bf40018f01009e3a1429a83db019600fc0d180111dee01dca4f809080ef00840798efd016a0eac1d792dd1df5013e00380b5016202cc78980ef1ab6029c775404582ba3bfa010c003000e1a242688387000d00461d9949f227d000e0038003014a3a1404d80111dee01dc66680a9007a43bc0088ef701e6029403b80a9199a0e14386875b000e000c742809b0196008419e852f03cd00860558d5b014a3a140228e5d033a3704027800700223bdc03b80a9004203cc66683850e0e1e5c77e80ad096e4c6c77d83111f3101160088ef701e6029403b80a9199a0e143838797000e3bf4058810d20624d8402240ab80223bdc07980a500ee02a466683850e0e1e5c74280071dfa02c40cf81bf1cba3bec0869031096e4c6a03bc0a51d0a001c05880e11ab602ac0798efd01c2356c0088ef7227e1c543ad800700060294742809b0d0e1a0c06580b100ee26c40f088a51c22035e09a89928157067c0554011802233340708d5b01d6129a04dc1b503663bd48758e108023029474280f31dfa02c403680a901ae38440d98eff0a6e046c77c836101361c34387875b0f8a440c0a18efb002206fe0d18316828703cc77e83d70ac5046e2388bb48213260472e40d7800e000c0588109029102a60528003000e1a1c34180b10296229464c40a784ae094475e8ee904060912052c0b1016602d47898d5b015a3d642534045896e035a001c00701e63bf423480031dee029c0528ccd2c0e1c1c38787a30e5e1e5c3e290cb1df2122477f8e11008a40dc77a8e5d2c1204346e080a91d0a038e39084b70996035e98d8efa815314dc20793611df5029605380031dee11a400380f31dfa032c05880e101d202946ad8e851df2122477f8e110a6e06cc28a8dc101521c4c39990370157469c72e40a981e63bf489f819f26663972053c0a701d23a140528ef909123bfc0aa8e10814b000c77b80e11ab601040798efd076611a486587a50f621c4405240a78296001c053810922e9029e66680a710e6001a053c48913b9000e23480f31dfa000c1ec83d71df23bec1b084891c220d8c66689dd016a02cc05680a71d0a3d64a7240a7999a026c383872f107240dc263409b999a42e4008c0111ab5000e0018efe80770834122400380763334001815f13ba0574742875f1b8100ee00386830d1200ec1b184948077001c34186890212122403b94c48007000c23480f31dfa333401d8e850a6e026c70884891df200ac3ee84b30d6e006481c409b81e63bf401d8e850a6e032c0d990d9008b11a40039037248e397201dc469000e02d405880b31e26356c85c87070e5e00ec70890372242397201dc007021245d40f5875c800711a400386870d061a2405a80b3015a3bd40018d5b0076) (q (ReplayFast.packedGroup 6 0x3bf41e48d5b006a3bec02b8ccd217202ac386846d08e21d6c7808e110a820754742904509a9015e017836d1df900d60178efd06da333418583c32796022c1e48d5b0aaa3be402b8eff002242e4383870d0e5e1d6c3ee803508960d1c1b591c51dbe03fc0808e111cba11c481b40359dfe000429780112b7a12bc708846908da03fc9698f0126c207aa017c5551df23bfc008800307b200bc3e087bd0e1602d477d80351ab642e46668079211605c47088e8508e206cc0724035878e1c62017c5551df200bc01a8eff07b20ffc02b80010a5e00440e28ccd01b2079c0ba84051ab63bec1d590b9068e1c341bd875b0fba15ec10f84b308d211b42388f011c22114c96981eb9cba411474241c587fe0004001908b02e2152a01aceff07b2000c18589971df602d43e08175199a05c41948e85237200d48a84175800214bc06c81e7006a101205aceff0022418c385957508d207ac6668037a17200da017c003016a00bc18581751df646e46ad83af007607ec66640b588963be40088003040a07ec66681c501b23bfc1ec80010a5e079c2028d5b075602d2102c44b1df23bfc1ec83ff000214bc0088469095e1f643ed87a30f8255d477d820d0a0a0812106d3ad0a9108161fa93bb25be0eac6ad80d3080900ee00890b90e1e1f14386875b019a0004297840507b60f741eb8f011e0a3bec9b0808b0a063974775904500763a120f3c3c91dfa000c38c80010a5e036403241d3896e06620e2c7c10e16079a09dc0010a5e004409d413986da3332032c3ab078e0ddc202400f819a004485c800f0e1a3c043ad806480933ba41288eea805706cc5d3847101ca1d52003ce5d000214bc00890b90e1a1d6c822875f1d09001685c80cd2149000600280010006001c1e28718800f000400380a51999001e6ad807d000200141f580071dee0044001806d00ba42e406687070e161e8c78183651dfe3be417f8049005610a432e86571dd63c1413783e720d2453c0d7846908e2074c708816526fd00ae02a8213002203340038ef7005644f461c8c3b075621dc2b68607266e3ba412882370eca20d2024c0cd00da00440018ebd1982197421483ab042e21da002c0051dfd00de01b8d5a800b3c0c001800500f233340038ef71df60c04000801106ca3be41ef80371ab642e41d880ab0e0e11a423687971e020e241f781d52645001677d80071dee000400880031c2200141b283711dfe3be46668471007a02acaba8d5b0f521eb438c85a10e1e0eac81b906721aa39740e28e84800b3bfc002804900aa33b2002ce11000200ac002846908de11c47808ef907de0d9c09c818129b21b2400c4139932e0f447eb835c800b384477d8205002200041b38ef92aea1ea42d090371cba001c77b802b23e205c474281b302720014106822587560ec48d68d5a841b55d43d487dd0f4a1e6c0038ef70602004486a8325096e03d401384b303a213da102ce110056004410187070e5e40dc72e91f1233e0602101cccd002208320f7c3c91ab5001e08d80019dfa001c77f85371d0a00040f78f00800f0004780800703df072c00181f2806b0ebc6ad4007806a3bdc0fd800681cb1e8c397834d002604e2003cefd1d0a03740008f01006a3bdc02b8011199a00dc6ad80e52172003c0c0870f03aa1f142878efb07ae001a01bc0032075003e06e8011006e42e4384870d0e221d6c0489251208a0eac11440019dfa3bfc29884ed006a3bdc02b802b0022003c7428fcf1c2211bc0008ccd06c605c424889648003004400081d98aaa3be20e2c4b70e41000606c81c100020f948ad400f9dfa3bfc29884ed006a3bdc02b802b0022003c708846f038a25948f884911cba0d8c1019254838b07640fd818081cb00ac00891f10ae2242a007c1b71dfa03741ed8eff0a6200d477b800300f233340728405075646e46ad8037001d03960db80110f86038e3ad896a806b3bfc77e80110006038c780853107b6039474280351c2201e4666813bac0e1c3c3e28224806b06dc06e83db0a62004423781ef006a13f425b813b1cba495439c87c5038904ee0088101028640c420281cf0f82439477a873305d604ea0f7c0dd0fde1f0c0e2c1430809039677e80e31e020f6c77f85310022000c0728e1108de08140e08e5d0e42071425b81ef09fa05c43f68ccd0e16581a102c0e31e023bfc77e80e51c2211bc0089255040a168477c870d2c0e147a072c00302ca465a071c2451d0a42ec001831b048a3a141308e1103963bf40088ccd2c0e07bc383872f0f2e038c72e903708d201140724261a5a601e491d42458636000c1228e1103aa01e41ba84892291091677e8eff0a6e03740a182451cba04040e89361054a40c2122c0030022091477e8eff0a6e093682281be848b3bf41228ccd1dfe1d64831957b04d109160d98efd1dfe037401e800e844b050c42e420da172356ca72906f19d908167f590ca8287000c1d581428407333400880030b421c340f3d0b9037f40ec6ad40e58a4612dc0088ccd2c0e1c1c3cb931b1df60fd4a6c94f30a5501de299925320cd00ae77f80771dfa3c0c01580e51dee487c0f38ef906ea06fc0f5c47103a6059c70841e780220da466696070e1e1f140f3840f1df656a424b859d07563c141ee885c837f039490f8ef700563c0c77f80771dfa112c00881bf1df20da466696070e1a) (ReplayFast.packedGroup 6 0x1f743e290b1080a38441d580a7011a3bdc22890af095e3be423493b3092e56a42eb84b724120df42c3859d009e3c1406482672b4213e400388e50ff5029e3f587a307b614c477d80011b8200441f983f71df23c1423692c70b1618442ab84af0966184c35d84fb060a113c864900e811b3bfc0108efd0a6233341ed80110002370401c80730e1e1f1420283ab25ba12dc6668eff1dfa00046e08011007201cc38387eb0f4614c41ed96470aaa3be4236855706a613f427d830703860b6a027c0011b82071c0e681091d0900860008dc1199a00e400880730e0e1e8c08d8eff1dee42bc07e4013a1ba01ca007c35f1df10016010800529ca00147758013011a01642bd82510a2500160108ccd0026023402c80011b82013c07d8e5d010e03e4708800901ee003c77e80d3007e0044001800521720eac1d7870b1df60c2c6b2845304023c0477483db02463a1405394371e0a3bd40e18444811b003c04680031d7a094c12b94cf1dd5013e0008dc1007e00440108ccd215242e2010c1fb00273bf477b80110002370477f913f0e261ca406984512266004c010400f9dfa034c0008dc1007e004477f800f1dee114489f80210e26004c13f400f8c923bf40008dc1007e003c77d83af07ae013a007c1051dfe192477e80011b8200fc008800f1e0214c41ed96470acd003e0828eff1dfa04ec7428537001e159a09dc1050612159c098c08b0002370401f8011217200141d5849708a612dc0248e5c820b3bfc3248efd01a600046e0803f011a004477c83d9009e0eac1d78efb01160c2c0988e85020a114c96795c528ba397423084b702763334024843482770c2c17b8f710b9e0312082cefd1df20f6477f86490022000c78085312c8e102466687bd07ca0414708413187b200046e0803f009e0ebc77d83ab01a6004429b90d70f861d6c0f19045036e39742298f00824700046e081a30a6a003a086c07d00023704008800301f2070438e950504ce1cc46a1871126323a12024c0011b82068407d87070e7e063400181bd03763c0477a83f51efa3c94024410582d60822080ce1102021ca40008dc101f2068c008836d1dee44cc77f410180023704389931907620402072c0011b82067407d80111dfe03948998ccd02030db477b40db80063f041f580011b821d0c0c580db1dd63d6c1408c8481b700046e080fb03621d0c0c684b700063f040808f050022036c0f18eff0a5e149c77b80011b8203ec1f58011016a44cc29987251e021e8c2928fef08d23be41f3914e8203004414180771dd503960008dc103622e6c77e80d50ede3bdc29384b7130102d60d880011b8203ec70880b5199a0354369876f0e863bdc0c680df896e149a05ac0011c22370407d801106da3bdc89987250e5e575403cc3671df101de06d81e080af03e423c930f263d01562368efe800f1554003403b8002370400881d5039607447088e851cba06745d34037ac0e43042074007800237040038e1101f23bdc77e8eff00221474017cccd2c0e1c24821811e800f001c0e390871dee3bf42978011199a581c387837d0f8a103c77d95a90b3a172478280df0531001e7428ef71dfe00046e08451000e14740c14007800237040089513120e067472e4001800600040178ef7006e384407f80071dfa050c02a933b007501568c392d30a95001e0038ef900aa0d9c1b2820280ab000c00084150e32356c386875b006e3844297801100aa3a1482291a91cb901560e381650a8236c201bc0071df23bfc000852f0022000c01b81011cba015402b8efd06ca080c383870d0e5e1d6c92a8f01082a150438c8e85208a356a02bc055199a00dc0808e5d000e3be40178ef7002204ecb0383dd0e0e3c1439785ad08d240da02ac0370006048c845403780aa39740dc803700ae333474280071df200bc77b80010a5e004400183671dfa050c06e903b1ab601040cf914680af3a140178ef71dfe00042978011000600d4386875b049900de0178ef70002000c01b8f010a823bf40a190bb0077333401d81be806f015472e8eff0022000c92a85a10e1a00dc8558ccc806f004401b4055a33e4ccc7808eff08de04cc0038ef9005e3bdc000852f00223a142a48367199a060401e803500ee1c343ee84af089601bc09881991a16015410f4035807a419a003c02f1dfe00042978011000e112c22f8105006a384423895bd0fb21e8c39783e52aea40dc78085071df500d60008007005e117c082921f230e112c77b82ff1dfe14bc008800325a64e447428e5d0f563c04af78167199a00f406a80730e121c343cd875b113a41141d5810c800f000c0df8007000200d420a8efc800f3bfc0178ef70022000c38c8d5b000e3bec1d880571c224cec6668249217202ac383846908da1e5c9698f0118ee3a140ea82fc80af001c77d83df00061c646ad802f1dee0ec477f801108e2453c86a87a9096e168481b928f1cb9001e00187191ab600d477e83491dfe00042978011000e3844238805706b6150474280792bea397203cd1772089001e77f802f1dee004499d8ccd21721c1c3d190af1e0255c400340579dfe00bc77b80010a5e0044238914f0f5216843f790371cba04049b08f010382074c27e40359dfe00bc77b80010a5e000c1ec814301a604ec2028ccd0f8201e4831957b1c2100be77f80010a5e00442aa8ef9005e))))) (q (q (q (ReplayFast.packedGroup 6 0x260008dc11c22001c77d8ef907be00441d580091dee0ec46ad91ad199a008c021914f0f521eb42d0870f00d65412004ce1100123bf477c800f1ab604e40038efb002202b477f400f80ca00261d580071df6001474283af075a356c8298ef6800b00240078efd0a6a03740038efb07c200046e080051dee010c18083ad080a1f043ce956d1dfd00160ec800f000a356c0048efd0a6a03740038efb00060c0c01d8ef71dfe11b42ab9063005500ee0038efb060600240078efd0a6a03741f083ad080a1f0401d90630aad00ae3e08056801f3bfc0038efb0106003c77b800907c206dc0158035199a00046e08451060200441b387ab1df100ee02a8008805700ac00480f300aa3be2015c09f005633340008dc1001e3bdc0218009002201cc38687dd1dfe14cc924402b800e3bec0078ef7060200240008dc100220d9c77c92ad1dfd003e015803b1cba021c00781cd0272001c77d800907c206dc0008dc10022000c02e803901aa01cc383870d0f461e5c038875b04ce078c06483f107da3c1477c83032aea56ec277861b0719003e00480011b8200447088049199a00e406a80730e0e0f940074049800e3bec08081ee807700240038efb0002370425d8981027100ae0008dc1034607ba004c0071df600241ef83d71df23bf4015835f1ded00ae78080071df600241eb8efd07c63c1477f80011b8200ac666803920ce1c243cd800308a20c0419183ab07620e046ad8981010a39740e8902700c23ba4775824f278a3af2015c0071df600241ef8ef907ae0d9c77e4009809e3c140248ef5036a3bfc78080071df6020c0008dc100060024666803901aa419c046870d04ee1d6c8138053007607446ad85371cba3bf40ce876f07923bda004c04f1e0a012477a8f010006022c004807704da09dc775902700565a6c781402b80023704780804f1e0a000c0248ef50116002403b8277204e074472e819d01f6075470881b51dfe004477e85370f1600ac0f28ef680133bfc0038efb0002370402f800900c6384477c80791dfa0d8c77b8451075a024a03cc06300f101de0278f0500923bd40da80071df6020c00187fb0eaa014c8358d5a80a706d40008dc10022068c0028077217a3baa027c0491dea06d477f80071df6020c0008dc104f6014c77b804f1ab600fc06780050272023602e808c809f012477a827b036a3bfc0038efb010600046e0804f199a017401c80d5011b40f4833404f80a63bdc0248ef504f63bfc1b18ef900c6013c032c3c91df9013e0038efb0106000c06e8537009e574a02bc0652371014e0248ef504f606d477f80071df6020c0008dc10022114401a8ccd00a6017c0048e11011a356c02b8093800e3bec18080011b82010c00883230f321e7c3cb872b0712047425b819d27223972046c3b110f1014e0038efb01063bfc0248ef5036a09ec01a8ccd00a6022e06e80a880a7001c77d8083036a09ec01a8ccd060200046e08451008641a43ce8225064500d602e80d5207a00d2024ceff1e02001c77d80011b82000c0eb804907de3ca477480531dee010c22883010116333402e80d5006a1c1c384870b0f2e1e6c19183b11ab602147878f05088a215c0d881b3084d022e052804880af0eac8d640539e02075c001804907de3ca477483c91ab609447758281216e3c0a024ceff000e3bec0008dc10022000c77e800501ba14dc6ad8049199a00e401b90671dee1c3c027c0530f8a019404a4049800a356c77f8efd01ba3c040038efb000237040278ef903f63bdc1d68049075a25e2027c003010a3c3c78281d7000e3bec1fc80c91e520a047748eeb0c9a04641b18ef6800b00046e081a30009011e4b88522805f171c7eb4021896e0ea2003c0011b8200846ad804f078e3bdc1e28efd000e397407d8003012600046e08eff0022011c017404f8042356c0018096800f001c04640498f3a1f048a8400780923bf40108d5b06fe420c66680d9000d01260108d5b078a4d32010ceff00023704008803f00423a1406781a3009e001478083eb0092397426585271dee1144ab88e1101f2476c43c852f07564cc420386b122f101260108e85009e3c040008dc10346001477f80fb036202d40ea80490e522dbc0728ef70eae149c3a0845480931d6406d40219dfe022c0008dc10022015c66680cd2172008472e81a10ede012400280df1ded008602b8ccd00223bfc07b8ef921721c343ee87090f361c1c3d1837f00423c040008dc10996029c2938fdb1dee11a422882ff229e0d44258832707ce0302053c37f00ae008478084cb199a3bfc07b8ef903960fd406680011b823bf400281a5032a55c47f480a71c2103de1bf805700423c040e58ccd01ee3974265819681ef0c440008dc1034204c202bc05706ce015c1b18ef707e63bfc0008dc11dfa00141d981a11cba3f84708808d01a60f6c237810c80af029477c8eff000237040088efd000a034c0d081a51cba3f8470880a701ee3c04298805681ef132c1fa84c91fd1029e0008dc1002214bc02b808d9e02132c8da405788e20f640e083e500ae1ef43ec8409080a12cc3008d1c809f0dfc01080011b823bfc00880cf036e068c299800503c60db43ac8ef720c642bc03c4021999a0334003ceff1df6022c0008dc1199a00e402e80110006008477e853107b601ccb2387070e1a1c3c3d1872f0f5e) (ReplayFast.packedGroup 6 0x4446c887191a65011e01383ab0c02100402086170c2a14bc234869f09e6139401486490db6011c291928b096e014c0ee81df03b6016c120852b18b207440ea82e7183e044460c405b87ea0fe46318c5f0106018c18188ac80a711a436d852f008e148c25b80270756192494586010802010430a86110d3e13cc2728029185253641fa83f918c6014c62f4047804e0eac30084010082185c30a86110a5e11a434f84f309ca00a43248c69008e30ac29e80f10fea0fb41f587e318c23194aad805386064a24add40478a5e07740ef81db008e0fb41f58c6118ca0c0c0419064808f10a494280ed01ce312c6008c1700ba42e438580d0808313cc34f88228053192436d85d70c1e2f0c014928b124631aa014cc710c8631a2013c4e509e61a7c020802700b601ac2fb860f008e1a3c5e14027804e00a402080ad0c9223c4054885f26822fac0298bce80b7009c02084e509e61a7c03585f70c1e4d045e1885f10ca1a3c3f187f92ab6016c0c8897480d7009c014804100d617fc586406b961a2bdc029c68f0109009e01484e509e61a7c013868f0bfe2f0c094860f1441009e0148041004e2c34023c4e509e61a7c2fb860f1c962f0a013d221004d00a60238041004e014c05886490db611a4297839904c600a419b868500d6479c0458b4280a7442402940b196161a3c2ff808515e9014e0138047015a2c64020864909ca13cc34f805316221a3c2ff808515f502a605684e50d961f8c054955b1789014e8d992210c162e441d140478082009c272861128c60b3442f88650f0e1f243f187f92ab6016c058804716f61cec4ba4047a4422b52020c0270c92139436d856d066a4e4c02991950ba2488c31e8f930d0a010405a861128c6217c43287870f921fe40588ad90c2213cc36d84690a5e17dc8208047051d02d62e88f930a9a1a1432486db2726465431e833509ca13cc34f86cb08d214bc05a85c110be2c542fb92b71036011e1bf8c710722011a05ac6492726465405b404180a6488c01391952726192427284f30d3e02d40208189211e02de3078f2a80832f1c5be85f70c1e010205ac4690db614bc2918649004e4e4c02991950c7a488c2b684e509e61b2c308946318e2217c4328b89109a1e1c3e487e30ff217dcaad80b116fd014e01393930ada02b458c861128c6217c43287870f921fe40589393015a2c64a31885f0fc6556c57d91ab15b9009e01384f30d3e014c5dc901880a71394365885f01522b0a013c0b5158a014c05b889b004d02de9118aba80a702b446e80b7016a2c640138053166d009e27284f30d3e126c05c87f510be016c29c86df0c962f5401340b98f9257a444440b7815a13943248b610dce1a3c0948a34815b1394279833080a702d42729545016e0624aad908f0fca183c41f80ad1632014c5b340b789e60cc45a640b589ca1844a3182cd10be218443287870f921f8c41f87f92ab602b405880b5169a2d84aa28b36816b184427282cd28c6217c3c387c910ca1fe405887e32ab611a455d9223168a3e6c05f40b189ca13cc24d842d0696115c8e0853a815b1a7c25086b881573cec0ae815f02ae373474c875f1c3900966b8802481531a3c88840a7867642d2052c06d290d02863c18c732449027e2e6855b2621026e2c49106812f442422340958b3e089a049c11705d90246273820a811b0dbc1a2408b805a02da002c1d50009021e27484bc810b1b3c69140798c0202ea03bc601234101c62738d1480d7158405c4065a20e1b242a5854506e22f9a025c40100950186162821505dd017e196924c80af0cfc73f92948047454c01140558c2250a2029c33900a50146144805080a717148b5404f8a9e088c2c98471058d012668c922d0b7900ee01d91f880870f4c15b835480831a445e1403b8b9e47442a08ce92a3e199a01bc4eb0c1220d2015d5191161009e34f84f3085a126c365869120e6220c1588853178640d40da80dd0fae0f7413d964f08f9008e91082c08027088c0004011811e3042007c54f06ad00261ec818e800f03846a880ed1da23b3c1d783d701d2032c0208009001e1c5c3e28006801f03846a880e91cf6032c0589319012236e40cf80271cb500267688ecf075e0f5c25b931b0f2e1ef4003ced31da234ec2024005890656e2001c4a900290006001855d0002370477f84510022001466680071df6000c01c814f01e63bf2002c51d000700ac0048ef9000a3a140038efb0002370400880031dfa003c7e98ccd00720364009400f80063bf40158ef9000e3bec297800f2106356c06983af2c15003e0018efd000e3bec77c83df00463332001c02b00123be40028e85000e3bec0008dc10022000c2978eff001e05ac66680ab1ab655d41e487a91dee1f749244003805600147428009000e3bec77c83030002370400880031fa6333401c8eff0156356caba80a107921ea43cd8ef70fba25e422883ab09624f14107402b800a3a1400481c7000607cc77c8eff08da3c040028e850012001c77d83df0a5e150477e8023199a05ac0074023800a3a140038efb00023704008803901b200dc0398ef70e1e1f1420283ab075e414c6ad400f800a026c74240099df2384401180071df63be470880092aea00046e080f9000e3bec18183df0022000c3d287a90f6216841c5931f206e58247808e5d1dea021c78782a12551)) (q (ReplayFast.packedGroup 6 0x1ffc3b29265046e08ec111804b1239014e561848f1425013e024804700324c0c7e694710b960164003821305721aa43158db30036299414d8ac5052e138c2008079104a209c3b2823b00964a7c4c2404b80da012c055404980321aa47e69471000e18ac6d982b900b2011c02493030b962c3c5118b17127e088c0f48239069201b41ba804ba8d60f4a00dc047160a0a5c00c93031f9a51c42e58047000e084c354862b1b660ae414d837900362c049aa88070ed208dc1118a1a803729644bd8bd7044636fc77881511c1d001e027804b00323f34024801b08ce05a402393030b960de414d800703e20e6c49b404f80323f34024801b08ce05a402393030b960de414d800703e201641cd892e8097011c00c8fcd2606172c1bc829b000e012400d806308ce05a402c947114ca07c41cd8647077a4a043478217185e012a00dc00700b20064a3880470536012498185cb06f2006c027805b00ba014c035894f00ee20943ff8085063a24e2042c95926aa256a035c4a915b62b5456b848f14290176035805d129612a4597406b929a12a4598405d925e12a459a848f1451016e02c80192606172ca38804700b62d3c5aa8a2d091e2d4202dcad3009e006c003801928e2011c7e6829b00924c0c2e5837900a6114418e8a5912f62f5c1118dbf199605a40ab8e0e80a7337c77682311d95013e0038019008e0a6c98185cb06f2267200dc0070032011c14d93030b960de41de801b1339001e00c8fcd056e001a00dc297010a0f32003c01926060da4885837100b201242e59471008e1aa4233804f000e24f400d4007809e017400c910b00a60124233930306d20dc402c9471008e299414d85cb0d524d240038bf7287636cc02d8b47126e24fc025892e809f0064885930306d251c402386a9009e4d246d3806a809f006402380530d5224f4027405d8032442c029804908ce4c0c1b48371008e01642e594710d520a9c59c8db30036013e14b83bd084a013a029c40d2b55006e89e8a65053607c402d8b47124e24fc36882e1106e25f44018939125e302c49840078bae012400c930306d2442c1b8805928e2011c14d85cb06f21aa4552934908820e8402e81f11b4e18ec00d927f092217cc290902700d6016c003821700a501ae0f8817d052e028a00dc0190d524c0c1b493491b4e0124233910b06e2011c14d80590b960de4a388db3005a006c09f828920a20bc403583bd079a0a5c6aa808589522c12035d10b0536001c0358eed1b9635a47338f171e5e07e43a2406b94ca44f46aa800b042e11445c78b8505c1001e0038eca80b3012400c9303090a006435480591f9a36cc0b494710c564c0c2e5804705363cf41bc806a80b70e9474d8e1f029a373a02cc01926060164024848480b307c402d805907a6011c1de405b80323f3415b801903e2012498185cb06f2011c91283d300b61094490898b12ba088c6d28e8708a23a3202dd22500b60064a3881f107a62d1c89e80492606172c1bc80470d520a6c4c380852502085c94f88250ca2195430583ff0a6e4acc1ba8179050e0c5424093d112ed02161e98da91d2a32c46fb8e9b184203e408f92150e561c34b03405b83e201641e9893680b3006415b8fcc809300647e682b70091013e5828aeb1446128c0fb404980321aa402d893d26060d841b785cb06f251c402381f107a6013c042804912da248402c898a810b26144b3891d00b3088c6fa8e8d08e23a22024c04f010a084c00c930306de1aa402d893d03e20f4c1b583610636172c1bc80470bfe15dc40287ff0f9a209402c8049244a44f4045893280b33ad47598e8b197237f411984710ca616344b4404f80321aa47e6808505560c3c02c821326060dbc02d893d03e20f4c1b5831b0b960de4a388047084a4a041ce85ff0aee1ff440287ff0ef620243e68825009e02a4912804908f633fc6f4906f01aa04840d18d82815344f4045c08b126101262ff8577100e1da44be845d044601243268236809f17fc00c93030b9624dc29b864f0c1624ec48890130d4a0b8c027408b9112126c49b408580324c0c1b786a900b624f40f883d306c2172c1bc80850c8e0abc1ce4085808e0a6a02dc01926060d841b785cb06f251c402386a92692016c6d3829b00d7018c0f8864725020a5c10b8e5b197e213c6dc406383e21094323405da02636dc249405b80320ad47e64053930a24344dd891c808f48fc00c40418d1e392a014c2d31a21009e27284f30d3e1b6c36584690a5e192401383ab0c02100401480410c22185430b804702c6021481a8841109a214c094901b09460ba43e987510f76077c8e1805300b6061416b819f0222017483a842b08660dfc1c684d70f6a22ac391405b89e613940138601080214bc234869f075600a402086150c2e1b2c0238163206a04a480d84a305d2214c3dd81df23861b6c32486110ea2014c02d88410fa6126c042806b20ea0f040d5837f063600d423983010226593c23f8063071a10ac8d487b508c6135c471872280d7023c01340639c7a0d9c650405d88fe042c37c405b811e0eac1e08d85006a46b46804053875611a494592b900a614ac1fa83f900b6067c1e0831b006a11cc6c091ad19f5016e02d805d235239dc92b8e7480bb390c92b8e3a80b711c482b96711ce9014e1d581d103aa014c6f8964f011e06aa029c19d033e) (q (ReplayFast.packedGroup 6 0x488ca378029232a4e4c17a942f227a148c04480af0d222db463740af800e2bf4057805315cd02be0038afd0d96206c42f80af17764d045e340af800e014c57e4089a27a001c57e8b81173a2f345e484190d221a7c167402980aa2be40038afd24460224a3780550d960c7c4d9802f15c21a446898053126a00a457a40899a9e2cac27589d880ab00340528afa8047173c473400d81ea00340538a54801b032457c8007001a2bf434a86cb0a8d003604480f50046007c10d8219001a4e4c19a80552a5e2cb4962400d8112008c00f82190436001c1cb961b0ab6015c9c98335227a00344c784768047022400384ad00461132044c6590112001c68e8afc811302bc30180888193032403740af815e0324a7340558c9250bc0038afd052e551c02a8bc68193156c0038afd007634340bf90911a3a20fc0648609138d032634686cb006e2afa057c6071a35029e05380f526e62b0c4db8a7d0da201bc34d80071626447c4238b0b015e2b949bb819b161d02be0038b1308d209c4966893915e63e6c3b086092b15029e07a806f0d361a340538ae5000e2c4c0578761005e1ae4216883d10761e1c5c48a7d223e096c60240af81ea001c58980a715ca26dc53e911f04e224e47cd8af3272a4b32053c0a701ea01bc057819b161502be07a800704222c4a053c0f5136e001c34d9153005e13a458986cb12ae37ba03acfb92bf901a603a8acb22a62bb4034940f000e2c1c03e8b110d1e2c9c3038129144901d6034940f000e26fc03e8b110d1e2c9c368821703ea003c1628b23163208f411f94ff163d01a6060807d16222b2c30288d5014e00b400e830d137e001c593821703ea023c59180af063601d446880691632153c91983bf100e0dfc3bc93670be501d61868acb163e01d408a8551077d03060038022817f06b409e40bb86e20db48b540b9800e07f205bc223056a000205acfed21d102b65908a2105ce2a02052c5cd0892484a03bc2f3018a52a2017c02f014a2b72017c077005e2b6c056944b15ad02b60178adb015a4e4c55d86cb003e084c3468103135d02b656a80ad014b02948848ad681633e3c2998eb0814b01dc0178adb142a1b6c5c382e4805f001c0178add016202d42ad80a515be44f468e8d0d16ed02d60178add15be1b2c052913d15b217f420d402f805e2b5410b80b6805f2b7c0528ad3005e2b5c2e68a152bf6088c00082d3016a24c205bc0a5000e2b7c365802f15ae153c89e860712ed029601d80b115ba2b540178ad72926174c2108a150a86029473140b195aa181c017917d15ad00be017803b15aa442456e800715be1a549f9806915b100be058802f05a624c450a800715be2b4c05ad493159e3a0c53a40b1815a2b549de8213281a0c6c56e85590d1a001c56f86cb00de26bc9c98061157502b607a8adc80cb01fc682403580ca00d2054c0652931028e14b8b24813f3dfc592409196264e2456f408b800e0bca041c00714c1020627884f5149101fe79f82331e2101f603e88b92c6a2204b0d88f311be0d3c44a407d867201fc097812720663ebc21d807c80ff0ce429f931480fb3b7c2c140798bee516a032c06500fa020403c88cd0c06001c46c8297212220f43b9825f0426085c03f407980f221f203fc01f117901e600388d900fe019403c88bd003e00ec10988b709ca020c2fe81a7118d020e03286cb0d1a01f404093ce80f3181c032800711b2424441e877300f101fe032821f0426226c346807f010601f404082c527be1b2c36786cd180e305446c88af118e0e7c2298e4c80cb01fc041807d10fa019443a8091113e001c46c86cb0116233404f80b103e222dc27281dd03521d3c3a4875310321f8436c80a30986309c60e8c09118e22bc1cc84cd1779022e048889f11a602b443e800711b2020c04091d70ee2204c2f188c70ef220b43ba88010c061b2c10b80a90ae609d40fa84df0a9a182c045889a8163234c01d809f201a22f4460807929124d52056d2231179027e048889f11a617f43038609118e22f404f889a8123019443a887d11a601fc041807d09d2045c0d5874d0e921f2c3f09293237a229c457914b03e222dc0ee84a92926233414d82971d350196442807f000e236403287490f0a20ac448406590fa01fc03e80ad116e0194089812d035613a444f4065910a234c16986c50d5623041118683000e236403e82bd05e602449a88d5d21f20192056c00711b2234c16988850102224404895cd0f1e219c3719107114d02ae169806481531a3c9b640a3810602042fe85e50cd61b62048c2e71121022e65388ae810b174c7fd407980fa02040874077800e2b7a038cbdd04462972036c5ef231e17ca02dc9a7083a016a035c22d055d018e6b995b50a8901761fc91830b963f8a02dcca302be380a02cc2e705c9014e36582de808b3e547cf858d1e19006618e94770121001e02282b500321aa402286c10552001a025c04707d2012c0a88702809f1f7c39640479022280c11a82331b69001e00380468093153c03840079096001a023c00702de011c1b88b74808f011400c816f056e1aa42e58315008e0a6c49e8049133a0abc1ca893300970fa49834049803244241bc4007803254e4003401b83ba035cad3400780b20064a388fcd008e1aa414d800704260ae43158db30036012414b804f00a6100403c8825104e) (ReplayFast.packedGroup 6 0x6445c3805389363da2013c01f144e28349f680271445002600f86c900a644249a885d127da002400395d7223e00041118a230c46289a019c2971445002600f80690d9200cc1b8836f06d2022c2e893ed00a61b143559351029614bc00380011e923d0c7a08f470182002480b90f908ed00268d68d6d076600241118a37146637e45174033803e01a436485d1003e441c029862b057600ca034c00705e6007c03493ed053501a600f8053220e01d415d8069028a35cca6f4075803e3c8c1de85d31e9901a65279267225d014e00f800727da16c436282f30d060af414d806100a6007c0bd81710155018614d8007223e085c763805f852e1c7a02ac29b017a0e54064405399ce3b5c11a8f22801700545c3916f022e002a01dc4a309de3ada015c15d0029007e00f806900c100a60619024803f00ec02f802f005201e4067803b01521a44003802b0d96018405d8053018a158402a8213042e464c00f40558d2221343f08fb300aa08f4217818904ba131202ac6d90ef227b47d98055047a01d203cc00705a200ac0178691007602a430780cf00f2209405d8650815f03741e7403b805e03dc05486cb019e1a4436c878f10361df4057803a81ef001c01540af815e018476a826b2b9a03148c282d08153182402a80a90c0e007a054d1130152069c301805e817f2b9c27a92fa817303741e540b7aa92346204dc07d013647d421b80fa8137026c067801f018a1a3c00b80b7017e02e436580f6817f026c00f80c50a9e005c05b80072c5a033c05f8b6481f704b41ac40459f0a0114aeb40f7906a20048c3831b0b7902662a2809901e103d60f8893b04aa128c09a8dff2b6a3ada079c02308c1029e01180a681e312dc29640e7896e14a2072c4b7032d0036268800c81c3134c00640df89ae003206ec3990019036e282800c81b310fc00640b5a6fa02d200cc6050031034e24d80d880fb488c03e400981a6002206cc4e10559034624d8464819f033c2758028819f015400b802909d200ba04ac371012903367c684711c6d025621080ed0d9244c41b686c10d02118ca498367014a001c1699127028a07c417980cd1c6e37847c08f8d1ef23ac42288094819b447c69b8b87142e085c24d8ee681933cc473284bb1e69007e00f8b1080d3007c03440b9803e02e203ec01f00f9031600f8b188183007c22c40bf803e2ae205dc01f121102de00f9204815f007ca7640a9803e508204ac01f233101de00f84b080df007c2594067803e12d2030c01f1509017e00f8b2280ab007c565403b803e2892015c01f164d00a600f89be804710e4006401f8046017c02a8029007600ac365801f04261a344dc8b1704ca42443018ac5107a005c6d0802e8047015400f806f000e008c2e7807680bf00ec01586cb00aa007c109806f0ab6001c014868d00a24804011831b137201845624051852e2c5a01dc055003e00a403781ff016e00ac9f0883b171200a40378055003e08640038a6d0076008c2e780be8077512c511402b800e289c02a801f042600a4003802b0076028c58d822321424f82015c00700aa007c109802900de07fc10c80af0ab6586c536802b0152014411193e110861d9c11b80a32402008c2e792ab187e357c12c8dee80a300a458d402b80521adc16a800104462c6a014c05500de007c9c9805f249a00a4037961b015e007c10c805f1f32014451f924d0636084c2e29543272600ac2b088f900ce18d431b8289056a0a6ca7280bb1d8a025428592670a95019e03780af2c36017c00f82191f32014451f924d06361714aa1802b2ad616e41b1801f0432001c14d8fff29e22e1c50b806722dd00ae015806e817f52a406282e31ffe0a1437040af8436007a054c1252279029e267800c81432ee45664095800e1adc34689e9082602fc3658060811f1244044c3650a91015607a8054810b045c949849f02c101d6110800c80af3d5c7a884bb1cd500de450854a802300dc03a805700222b942a78607000e2bbc10b82ca80af015c55e84eb1361015e02b8aeb006e22a404280172279015e0088ae5000e2bbc01b91090c462b9a008c037244600dc0528aeb00222ba40038aef0bee1b34451802f0d22015c55e84e708222064380807500f2217c30785f7057e05b49ec829524ea4e1c13983830bb6100c0e180a880af015c01b4011806e465455e8037014a26c404793df01120a6c1ca8010811f17448e24089806e0294575800715de1b2c1098102806f2bb4037800715de424441f808915ca1b2c346855b011e2af401b89b0811f022457293931a1a2b9ca258aea81134dbc3ff935515ce442407a8aec80eb44245734057814a2bac0038aef005e1a44280805327262b9a00bc0a100ea03d402a800722a60cccb1a939323d61ad410c821b00ae39fc00b813706323f5203ac73b018248848a980070a4604ac16a84ab03e23a92036ce351d5e054c67b40298ab600a202ac0a71439014604a8074805301b402882431fed0036006910900522bcc02a800715fa1b2c57a84b9001d015657a80291366003404486810f06015457985d325e6286455f82170446023c6ab93511abd0226006900900ab00a45798af515f2001c3118afc801b003457d4029801a001c57e86cb00aa00a44fa8bd100fa0a5c2cc8b830d22014c58c9393169a09941099192805301540038afd0ba2)))) (q (q (ReplayFast.packedGroup 6 0x117a04ac4a9005d007e04a801e814b029400f405d80ba007a04bc097003d03062d1801e817f525400f40bba856007a05ad01f003d02ce9c1801e81574dec00f40a9a1f6007a053d00d003d0276804801e81071b0400f40758d7e007a039c6ad003d019e2e9801e808b172c00f403f8ba2007a015c01f21f6398a012c2b90001000e0198025225600ac01f80031bb6019c0228f7280cf0dbc7c4404588a200ba01fc6db007e537436d802d002a01d46f4402b8056011467f8f3b003e08d47ce85cb08f64d447724045803e44ac0018f3319e608d41198ee11e0e44249a8402ba25601140018cf300020ad40154003805a1b6c00194dc808b44ac016852f008a01ec0278f851d6a1b6c016801503ba45ba027c0ef0169011636d802d225637a467f8f852862391201cc2b50001009636d8025007200fe1798f8480731b6c00082b5003e00b401c91091dca08b49a9822b01663cec00e823520a233fa01cc2e31f3a007c2e58ee51e1a08c41178cff1e760da407591610089009600082b7004900ae00f8ee1046a08c47998f071f12172c9a94025803e00ac01686db00020bcc01c8025010605440ab94dd1916127c50b86ad21f60da422181cb014d009617980151bb603e40268f73009e01bc3ec87dd0e5e1c34a829037013a39c40128d7b007e01cc67980e90411013e00f846908e211bc7bd8f8707f24424896404d88a2047c027806680731b6c179804d25a200547558ddb01f200e4679910b208e35ea01cc6db05e6013400a8ddb1d564b44211803900e6038c386404d82a205546d7402b8db602a405582f3000200ac7f08fd11c62364402694dd08a238e2015c6db015202ac179802d005635cc0e384690176020c6ed8cf300de00e43ee870d00e6032c0f640bb803e00046b986ad220251bc36d801529ba4424ad680bb00ea322a05dc15d1b8608c43158dbc805700b47188d9100563272055c01f00020ae485d875f1c12327411a8231221238749a98e128153007c179802d000202a415c80ab0176566c07f9117292645d414e85491a6e33cc77082351e6502ee0168dfd1c6232740af80148157007c00090b322e244c47048e1d016608bc884822d1c2502a6054802d05e602ac05d854b1a6d02ee0838eaa8157442c00a8e311d56376c79e8d3f120502a6179802d015233cc6458cb902b60052054c2f3017600b40548f3d015502ee0af815d1b5d02ae00a8eab1bb6108c73880390362067483e8072815300b471883d30029029e016907e8107020c7188fe10ebe33cc0ae8dda810705440ab81551bb633cc85d8eaa80ef01cc33980768103007c011845f0656026c884805d2b52029a03cc03301e501a66b881cb01e1018627980f480af34dc1724053a23e0b9201ad109003d00ce15b8000805b007c1698000804f23ac7e44021a926007a009d07115fd0026116822b018600b40a440018116007c030800100d22b9c0098009004206447a4849b005d00860048061000224ec030800100d22b9c00984a31e910026030800100122c02000c01f220e007c2c380210026001c01993ed0002191448f83fd07f61232000c0330042161c11680010026002400380792b52009c17d83f90a5653647a78f491e8a44b40d78e9f04f20f8c7a080351e9a0da467340278b0e00cc03c95a90042004c0038027246e18fc7348f451e9612ec0704027806601e42c380130102009c7a48e2308de3d2a013c021045a000413c95a90012001c48f82f906ba44b40d781cf03920c4c06f8057004e3d9c7b68f611d4a0da41f18035083d009e0038053004d02067158f6f08de3daa03cc0210b0e08b400080130012001caaf863f05f601e2019c5870102007c01080130012001c9f6864500660dcc48f83fd01550206040801f0042161c11680010026002400393ed05f600ccaaf83f91e9a53641b28cae8103007c2c380130012001c04093ed0066020c0548f671eda14dc1b28f64815314cc29a8f6906ca3d8a041c01f27da00842c3822d0002004c041836906ca02a4055cf4b20aa3d22054c021000e40e417c829f03923c9c1198cb28107008400980071e9a3a9c0e482f88103007c0108587045a00040098009000e3d7497a85d30066557c000887b0a660be40e48ea10b1a3aa203cc00110f64bd42378e248043022c0104069a20e007a02ac2231221008600f801300123d7c74f93ed1a223d2488380210186004c004800700523d2c299803308de11b47118f43246e56e4ad480de80672b9c5248ba505ca2ea2010c01f018e030c0098009000e039c019806101163d2c010910700a5008600f91070041014e00380528043007c03080c3018e001c00480e7002600041458fb9051a08ac00e802d006227140c993ed02920d74010805480c3344400f4053844602fa019c01f220e030c06380070012039c013801301163d2a013c0812836020a009c01f000e004c0c88b87004e002469b926b0ba2014c50b4013803e009c0528007001234dc030926b0ba20a6c03495d70abe004cae7803324ce449c95c80ed1e4d01a61a0801e80c3007c01380a50ba20a6ca7283410abd009e00f8007004e441c50b402780c2001c0048d37004e45ba030c01f000e01a42e595d70ba6004c9a8806080d3007c003958f142e002469b8069003e001cac78a17001234dc00a84a31ed101d608b916e80d3) (ReplayFast.packedGroup 6 0xbcc002800b000e34dc01681f10775002e0168936800b00cc00a802f0092001480b80312c0a002a018c06500e6001c01a8c9107a6056c012839b0516560464d842b007201a2005c03f000e00b403282f30282445c02e803100d2447c050831d196e056c6444005806600540178049000a00fc02a802114ca00dc0e3800a806f00d40258c9a801700fc0108a6500ca0154039802d006a56b40a0911700ba18ac0258cef008e11440134005807e01540108073000e00b401a9379082a143428888eb006e191411680510282445c002862b2522002c66e8ccf045e330a028c007006a329464b8051013e028a025c03f000e575c88f805f042e0202024c0210535010e88b8030807300fc00395d7223e0124050402f80420a6c0328133008600bc03180390095018e0328063007e00b401280210152001c88f805f042e03c2017c02d005d010e099804280c704cc00382f30129015601680ec802b00cc234806500de1f6439780148077001c016803500aa333c48f91350076335a026c02d127500560168073000e00d41798015009a326cad68ccf00aa24ea026c007005a005417980a908d20194099903719560134047919f014d013628880e501b500ce003802d00ca0244015801b05e6018c00a8089002256d40198c9b190e03e4238804d19e20d846774063800e0bcc032806302660254034849f142d0256019839280c7001c1798065005a018c24f8a17193600cc6b9803080c7001c179802d00c601a464d4089800e0bcc032802b003600b400a8cf7002211bc2368c9b19e235cc044402b806a019c210802b0a8502460168023126d020e69b8a7b054643346c640818ec648ca03ec69f09e6034c06885c106360ffc43083750faa468a032c065053601f401c899c80fb00d494b935326a23364671824f198d01960338d04802f005c0324079802e03ba03bc0170129002e00b800a8007005c001406d802e0242020c017008101ae00b913c80d3005c5c3405d802e43b202dc017122900fe052803f003500f62ff8d1e806300c421e8dad02ba32d2018ccf519b63ab200ec0171d8608ac00e8031068e446a01dc09f1285006e01a8007005a006c00a802d0036001c4a1893f12220b9449d401b8116006c0138117000e45bc00d8027022e044c0a580a9004600ec1c98cf51ae60564756403b804600440a5814501ae38ca017c03511d608b2013c017005d008e00b802f093e004200dc29b0152006c6e88f3f000238840aa81571d3a42ec672401b802e02a41e68395093e00cc6f5400d80e608740064017800e009c29780cb0136009c2978081004e0bcc04d8017003650f402d8207004613c42778aee8037005c013809b142e13bc03c4017804e0bcc04d803b01e6000400b806905e6009c04d803b01e6000400b8a170296128c00d8eb6802f50f400b805d00d900ee01382f3013600f40a5933d007650f402e83ba8077026c01e814b267a009c50b84a30076006e00d8e46807b009c1798069002f14bc04d844b287a3e2c757805d19ee035402d836b08ce3ddc000803d002e01da02ec37106da5304041405b81623e32013c07d1a6e009c2a5809b00ba020c06086810002117c1b6805b00d300b400a405d80fa026c50b80351a6e009c8fc854b0a8a01741b5820706e2119c01180050132030c14e80ac804f01f469b809b142e00d4067806908be119c04e86810d12038c041817b004a0ee4475802706ca01aa053ccf7193642c4643407d81360044179809b00fa029c00b800108ce11841b580ba802f005c04d80c506ca019c94580bc818b020c340845f06be03347c040a785e6029c2a2805d018a0dac04d80c11f02000406640c585e6029c2a2805d0136119c22f80010d02008c0418099018642dc01a8371015b08b401282ae80bb026c1af80c500b9029e01a8541019e02f41f680c680fb01f401a80a70a86032405680e700d20dd2056c0350a8603240348c1301d20dd2053c07d05e6033c03480350136117c01192f9074e031c05e407d8a96026c03e8081874e01e203ec02d013600d499e8a7b0da20bcc05e808101ba10c40538a61054601f2053c4f524da27ec784407d8136298403e8035002e526c5ed8be116b2038487940298c1602b4305809f014e1b6c03380210cc20d0c57382810052575c04f8f8f09e62c02056c06727a9027e04f8611015a019c51140f1997e442c1b8836f06d235447688ecb23be3b3204ed4c1013902b604f86110c1600b44888a23014a197c50e83ff0d1e02a405a93d5002246945098a1b0946138c158409f8c3218442c386db015a2c7411182f3013e2a0c76a877d0ffe03d478581ff01e103d63ff803f01e34d5458740ad8c32029403380f5161a1a3c2a782230db62a0405682a301e103d636d860b00ce161cafd93d5004203d41a186dd0052088c78a40f580ce161c30595fb0686198413e82810be256a414840f18d3a1b2c164877d0f0220c4407842b0b260d24078801108ea10c4216846b005e392400080f281e302cc276832e80cb53c403280ef802a2e1c2548d3680d300b40f8803308c21a04079809b000e020c03481868003566c00040eda17e0002073c177000101d603a800081c705cc00040e189b213745ac40df89e634da06ec22b045a00c498040cf81363202065c02d03e103261fc80c781360d7489680c58876)) (q (ReplayFast.packedGroup 5 0xc1b78045004e2c5c2008ac5011a0dfc00a860f162a02e404989b8802b00040228a1f0d420dc400280270dbe217c3f18815256252340578b148027006c022852f0026005c5734013804e027c20b801080170004016801b06d20114002893b001613cc0068010801700b4005400d89da13c406c80b2801737e449f40058046001400e803f004e004401a8417013e2c2a002c03f004202fc36d8b0b00a62c3a000c0350002009c026803f001600ac00080130db60014348802515ce2c2c58b8a1f0bfe1a840068ac526f213b406d84db2bae40d2006c03f1616052c00a800d042e00640ae907a801b036c00640258016000450f89b9010a45a46c3400b8002004c005802500422b9c0138b01005300a420b4025804e0004580803f0026002c00086cb09522c2c58b80871371005e50f814b08d20182006c0d90019002e02680018026001404f8001004a00ac00580270042005c0084025805a0074017893e803b00fc0168938802f138424d807c80030014009801d006200ac00b802100ce00b436d802505e600046b995b5006e056475880331d7500de36d8de11bda00ce06f8a16804b00140188067006608c401b89fd004a0f5201bc005006200ac06540338042019c0198e1702ae3c42019c02d000235cc6e281591d1d00c6011802f0c0e085c011809f0db61c7c125402f8d3a027c2ff802f246a209441387ff101a0b74932402f846608d49174023807e287200ec013003a027c05b401d807e004c00e8b0f00b229f200ec00500ce008400b8023005a088c00881350039005e03395fa8027004c00b401d80fe38548248146802f00fc0038b1280270024003802d0a9e009c00b8943164a289c00989c100ce008408b801108b6021456680972b49005e0048007091e289a00ac02d085610bc06d800c8027250c5928021004500260038b1a800b00fc01a8015011600140338021015600749a88008800b00b401a8013127600fc0328005002600b449c8017013e244449f8df90a6200f200bc013000e00b44a14015800e0bcc03280050a5e001c0168079002900260048005005a0194033802100460b0c48b849b00b5005600a806719f10056032803526a60024002852f005a0e3c6478014801300142978007005a0194179807b00f200240278cb50a6614dc67b8cf32b6a49bc0544009805a001c002852f05e600d401780670042002400b402f805a004c00380050a5e019403c8035003601d4ad68015807624ea009c00500ee0192002c03f000e00b401a803300e60084002800b002a0bcc69b95ad199e01c40178cdd045e2c240098b00805f001c01682f3053a0e3c0214015800e) (q (ReplayFast.packedGroup 3 0x24001c03f004e00b4003800b0006286c49b800d002210b458486a10d962bfc01a8b010a9e020a006c003000e286c58480bf00422c0402b8b04801700fc02040098002007c002c02d16ea0002001c035000a000c0044005800a002c0108010801700fc001800a800b000c002803f0017001c5928a27091e2c4a002c03f004e126c0018007000a2b340368b130c0a091a002c001015602d407591628007000c00286cb0a5e01ac007400380060084013800b005200d4573400b806a0132001c00100360da4002800b00260034001809f0d3a37e436f8861101a346451140038002006c1b4800b00260034016910b06e2) (ReplayFast.packedGroup 0 0x200140014001800e0dc400040078036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33333 : (runProg 6 (evenMask 217) (s33333,get4 s33333 0) p33333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h52 h64 h84 h90 h91 h94 h100 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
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
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s33333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z5040 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2044,Z6017,Z2044,Z2044⟩,⟨(R u62 Z2786 62),Z7199,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4116 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5517 u32 32) u93 93) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,Z6735,Z2226,Z2226⟩,⟨(R u121 Z2956 121),(R Z7409 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4736 u78 78) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1666 1),(R (R Z5633 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2426,Z6875,Z2426,Z2426⟩,⟨Z3335,(R Z7594 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z597 u108 108),Z4887,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1873,Z5765,Z1873,Z1873⟩,⟨(R Z2610 u122 122),Z7017,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3577,(R Z7780 u52 52),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z924 20),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z2073 100),Z6307,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2849,(R Z7246 u52 52),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4432 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5557 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2248,Z6761,Z2248,Z2248⟩,⟨(R u57 Z3031 57),(R Z7446 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4810 u91 91),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1733 u36 36),(R (R Z5649 u32 32) u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2446,Z6896,Z2446,Z2446⟩,⟨Z3388,(R (R Z7650 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z4965 u78 78) u91 91),Z657,Z657⟩,⟨Z1919,Z5796,Z1919,Z1919⟩,⟨Z2647,(R Z7064 u108 108),Z2647,Z2647⟩,⟨Z3641,(R (R Z7849 u52 52) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R Z5468 u91 91),Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z6497,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2874,Z7277,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4451 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R (R Z5601 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2318,(R Z6796 u28 28),Z2318,Z2318⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7497 u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4836 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1756,Z5723,Z1756,Z1756⟩,⟨Z2489,(R Z6928 u108 108),Z2489,Z2489⟩,⟨Z3443,(R Z7733 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4990 u32 32) u78 78) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1950,Z5822,Z1950,Z1950⟩,⟨Z2693,(R Z7097 u28 28),Z2693,Z2693⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z5493 u91 91),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6641,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7333 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4556,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1472 u30 30),(R (R Z5617 u32 32) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2360 62),Z6832,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3233 u64 64),Z7534,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4867,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u100 Z1847 100),Z5741,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2544 121),(R Z6972 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3505,(R Z7756 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z779 u32 32),(R Z5017 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1992 7),Z5846,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2741,(R Z7143 u52 52),Z2741,Z2741⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R Z5054 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2055 u36 36),Z6041,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 (R u22 Z2792 22) 62),Z7210,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4334 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5534 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2233,Z6740,Z2233,Z2233⟩,⟨(R u121 Z2963 121),Z7416,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4743 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),(R (R Z5637 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,Z6884,Z2430,Z2430⟩,⟨Z3352,Z7602,Z3352,Z3352⟩⟩,⟨⟨Z609,Z4892,Z609,Z609⟩,⟨Z1893,Z5771,Z1893,Z1893⟩,⟨Z2629,Z7038,Z2629,Z2629⟩,⟨Z3593,(R Z7789 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5454 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2080,Z6329,Z2080,Z2080⟩,⟨Z2854,(R Z7254 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4436 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5565 u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2255,(R Z6769 u28 28),Z2255,Z2255⟩,⟨(R u121 Z3045 121),(R Z7452 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4818 u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u100 Z1739 100),Z5708,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2451,Z6900,Z2451,Z2451⟩,⟨Z3415,(R (R Z7693 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4977 u78 78) u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1923,Z5801,Z1923,Z1923⟩,⟨Z2652,Z7071,Z2652,Z2652⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5474 u91 91),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2131,(R Z6519 u108 108),Z2131,Z2131⟩,⟨Z2878,(R (R Z7288 u52 52) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4456 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R (R Z5605 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z6804 u52 52),Z2334,Z2334⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7513,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z545 u91 91),Z4852,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1765,Z5728,Z1765,Z1765⟩,⟨(R (R Z2505 u108 108) u128 128),Z6935,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3451,(R (R Z7737 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R Z5005 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1963,Z5829,Z1963,Z1963⟩,⟨(R u100 Z2698 100),Z7119,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3922 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5500 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z6677,Z2189,Z2189⟩,⟨(R u57 Z2933 57),(R Z7353 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4584,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1569,(R (R Z5621 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u62 Z2367 62),(R (R Z6844 u28 28) u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3257,(R Z7568 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z575,Z4871,Z575,Z575⟩,⟨(R u100 Z1854 100),Z5750,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2551 121),Z6984,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3515,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z791,(R Z5022 u78 78),Z791,Z791⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2758,(R Z7163 u108 108),Z2758,Z2758⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R Z5430 u91 91) u93 93),Z859,Z859⟩,⟨(R u100 Z2061 100),Z6057,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2830,(R Z7217 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z269,(R (R (R Z4371 u32 32) u93 93) u96 96),Z269,Z269⟩,⟨Z1182,(R Z5541 u93 93),Z1182,Z1182⟩,⟨(R Z2237 u108 108),Z6749,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7424 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,(R (R (R Z4800 u32 32) u91 91) u96 96),Z436,Z436⟩,⟨(R u65 Z1698 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2434,Z6888,Z2434,Z2434⟩,⟨Z3373,(R (R Z7628 u52 52) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z638,Z4903,Z638,Z638⟩,⟨Z1899,Z5777,Z1899,Z1899⟩,⟨(R Z2635 u52 52),Z7048,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3610,Z7798,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),(R Z5459 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2095 57),(R Z6363 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2860,Z7260,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4440 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5576 u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2266 u36 36),Z6782,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u121 Z3056 121),(R Z7459 u52 52),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4828 u32 32) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1746,Z5712,Z1746,Z1746⟩,⟨Z2459,Z6906,Z2459,Z2459⟩,⟨Z3424,Z7699,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4982 u32 32) u78 78) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1931,Z5812,Z1931,Z1931⟩,⟨Z2658,(R Z7078 u108 108),Z2658,Z2658⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1079 22),(R Z5479 u91 91),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2151,(R (R Z6553 u28 28) u108 108),Z2151,Z2151⟩,⟨(R (R Z2900 u52 52) u64 64),Z7294,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4462 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1367,(R (R Z5609 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2344 u110 110) u125 125),Z6811,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7517,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z550,Z4857,Z550,Z550⟩,⟨(R Z1789 u36 36),Z5733,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2512 57),Z6948,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3456,(R Z7742 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z746 71),(R Z5009 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5835,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u100 Z2706 100),(R Z7126 u52 52),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3716⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z3997 u32 32) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1141 7),(R Z5508 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6705,Z2198,Z2198⟩,⟨(R u57 Z2940 57),Z7365,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4616,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R Z5625 u32 32) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨Z2404,Z6849,Z2404,Z2404⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7584 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z583,Z4875,Z583,Z583⟩,⟨(R u100 Z1863 100),Z5755,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2581 u52 52),(R Z6995 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3527,(R (R Z7768 u28 28) u52 52),Z3527,Z3527⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5032 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u71 Z2013 71),Z5864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7183,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z899 90),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z2069 100),Z6213,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2836,Z7240,Z2836,Z2836⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4426 u32 32) u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5546 u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2241,(R Z6754 u28 28),Z2241,Z2241⟩,⟨(R u57 Z3021 57),Z7439,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z458,(R Z4805 u91 91),Z458,Z458⟩,⟨(R u65 Z1704 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,Z6892,Z2440,Z2440⟩,⟨Z3382,(R Z7639 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4958 u78 78) u91 91),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1905,Z5790,Z1905,Z1905⟩,⟨Z2643,Z7055,Z2643,Z2643⟩,⟨Z3632,(R Z7829 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5464 u91 91),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R Z6409 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2865,Z7267,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4444 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1328 90),(R Z5586 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2304,Z6788,Z2304,Z2304⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7484 u52 52) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4832 u32 32) u96 96),Z515,Z515⟩,⟨(R u100 Z1752 100),Z5716,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2475 u64 64),Z6920,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3430,Z7704,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4986 u32 32) u78 78) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1942,Z5817,Z1942,Z1942⟩,⟨Z2662,Z7084,Z2662,Z2662⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1092 22),(R Z5488 u91 91),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2161,Z6581,Z2161,Z2161⟩,⟨Z2911,(R Z7303 u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4467 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R (R Z5613 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u62 Z2351 62),(R Z6825 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7524 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z557,Z4862,Z557,Z557⟩,⟨(R u100 Z1799 100),Z5737,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2535 121),Z6959,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,(R (R Z7750 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z5013 u78 78),Z758,Z758⟩,⟨(R u7 Z1984 7),Z5840,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2729,Z7139,Z2729,Z2729⟩,Z3725⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4030,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5513 u32 32) u93 93) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6731,Z2207,Z2207⟩,⟨(R u57 Z2945 57),Z7398,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4678,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2420,(R Z6854 u52 52),Z2420,Z2420⟩,⟨Z3321,(R Z7590 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z593,Z4882,Z593,Z593⟩,⟨(R (R u100 Z1868 100) u108 108),Z5761,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2596,Z7003,Z2596,Z2596⟩,⟨Z3534,(R Z7774 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R Z5036 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2021 71),Z5871,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2777 62),(R Z7192 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5041 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2046,Z6029,Z2046,Z2046⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z7200 u52 52),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5518 u32 32) u93 93) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2228,Z6737,Z2228,Z2228⟩,⟨(R u121 Z2957 121),Z7412,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),(R (R Z5634 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2427,(R Z6878 u108 108),Z2427,Z2427⟩,⟨Z3337,(R (R Z7595 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R Z598 u108 108),Z4888,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1874,Z5766,Z1874,Z1874⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7027 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3579,Z7782,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z926 20),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z2074 100),(R Z6309 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2851,(R Z7248 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4433 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R Z5560 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,(R Z6762 u52 52),Z2249,Z2249⟩,⟨(R u57 Z3032 57),(R (R Z7449 u28 28) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4811 u91 91),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1734 u36 36),(R (R Z5650 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2448,(R Z6897 u108 108),Z2448,Z2448⟩,⟨Z3390,(R Z7688 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R (R (R Z4966 u32 32) u78 78) u93 93) u96 96),Z663,Z663⟩,⟨Z1920,Z5797,Z1920,Z1920⟩,⟨Z2648,Z7068,Z2648,Z2648⟩,⟨Z3642,(R (R Z7851 u52 52) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1062,(R Z5470 u91 91),Z1062,Z1062⟩,⟨(R u121 Z2125 121),Z6503,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2875,Z7278,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4453 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R (R Z5602 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2319,Z6797,Z2319,Z2319⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7499 u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z541,(R (R Z4837 u32 32) u96 96),Z541,Z541⟩,⟨Z1757,Z5725,Z1757,Z1757⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6932,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3445,(R Z7734 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R Z5002 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1951,Z5825,Z1951,Z1951⟩,⟨Z2694,Z7102,Z2694,Z2694⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z5494 u91 91),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6653,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z2927 u118 118),Z7334,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z4557,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,(R (R Z5618 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u62 Z2362 62),(R Z6835 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3234 u64 64),(R Z7535 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4868,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u100 Z1848 100),Z5742,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3509,(R (R Z7759 u28 28) u108 108),Z3509,Z3509⟩⟩,⟨⟨Z780,(R Z5018 u78 78),Z780,Z780⟩,⟨(R u7 Z1993 7),Z5850,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2743,Z7146,Z2743,Z2743⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5056 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z2057 100),Z6043,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2825,(R Z7211 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4342 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5536 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2234,Z6743,Z2234,Z2234⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7418,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4744 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,Z6885,Z2431,Z2431⟩,⟨Z3353,(R Z7603 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z620,Z4895,Z620,Z620⟩,⟨Z1894,Z5772,Z1894,Z1894⟩,⟨Z2630,Z7040,Z2630,Z2630⟩,⟨Z3594,(R Z7791 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5456 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2083,Z6337,Z2083,Z2083⟩,⟨Z2855,(R Z7256 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4437 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1316 90),(R Z5570 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2258,Z6770,Z2258,Z2258⟩,⟨(R u121 Z3046 121),Z7456,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z481,(R Z4821 u93 93),Z481,Z481⟩,⟨(R u100 Z1740 100),Z5709,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2452,Z6901,Z2452,Z2452⟩,⟨Z3417,(R Z7694 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4978 u78 78) u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨Z2655,(R Z7072 u28 28),Z2655,Z2655⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5475 u91 91),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2136,Z6521,Z2136,Z2136⟩,⟨Z2881,(R Z7289 u108 108),Z2881,Z2881⟩⟩,⟨⟨Z334,(R (R Z4458 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1364 u28 28),(R (R Z5606 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,Z6807,Z2336,Z2336⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7514,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z546,Z4853,Z546,Z546⟩,⟨Z1779,Z5729,Z1779,Z1779⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z6936 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3452,(R Z7738 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),(R Z5006 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5830,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u100 Z2700 100),Z7120,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3976 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5501 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2191,Z6685,Z2191,Z2191⟩,⟨(R u57 Z2935 57),(R Z7354 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4595,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1571,(R (R Z5622 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u62 Z2368 62),(R Z6845 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7578 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z577,Z4872,Z577,Z577⟩,⟨(R u100 Z1856 100),Z5752,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2556,(R Z6988 u108 108),Z2556,Z2556⟩,⟨Z3519,(R (R Z7765 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z802,(R Z5027 u78 78),Z802,Z802⟩,⟨(R u71 Z2007 71),Z5858,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2761,(R (R Z7168 u52 52) u108 108),Z2761,Z2761⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R (R Z5432 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨(R u100 Z2062 100),Z6067,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2832,Z7222,Z2832,Z2832⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4372 u32 32) u93 93) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 (R u20 Z1183 20) 22),(R Z5542 u93 93),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨(R Z2238 u108 108),Z6750,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,(R Z7434 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4802 u91 91),Z440,Z440⟩,⟨(R u65 Z1700 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2435,Z6889,Z2435,Z2435⟩,⟨Z3375,(R Z7629 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R (R Z4953 u32 32) u78 78) u91 91) u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1900,Z5781,Z1900,Z1900⟩,⟨(R Z2637 u52 52),(R Z7049 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3611,Z7818,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R Z5461 u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2097 57),Z6367,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2862,(R Z7261 u108 108),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4441 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1322 90),(R Z5579 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2267 u36 36),(R Z6783 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z3058 121),Z7469,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R (R Z4829 u32 32) u96 96),Z493,Z493⟩,⟨(R u100 Z1749 100),Z5713,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2461,Z6912,Z2461,Z2461⟩,⟨Z3425,Z7700,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4983 u32 32) u78 78) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨Z2659,(R Z7080 u52 52),Z2659,Z2659⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1082 22),(R Z5480 u91 91),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2154,(R (R Z6555 u28 28) u108 108),Z2154,Z2154⟩,⟨(R (R Z2903 u52 52) u64 64),Z7295,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4463 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1436 90),(R (R Z5610 u32 32) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6814 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u62 Z3181 62),(R Z7518 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z551,Z4859,Z551,Z551⟩,⟨(R Z1790 u36 36),Z5734,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2518 57),Z6950,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,(R Z7743 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z748 71),(R Z5010 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5836,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u100 Z2709 100),(R Z7128 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3718⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3998 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1143 7),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,Z6713,Z2200,Z2200⟩,⟨(R u57 Z2941 57),Z7367,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4644,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R Z5626 u32 32) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2407,Z6851,Z2407,Z2407⟩,⟨(R Z3263 u125 125),(R Z7586 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z584,Z4876,Z584,Z584⟩,⟨(R (R u100 Z1865 100) u108 108),Z5758,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R Z2582 u52 52),(R Z6996 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3528,Z7771,Z3528,Z3528⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5033 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u71 Z2016 71),Z5866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7188,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z910 90),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2070,(R Z6217 u108 108),Z2070,Z2070⟩,⟨Z2838,Z7241,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4427 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5549 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2243,Z6755,Z2243,Z2243⟩,⟨(R u57 Z3022 57),(R Z7440 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4806 u91 91),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1712,(R (R Z5646 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2441,Z6893,Z2441,Z2441⟩,⟨Z3384,(R Z7646 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4959 u78 78) u91 91),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1909,Z5791,Z1909,Z1909⟩,⟨Z2644,Z7056,Z2644,Z2644⟩,⟨Z3633,(R Z7832 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5465 u91 91),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u121 Z2117 121),(R Z6411 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z7273,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4446 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5598 u32 32) u96 96),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2310,(R Z6789 u108 108),Z2310,Z2310⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7486 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4833 u32 32) u96 96),Z518,Z518⟩,⟨(R u100 Z1753 100),Z5718,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2477 u64 64),(R Z6922 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3437,(R Z7723 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4987 u32 32) u78 78) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1943,Z5818,Z1943,Z1943⟩,⟨Z2663,Z7086,Z2663,Z2663⟩,Z3677⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R u22 Z1095 22),(R Z5489 u91 91),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2162,Z6589,Z2162,Z2162⟩,⟨Z2914,Z7309,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4468 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1464,(R (R Z5614 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u62 Z2354 62),(R Z6829 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3211,(R (R Z7527 u28 28) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z559,Z4863,Z559,Z559⟩,⟨Z1805,Z5738,Z1805,Z1805⟩,⟨(R u121 Z2538 121),(R Z6961 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3472,(R Z7751 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z762,(R Z5014 u78 78),Z762,Z762⟩,⟨(R u7 Z1986 7),Z5842,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,Z7140,Z2735,Z2735⟩,Z3727⟩⟩,⟨⟨⟨Z194,(R (R (R Z4070 u32 32) u78 78) u96 96),Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,Z6732,Z2210,Z2210⟩,⟨(R u57 Z2946 57),Z7400,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4682,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R Z5630 u32 32) u96 96),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2422,Z6864,Z2422,Z2422⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z594 u108 108),Z4883,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5762,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2602,Z7004,Z2602,Z2602⟩,⟨Z3572,Z7777,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z5037 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2022 71),Z5872,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2780 62),Z7193,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5044 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2052 u36 36),Z6031,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 Z2789 62),Z7202,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,(R Z6738 u28 28),Z2230,Z2230⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4740 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1674 1),(R (R Z5635 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2428,(R (R Z6879 u52 52) u108 108),Z2428,Z2428⟩,⟨Z3339,(R Z7596 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z599,Z4889,Z599,Z599⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨(R (R Z2612 u118 118) u122 122),Z7028,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3589,(R Z7787 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R (R Z5441 u32 32) u91 91) u96 96),Z943,Z943⟩,⟨(R u100 Z2075 100),Z6315,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2852,(R Z7250 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4434 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5563 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2252,Z6763,Z2252,Z2252⟩,⟨(R u57 Z3033 57),(R Z7450 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z470,(R Z4812 u91 91),Z470,Z470⟩,⟨(R Z1735 u36 36),(R (R Z5651 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2449,Z6898,Z2449,Z2449⟩,⟨Z3412,(R Z7690 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z670,(R (R Z4972 u78 78) u93 93),Z670,Z670⟩,⟨Z1921,Z5799,Z1921,Z1921⟩,⟨Z2649,Z7069,Z2649,Z2649⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5471 u91 91),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),Z6513,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2876,(R Z7283 u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4454 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,(R (R Z5603 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2320,Z6799,Z2320,Z2320⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7508 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4850,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1758,Z5726,Z1758,Z1758⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6933,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3446,(R Z7735 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R Z5003 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1954,Z5826,Z1954,Z1954⟩,⟨(R u100 Z2695 100),(R Z7105 u52 52),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z5495 u91 91),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6661,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7344,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4563,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1564,(R (R Z5619 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u62 Z2364 62),(R Z6837 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3254,(R Z7557 u108 108),Z3254,Z3254⟩⟩,⟨⟨Z573,Z4869,Z573,Z573⟩,⟨(R u100 Z1850 100),Z5745,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 Z2548 121),(R Z6978 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3510,(R Z7760 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z782 u32 32),(R Z5019 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u7 Z1995 7),Z5851,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2744,Z7147,Z2744,Z2744⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z5418 u32 32) u91 91) u93 93) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2058,Z6047,Z2058,Z2058⟩,⟨Z2826,(R Z7213 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z247,(R Z4364 u91 91),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5539 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2235,(R Z6744 u108 108),Z2235,Z2235⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7419 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4745 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,Z6886,Z2432,Z2432⟩,⟨Z3355,(R Z7623 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z621,Z4896,Z621,Z621⟩,⟨Z1897,Z5773,Z1897,Z1897⟩,⟨Z2632,(R Z7043 u28 28),Z2632,Z2632⟩,⟨Z3595,(R (R Z7792 u52 52) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5457 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2086 57),(R Z6341 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2856,Z7257,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4438 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1317 90),(R Z5574 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2261,Z6779,Z2261,Z2261⟩,⟨(R u121 Z3047 121),(R Z7457 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4824 u93 93),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u100 Z1741 100),Z5710,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2453,Z6902,Z2453,Z2453⟩,⟨Z3420,(R (R Z7695 u28 28) u52 52),Z3420,Z3420⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4980 u32 32) u78 78) u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1925,Z5809,Z1925,Z1925⟩,⟨Z2656,Z7073,Z2656,Z2656⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u93 93),(R Z5476 u91 91),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2147,(R Z6535 u28 28),Z2147,Z2147⟩,⟨Z2888,(R Z7292 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4459 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R Z5607 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,(R Z6808 u28 28),Z2339,Z2339⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7515,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z547,Z4854,Z547,Z547⟩,⟨(R Z1787 u36 36),Z5730,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2507,Z6937,Z2507,Z2507⟩,⟨Z3454,(R (R Z7739 u28 28) u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),(R Z5007 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1973 u118 118),Z5832,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2703,Z7123,Z2703,Z2703⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R Z3990 u91 91),Z141,Z141⟩,⟨(R u7 Z1137 7),(R Z5502 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,(R Z6699 u108 108),Z2194,Z2194⟩,⟨(R u57 Z2938 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4596,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1574 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2401,(R (R Z6846 u28 28) u52 52),Z2401,Z2401⟩,⟨(R (R Z3259 u125 125) u128 128),Z7580,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z578,Z4873,Z578,Z578⟩,⟨(R u100 Z1857 100),Z5753,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2560,(R Z6992 u28 28),Z2560,Z2560⟩,⟨Z3522,(R (R Z7766 u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5029 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u71 Z2010 71),Z5860,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7170 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 (R u20 Z865 20) 22),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u22 (R u20 Z865 20) 22),(R u22 (R u20 Z865 20) 22)⟩,⟨(R u100 Z2067 100),Z6079,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2833,(R Z7223 u108 108),Z2833,Z2833⟩⟩,⟨⟨(R Z295 u78 78),(R Z4408 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u22 (R u20 Z1194 20) 22),(R Z5543 u93 93),(R u22 (R u20 Z1194 20) 22),(R u22 (R u20 Z1194 20) 22)⟩,⟨(R Z2239 u108 108),Z6751,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3019 57),Z7436,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z447,(R Z4803 u91 91),Z447,Z447⟩,⟨(R u65 Z1701 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2437,Z6890,Z2437,Z2437⟩,⟨Z3376,(R Z7630 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4955 u78 78) u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1902,Z5784,Z1902,Z1902⟩,⟨Z2640,(R Z7051 u52 52),Z2640,Z2640⟩,⟨Z3613,(R Z7823 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨(R u20 Z982 20),(R Z5462 u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2099 57),(R Z6395 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2863,Z7262,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4442 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5582 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R Z2268 u36 36),Z6784,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R Z3069 u91 91),(R Z7479 u108 108),(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z503,(R (R Z4830 u32 32) u96 96),Z503,Z503⟩,⟨(R u100 Z1750 100),Z5714,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2463,Z6918,Z2463,Z2463⟩,⟨Z3427,Z7702,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4984 u32 32) u78 78) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1939,Z5815,Z1939,Z1939⟩,⟨Z2660,Z7082,Z2660,Z2660⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1086 22),(R Z5482 u91 91),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2157,(R (R Z6563 u28 28) u52 52),Z2157,Z2157⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7297 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4464 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R Z5611 u32 32) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6816 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u62 Z3182 62),(R Z7520 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z553,Z4860,Z553,Z553⟩,⟨Z1791,Z5735,Z1791,Z1791⟩,⟨(R u57 Z2521 57),(R Z6955 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3469,(R (R Z7744 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R Z5011 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1977,Z5837,Z1977,Z1977⟩,⟨(R Z2714 u84 84),(R (R Z7133 u28 28) u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3719⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z3999 u32 32) u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u7 Z1145 7),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z6715,Z2204,Z2204⟩,⟨(R u57 Z2942 57),Z7378,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z386,Z4654,Z386,Z386⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R Z5627 u32 32) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨Z2413,(R Z6852 u108 108),Z2413,Z2413⟩,⟨Z3317,(R Z7588 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z586,Z4877,Z586,Z586⟩,⟨(R (R u100 Z1866 100) u108 108),Z5759,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2585,(R (R Z6997 u28 28) u108 108),Z2585,Z2585⟩,⟨Z3530,(R Z7772 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R Z809 u96 96),(R Z5034 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u71 Z2018 71),Z5868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2771 u125 125),Z7189,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2071,Z6233,Z2071,Z2071⟩,⟨Z2843,Z7243,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4430 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5550 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2245,Z6759,Z2245,Z2245⟩,⟨(R u57 Z3029 57),(R Z7442 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z462,(R Z4807 u91 91),Z462,Z462⟩,⟨Z1729,(R (R Z5647 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2443,Z6894,Z2443,Z2443⟩,⟨Z3385,(R (R Z7648 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z653,(R (R Z4960 u78 78) u91 91),Z653,Z653⟩,⟨Z1911,Z5793,Z1911,Z1911⟩,⟨Z2645,(R Z7058 u28 28),Z2645,Z2645⟩,⟨Z3635,(R (R Z7844 u52 52) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5466 u91 91),Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z6435 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2872,Z7275,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4447 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5599 u32 32) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2313,(R Z6791 u52 52),Z2313,Z2313⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7491 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4834 u32 32) u96 96),Z519,Z519⟩,⟨(R u100 Z1754 100),Z5719,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2478 u64 64),Z6923,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3439,(R Z7727 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4988 u32 32) u78 78) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1948,Z5820,Z1948,Z1948⟩,⟨Z2664,Z7090,Z2664,Z2664⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z5491 u91 91),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2171,(R Z6595 u52 52),Z2171,Z2171⟩,⟨Z2923,(R Z7322 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z343 7),Z4547,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1469 u30 30),(R (R Z5615 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2356 62),Z6830,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3231,(R (R Z7529 u28 28) u52 52),Z3231,Z3231⟩⟩,⟨⟨Z561,Z4865,Z561,Z561⟩,⟨Z1817,Z5739,Z1817,Z1817⟩,⟨(R u121 Z2541 121),Z6962,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,(R (R Z7752 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z771,(R Z5015 u78 78),Z771,Z771⟩,⟨(R u7 Z1987 7),Z5844,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2738,(R Z7141 u108 108),Z2738,Z2738⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4071 u32 32) u78 78) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,Z6733,Z2212,Z2212⟩,⟨(R u57 Z2948 57),(R Z7401 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4710,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,(R (R Z5631 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2423,(R Z6867 u52 52),Z2423,Z2423⟩,⟨Z3328,(R Z7592 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z595 u108 108),Z4884,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5763,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7005 u108 108),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3574,(R Z7778 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),(R Z5038 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2023 71),Z5955,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u22 Z2781 22) 62),Z7197,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5049 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2053 u36 36),Z6039,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 (R u22 Z2790 22) 62),Z7204,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5520 u32 32) u93 93) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2232,Z6739,Z2232,Z2232⟩,⟨(R u121 Z2962 121),Z7415,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4741 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1675 1),(R (R Z5636 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2429,(R Z6880 u108 108),Z2429,Z2429⟩,⟨Z3351,Z7600,Z3351,Z3351⟩⟩,⟨⟨Z602,Z4891,Z602,Z602⟩,⟨Z1879,Z5770,Z1879,Z1879⟩,⟨Z2613,Z7037,Z2613,Z2613⟩,⟨Z3591,Z7788,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2076,Z6325,Z2076,Z2076⟩,⟨Z2853,(R (R Z7253 u28 28) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4435 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5564 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2254,Z6764,Z2254,Z2254⟩,⟨(R u57 Z3034 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4813 u32 32) u93 93) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1736 u36 36),(R (R Z5652 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2450,(R Z6899 u52 52),Z2450,Z2450⟩,⟨Z3413,(R Z7692 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4973 u78 78) u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1922,Z5800,Z1922,Z1922⟩,⟨Z2651,Z7070,Z2651,Z2651⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),(R Z5472 u91 91),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2128 121),Z6515,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2877,(R Z7287 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4455 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),(R (R Z5604 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2332,(R Z6802 u108 108),Z2332,Z2332⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7512 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z544 u91 91),Z4851,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1763,Z5727,Z1763,Z1763⟩,⟨(R (R Z2504 u110 110) u128 128),Z6934,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3447,(R Z7736 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),(R Z5004 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1957,Z5828,Z1957,Z1957⟩,⟨Z2697,Z7107,Z2697,Z2697⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z5498 u91 91),Z1129,Z1129⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6675 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7345,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4564,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1566,(R (R Z5620 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u62 Z2365 62),(R Z6839 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3255,(R (R Z7562 u52 52) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z574,Z4870,Z574,Z574⟩,⟨(R u100 Z1851 100),Z5748,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2550 121),Z6983,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3512,(R (R Z7763 u28 28) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R Z783 u32 32),(R Z5020 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1996 7),Z5852,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2757,Z7158,Z2757,Z2757⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5429 u91 91) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2059,Z6051,Z2059,Z2059⟩,⟨Z2827,Z7216,Z2827,Z2827⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R Z4370 u32 32) u93 93) u96 96),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u71 Z1175 71),(R Z5540 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2236 u108 108),(R Z6746 u52 52),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7421 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4749 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2433,Z6887,Z2433,Z2433⟩,⟨Z3359,(R Z7627 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z625,Z4899,Z625,Z625⟩,⟨Z1898,Z5776,Z1898,Z1898⟩,⟨Z2633,Z7044,Z2633,Z2633⟩,⟨Z3596,(R Z7794 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R Z5458 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2089 57),Z6359,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z7258,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4439 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5575 u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2264 u36 36),Z6780,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z3055 121),Z7458,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4827 u32 32) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1743,Z5711,Z1743,Z1743⟩,⟨Z2454,Z6903,Z2454,Z2454⟩,⟨Z3422,Z7697,Z3422,Z3422⟩⟩,⟨⟨Z705,(R (R (R Z4981 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨Z1928,Z5810,Z1928,Z1928⟩,⟨Z2657,Z7077,Z2657,Z2657⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1077 22),(R Z5478 u91 91),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2149,(R Z6543 u28 28),Z2149,Z2149⟩,⟨(R (R Z2899 u52 52) u64 64),Z7293,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4461 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),(R (R Z5608 u32 32) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6809,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7516,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z548,Z4856,Z548,Z548⟩,⟨(R Z1788 u36 36),Z5732,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2509 57),(R Z6942 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3455,(R Z7740 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z745 71),(R Z5008 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5833,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u100 Z2704 100),(R Z7124 u108 108),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3715⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z3992 u91 91),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u7 Z1139 7),(R Z5506 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z6701 u52 52),Z2196,Z2196⟩,⟨(R u57 Z2939 57),Z7364,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4602,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1579,(R (R Z5624 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2402,Z6848,Z2402,Z2402⟩,⟨(R (R Z3260 u125 125) u128 128),Z7581,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z580,Z4874,Z580,Z580⟩,⟨(R u100 Z1860 100),Z5754,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2579,(R Z6993 u28 28),Z2579,Z2579⟩,⟨Z3524,(R Z7767 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z806 u78 78),(R Z5030 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u71 Z2012 71),Z5862,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7173,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u100 Z2068 100),Z6089,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2834,(R Z7225 u52 52),Z2834,Z2834⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4416 u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z5544 u93 93),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R Z2240 u108 108),Z6753,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3020 57),Z7437,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,(R Z4804 u91 91),Z453,Z453⟩,⟨(R u65 Z1703 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,(R Z6891 u28 28),Z2439,Z2439⟩,⟨Z3380,Z7635,Z3380,Z3380⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4956 u78 78) u91 91),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1903,Z5786,Z1903,Z1903⟩,⟨Z2642,Z7054,Z2642,Z2642⟩,⟨Z3620,(R (R Z7828 u52 52) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5463 u91 91),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u121 Z2112 121),Z6405,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2864,(R Z7263 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4443 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5584 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,⟨Z3071,(R Z7483 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z514,(R (R Z4831 u32 32) u96 96),Z514,Z514⟩,⟨(R u100 Z1751 100),Z5715,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2472,Z6919,Z2472,Z2472⟩,⟨Z3428,(R Z7703 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4985 u32 32) u78 78) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1940,Z5816,Z1940,Z1940⟩,⟨Z2661,Z7083,Z2661,Z2661⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1088 22),(R Z5486 u91 91),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2159,(R Z6567 u28 28),Z2159,Z2159⟩,⟨Z2910,Z7298,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4466 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1459,(R (R Z5612 u32 32) u96 96),Z1459,Z1459⟩,⟨(R Z2347 u125 125),Z6817,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 Z3191 62),(R Z7522 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z555,Z4861,Z555,Z555⟩,⟨(R u100 Z1794 100),Z5736,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2522 57),(R Z6957 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3470,(R Z7745 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),(R Z5012 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2719,Z7137,Z2719,Z2719⟩,Z3722⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4022,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u7 Z1146 7),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,Z6716,Z2206,Z2206⟩,⟨(R u57 Z2943 57),Z7383,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z387,Z4668,Z387,Z387⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5628 u32 32) u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2417,Z6853,Z2417,Z2417⟩,⟨Z3319,(R Z7589 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z589,Z4881,Z589,Z589⟩,⟨(R u100 Z1867 100),Z5760,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2586 u52 52),(R (R Z6999 u28 28) u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3531,Z7773,Z3531,Z3531⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5035 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u71 Z2019 71),Z5869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2774 62),Z7191,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2072,Z6273,Z2072,Z2072⟩,⟨Z2848,(R Z7244 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4431 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5552 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2246,(R Z6760 u108 108),Z2246,Z2246⟩,⟨(R u57 Z3030 57),(R Z7444 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4808 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1730,(R (R Z5648 u32 32) u96 96),Z1730,Z1730⟩,⟨Z2444,Z6895,Z2444,Z2444⟩,⟨Z3386,(R Z7649 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z654,(R (R Z4964 u78 78) u91 91),Z654,Z654⟩,⟨Z1914,Z5794,Z1914,Z1914⟩,⟨Z2646,Z7059,Z2646,Z2646⟩,⟨Z3637,(R Z7845 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1032 22),(R Z5467 u91 91),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u121 Z2121 121),(R Z6443 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2873,(R Z7276 u52 52),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4450 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1352,(R (R Z5600 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2316,Z6795,Z2316,Z2316⟩,⟨Z3106,Z7494,Z3106,Z3106⟩⟩,⟨⟨Z532,(R (R Z4835 u32 32) u96 96),Z532,Z532⟩,⟨Z1755,Z5722,Z1755,Z1755⟩,⟨(R Z2480 u64 64),Z6927,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3441,(R (R Z7728 u52 52) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4989 u32 32) u78 78) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1949,Z5821,Z1949,Z1949⟩,⟨Z2665,Z7096,Z2665,Z2665⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1099 22),(R Z5492 u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6633,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7332,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4548,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1470 u30 30),(R (R Z5616 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2358 62),Z6831,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3232 u64 64),(R Z7530 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z564,Z4866,Z564,Z564⟩,⟨(R u100 Z1845 100),Z5740,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2542 121),(R Z6969 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,(R Z7754 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z773,(R Z5016 u78 78),Z773,Z773⟩,⟨(R u7 Z1990 7),Z5845,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2740,Z7142,Z2740,Z2740⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4072 u32 32) u78 78) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5516 u32 32) u93 93) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2215,Z6734,Z2215,Z2215⟩,⟨(R u121 Z2955 121),(R Z7407 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1663 1),(R (R Z5632 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,(R Z6874 u108 108),Z2425,Z2425⟩,⟨Z3333,(R (R Z7593 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z596 u108 108),Z4886,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1871,Z5764,Z1871,Z1871⟩,⟨(R (R Z2608 u118 118) u122 122),Z7006,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3575,Z7779,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R Z5039 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,(R Z6015 u108 108),Z2030,Z2030⟩,⟨(R u62 Z2783 62),(R Z7198 u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33333 ok33333)
