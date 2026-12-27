import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s39034 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293449) (lf 999890383721447462) (lf 90117)) (node (lf 6644080675) (lf 1080992562489983082) (lf 6644080675) (lf 6644080675)) (node (lf 5033746499) (lf 8412670159695316156468) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579599) (lf 1103489670241091596) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 95117487743109) (lf 3277119) (lf 95117487743109) (lf 95117487743109)) (node (lf 7046766601) (lf 9371900838335818137628) (lf 7046766601) (lf 7046766601)) (node (lf 13893214411) (lf 116560715481146) (lf 13893214411) (lf 13893214411)) (node (lf 13208400238713586335782) (lf 96765278486576) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 15704342568) (lf 12819226795) (lf 12819226795)) (node (lf 16174948559) (lf 15301804132) (lf 16174948559) (lf 16174948559)) (node (lf 17114685671) (lf 6125012663782550487052) (lf 17114685671) (lf 17114685671))) (node (node (lf 12550660251) (lf 1144008871808172043) (lf 12550660251) (lf 12550660251)) (node (lf 1107989974220161174) (lf 117659287601196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 8855446079352376918102) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 7969876227838769135638) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597603) (lf 3227927) (lf 972886378143219782) (lf 1597603)) (node (lf 55528894308389) (lf 7822194192156302082076) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505150469) (lf 8855464075059188760628) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025113761) (lf 1103486372243030036) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253963) (lf 3539277) (lf 253963) (lf 253963)) (node (lf 1053944579064430763) (lf 1080949680529866780) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100344827939109294114947140) (lf 8265105217603160948794) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227497) (lf 5903588682303826657288) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12147990677) (lf 3391869) (lf 12147990677) (lf 12147990677)) (node (lf 1080961229026328720) (lf 116556286296104) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1745107) (lf 8855392030659290234956) (lf 1745107) (lf 1745107)) (node (lf 1657386792527921200) (lf 7453232280287582666764) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 86322065875085) (lf 12482723851) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 8412670155297269645356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832787659) (lf 9371972933313251541088) (lf 14832787659) (lf 14832787659)) (node (lf 1007675) (lf 7969741122048971030554) (lf 1007675) (lf 1007675)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 819740902141902876) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840311429) (lf 125356540198966) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 1103489671180615706) (lf 15369789635) (lf 15369789635))) (node (node (lf 1140957193) (lf 3293535) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 918833285130780712) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1062978719843958954) (lf 7969714090555602108424) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14429642899) (lf 123154362793995) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 125352379449384) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 1035940072535146572) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007667) (lf 972854492306014220) (lf 1007667) (lf 1007667))) (node (node (lf 4228112407) (lf 1106040) (lf 4228112407) (lf 4228112407)) (node (lf 4094074925) (lf 8855491092258906521644) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1053968764695822438) (lf 6241820749) (lf 6241820749)) (node (lf 1941725) (lf 6494001601647080685604) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1122313) (lf 3309873) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 10469965852) (lf 22542605918217) (lf 22542605918217)) (node (lf 13356277897) (lf 954863184614424630) (lf 13356277897) (lf 13356277897)) (node (lf 107598678076773038304280612) (lf 909817292937314340) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879587985) (lf 3178857) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486564) (lf 100063611633704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 123159664394326) (lf 14966972615) (lf 14966972615)) (node (lf 16175177957) (lf 7969786148149640167432) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563942537) (lf 327687) (lf 14563942537) (lf 14563942537)) (node (lf 4228309043) (lf 8855247897879028072492) (lf 4228309043) (lf 4228309043)) (node (lf 122610110882003) (lf 8486529211176512684116) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007157) (lf 7969687076654419230742) (lf 2007157) (lf 2007157))) (node (node (lf 53328528777233) (lf 1144030862645379156) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732412989545260630046) (lf 116560312827956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825498701903) (lf 1103489669972656136) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114587327) (lf 6494019617145101828134) (lf 17114587327) (lf 17114587327))))) (node (node (node (node (lf 548875) (lf 3260685) (lf 7674755355251759988778) (lf 548875)) (node (lf 11476967587) (lf 131950456012912) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 954862085102796852) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051161) (lf 1103500665357533196) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 112711552868493) (lf 3227973) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 963856090218020892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198019) (lf 126456320278586) (lf 13893198019) (lf 13893198019)) (node (lf 16577781959) (lf 134703328591940) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190509587) (lf 3506547) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564847) (lf 954875276826345512) (lf 1564847) (lf 1564847)) (node (lf 14027432081) (lf 15436021862) (lf 14027432081) (lf 14027432081)) (node (lf 17114685615) (lf 6125039685380314759180) (lf 17114685615) (lf 17114685615))) (node (node (lf 18143888236565) (lf 12080021515) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 128654404042796) (lf 3691421737) (lf 3691421737)) (node (lf 123709622509781) (lf 1026938370838528086) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783959) (lf 8191246163922941165590) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1409359877) (lf 3162395) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 774704905868115996) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 1035926878395613236) (lf 15369543875) (lf 15369543875)) (node (lf 8302034753247350751392) (lf 1103496267847827476) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1187975) (lf 3391829) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 837764092583575592) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 1008908579166224442) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282196226605860044840) (lf 7969624018563054534664) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 14295670933) (lf 3506557) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 1035945568885194792) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 8412724216084984234060) (lf 14430134467) (lf 14430134467)) (node (lf 17248952529) (lf 7453250294686092181516) (lf 17248952529) (lf 17248952529))) (node (node (lf 8117288054694580748428) (lf 14227767307) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015911276699) (lf 9371900847131911159852) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967005339) (lf 9371999954911015813216) (lf 14967005339) (lf 14967005339)) (node (lf 958557) (lf 792718203792261146) (lf 958557) (lf 958557)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 8412553052910864777244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 12214796342) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007331) (lf 1103489671583268896) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731785) (lf 3490145) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 1035926877187244072) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 128656551526476) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 7969732104954111623176) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782145171) (lf 10470088732) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074917) (lf 1144040757645852712) (lf 4094074917) (lf 4094074917)) (node (lf 9003002018649834406036) (lf 1080976068808933452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111830139851395718072385586) (lf 6125039689778361270292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829783) (lf 1053954470104891403) (lf 10805829783) (lf 10805829783)) (node (lf 12685107373) (lf 1144008871808794668) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 1144042956669255786) (lf 1810645) (lf 1810645)) (node (lf 2089087) (lf 7010528450110397169700) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188972292932182022) (lf 3506485) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57727649128487) (lf 8412634117704157593628) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027366537) (lf 8486466144289054965814) (lf 14027366537) (lf 14027366537)) (node (lf 130307497681093) (lf 134701181108260) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 1008908577555300392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 131955757547606) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676909) (lf 855758702970912776) (lf 15906676909) (lf 15906676909))) (node (node (lf 118757323341960) (lf 117656804573224) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691307031) (lf 7527091331768779194412) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 9371972926716181774420) (lf 122609976631495) (lf 122609976631495)) (node (lf 958517) (lf 6272631657866327261206) (lf 958517) (lf 958517))) (node (node (lf 10805829789) (lf 1026943869403299936) (lf 10805829789) (lf 10805829789)) (node (lf 140200551866543) (lf 126455917625396) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603743) (lf 1103503963624030216) (lf 17114603743) (lf 17114603743)) (node (lf 17248952545) (lf 7969786164642314584102) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 7231979457584931782704) (lf 1204357)) (node (lf 12013854883) (lf 954848888546983964) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 963869284357554228) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 1103464382010146836) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552966797) (lf 3260743) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 8855446047466539712540) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 139650460008506) (lf 1679437) (lf 1679437)) (node (lf 1108012517094375590) (lf 1103503968455868496) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10182981059645083369476) (lf 3408249) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 62125695672361) (lf 1080976068271767592) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079633) (lf 139653681234026) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262452797614) (lf 7969714092754625363980) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 33537319477269) (lf 1026919680147488820) (lf 33537319477269) (lf 33537319477269)) (node (lf 171527438237736) (lf 7822338316140471222316) (lf 171527438237736) (lf 171527438237736)) (node (lf 15101272279) (lf 1035945570093285462) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 909809595080851478) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 8264952078723155656732) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295867589) (lf 1080962874669400116) (lf 14295867589) (lf 14295867589)) (node (lf 9445746396616225063072) (lf 999880489391865876) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1302663) (lf 3539285) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 963864884028997672) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1026922977675739194) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355992207901063725098) (lf 6124985639985762959368) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 117110136283269) (lf 3408255) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1026943867054456872) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 1008918474770874444) (lf 1744981) (lf 1744981)) (node (lf 974965) (lf 7010555458514021908492) (lf 974965) (lf 974965))) (node (node (lf 8117414157133615890572) (lf 15033171979) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 855787295844221082) (lf 963864886311043116) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060556353690) (lf 1035953266674679908) (lf 122060556353690) (lf 122060556353690)) (node (lf 14020074998952721350716) (lf 7453232291282698944544) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 73735) (lf 3375405) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 112160655638556) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777987) (lf 8265060179407863906358) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 1103503965234642976) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 3424613) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511141) (lf 837769590141796392) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 117661971955796) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 7010510420318724866056) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659209) (lf 1008892087498440732) (lf 10134659209) (lf 10134659209)) (node (lf 99517816152213) (lf 131949449314344) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 8855401042256591503444) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 6494001592850987663380) (lf 2007219) (lf 2007219))) (node (node (lf 12819095707) (lf 1008922873824018516) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 8412535051706494795828) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 1103463281693196296) (lf 15101305037) (lf 15101305037)) (node (lf 1720444884831944766) (lf 7010555471708161441828) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 221195) (lf 3277113) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 918820093944234012) (lf 3288670245) (lf 3288670245)) (node (lf 972891882010476680) (lf 1008906380142968886) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1099008066820260036) (lf 972868786829590566) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5570224147) (lf 3506539) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 102262634922024) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771788) (lf 126458870415456) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 17114734827) (lf 6272559594774731063308) (lf 17114734827) (lf 17114734827))) (node (node (lf 85231410240267290920763402) (lf 11543085067) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65425170161687) (lf 819749698234925100) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804116066455) (lf 9371981933915436531796) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 6494019608349008805910) (lf 2023543) (lf 2023543))) (node (node (lf 15100813469) (lf 1053967666190827620) (lf 15100813469) (lf 15100813469)) (node (lf 860289795624386718) (lf 139650057355316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 1103466580496564236) (lf 123710025162911) (lf 123710025162911)) (node (lf 3449251) (lf 7969849215037097885734) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 7969876249829001691198) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1035913683047612444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 8855446060660679245876) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 1103473178103300116) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 918828892453732493) (lf 3391821) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129204361715875) (lf 8634112140179386712092) (lf 129204361715875) (lf 129204361715875)) (node (lf 42336231399437) (lf 8265096210403906191418) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 118755511042136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 99516339626131) (lf 3506553) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 1026937269984591912) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 8265096220299510841420) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1144042963649282222) (lf 7010501415318493364236) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 85837127663780156267462668) (lf 1144013270459334708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638710399019) (lf 8855355984270085161004) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777877) (lf 8486529217773582450784) (lf 1777877) (lf 1777877)) (node (lf 8121032793) (lf 7305631313796454940698) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 9463472261) (lf 3244321) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 7527091322972686172188) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14295801989) (lf 112162400469046) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 1103486372377247766) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 1080958476085461032) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 9371999934020294885434) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900137643) (lf 6272586614173472079880) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10256777031044682629126) (lf 85770966892555) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 1144037459110920232) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 1026932873280389196) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 7969849200743446724620) (lf 974931) (lf 974931))) (node (node (lf 4228128799) (lf 15704580202) (lf 4228128799) (lf 4228128799)) (node (lf 1548349) (lf 8855464070661142249516) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9371999957110039068772) (lf 1810525) (lf 1810525)) (node (lf 2105533) (lf 7969786161343779700768) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1122439) (lf 3506477) (lf 1122439) (lf 1122439)) (node (lf 1035927981531652230) (lf 125354795368476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044291) (lf 8265096208204882935862) (lf 127008023044291) (lf 127008023044291)) (node (lf 55531981545509) (lf 1103486373316771876) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14026940557) (lf 3359079) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577741) (lf 963870381587218472) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712335) (lf 128657088397396) (lf 1712335) (lf 1712335)) (node (lf 16175177963) (lf 7453250292487068925960) (lf 16175177963) (lf 16175177963))) (node (node (lf 14563860617) (lf 1053928081825431563) (lf 14563860617) (lf 14563860617)) (node (lf 1098977826827436180) (lf 7822230229749414133804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 8634085149367948017748) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 7453250299084138692628) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 1053958868151468043) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 7822257255745224917044) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 1103472077786349576) (lf 14832738461) (lf 14832738461)) (node (lf 17249067199) (lf 7453340379872779288612) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 42334217805837) (lf 3473723) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112224777) (lf 8486457122796149047324) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761216049288) (lf 9371972910223507357750) (lf 118761216049288) (lf 118761216049288)) (node (lf 1099008066820014244) (lf 1103500667370799146) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 14362001448) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 139653010145376) (lf 14027448525) (lf 14027448525)) (node (lf 16175128783) (lf 6272568601973985820684) (lf 16175128783) (lf 16175128783))) (node (node (lf 102814874558611) (lf 1026915279751708683) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322663) (lf 8633913990591875072044) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1080980466855444564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 7969786155846221561878) (lf 8121147447) (lf 8121147447))) (node (node (lf 1335331) (lf 125352379449351) (lf 1335331) (lf 1335331)) (node (lf 1144019320927797406) (lf 8633995059783214399540) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587351) (lf 765688910721662988) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 7969903258232626429990) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 7010555475006696325162) (lf 155653)) (node (lf 2886000675) (lf 1080992560946429963) (lf 2886000675) (lf 2886000675)) (node (lf 5570650179) (lf 8486457135990288580660) (lf 5570650179) (lf 5570650179)) (node (lf 140202699579551) (lf 1103492968776024076) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 112709673787525) (lf 3309887) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 8265105201110486532124) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 117660227125306) (lf 13758980291) (lf 13758980291)) (node (lf 15504007367) (lf 1103492972534120516) (lf 15504007367) (lf 15504007367))) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 1433771) (lf 16107044904) (lf 1433771) (lf 1433771)) (node (lf 132506252353743) (lf 139653278580836) (lf 132506252353743) (lf 132506252353743)) (node (lf 15772475599) (lf 6272586616372495335436) (lf 15772475599) (lf 15772475599))) (node (node (lf 12550627475) (lf 819754097288069172) (lf 12550627475) (lf 12550627475)) (node (lf 1107986125593821334) (lf 123156845821996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882133) (lf 8486529212276024311894) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 882787997316579350) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 873787397950718084) (lf 3277079) (lf 972891875701358672) (lf 873787397950718084)) (node (lf 55528894341157) (lf 8412490002516081475612) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953868503918561476612) (lf 1026919679140855860) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345490593) (lf 1103489670777962516) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 647179) (lf 3244369) (lf 647179) (lf 647179)) (node (lf 1053944578930204834) (lf 1144000075715772444) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947084) (lf 963872582892437562) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500738601) (lf 6051162634893771505672) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14295474325) (lf 3416479) (lf 14295474325) (lf 14295474325)) (node (lf 131953275027600) (lf 1144030862041055272) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916739) (lf 954875279242330188) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792527724592) (lf 7969741114352389636108) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 88521223348365) (lf 1080966172666970123) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550600218) (lf 8486457131592242069548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832787611) (lf 1035951067651424352) (lf 14832787611) (lf 14832787611)) (node (lf 1007725) (lf 6494019610548032061466) (lf 1007725) (lf 1007725)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 56627600613411) (lf 102265050841116) (lf 56627600613411) (lf 56627600613411)) (node (lf 125908377182341) (lf 126456051843126) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 1103496268250480666) (lf 15369789603) (lf 15369789603))) (node (node (lf 2214731789) (lf 3318163) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 954862082686615592) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 123158993305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 720650714149552136) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 125353386082315) (lf 12282224791) (lf 12282224791)) (node (lf 3557187621) (lf 1144039658134208552) (lf 3557187621) (lf 3557187621)) (node (lf 102762974726246480931749908) (lf 8855491109851092566092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 6125012668180596998164) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 17046757502) (lf 6375596055) (lf 6375596055)) (node (lf 4094074909) (lf 1053936878858616876) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1080990362460094566) (lf 6241820701) (lf 6241820701)) (node (lf 1941693) (lf 7453232293481722200100) (lf 1941693) (lf 1941693)))) (node (node (node (lf 9740061023700435124228) (lf 3391797) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 139648446742556) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027382921) (lf 9371900852629469298742) (lf 14027382921) (lf 14027382921)) (node (lf 107598678058756990325784612) (lf 1103496268921569316) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14027071633) (lf 3228009) (lf 14027071633) (lf 14027071633)) (node (lf 8707655931444491223180) (lf 12482723880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695943) (lf 125358687682646) (lf 1695943) (lf 1695943)) (node (lf 16175177933) (lf 792708308187611144) (lf 16175177933) (lf 16175177933))) (node (node (lf 87970997764232) (lf 1105960) (lf 87970997764232) (lf 87970997764232)) (node (lf 3691405335) (lf 810742498980167724) (lf 3691405335) (lf 3691405335)) (node (lf 122610110881991) (lf 8634103163766457532500) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 8191048005539336503318) (lf 991349) (lf 991349))) (node (node (lf 1297054836638056464) (lf 1008923973335646294) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 105015911309487) (lf 117659824472116) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393488019486) (lf 1103490769484300296) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1153061708849987774) (lf 7969759143044550311974) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 8191264189316566958122) (lf 286739)) (node (lf 12013838499) (lf 819740897712603164) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 9371900851529957670964) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1103503963892465676) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293049477) (lf 3162439) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 8412724189696705167388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772278987) (lf 128655343566906) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 1103496271203270726) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3539315) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1008918473160097832) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 139653412798566) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114652879) (lf 6272613637970259607564) (lf 17114652879) (lf 17114652879))) (node (node (lf 18143888236557) (lf 954862086109429812) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623157) (lf 131952938975276) (lf 8120623157) (lf 8120623157)) (node (lf 14564384981) (lf 9371972927815693402198) (lf 14564384981) (lf 14564384981)) (node (lf 17114783927) (lf 891795196571336726) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483101701) (lf 3195163) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 98966515908636) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 8855491096656953032756) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397716005191840) (lf 936830094608564244) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (node (lf 33538393350187) (lf 11543085096) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 8486529196882861523002) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 630578721601978376) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 1080981565829988392) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 8486511192379956658252) (lf 14430134419) (lf 14430134419)) (node (lf 17248952497) (lf 7674611223571009454092) (lf 17248952497) (lf 17248952497))) (node (node (lf 8117414157133615939732) (lf 14362402902) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911211163) (lf 8265105209906579554348) (lf 105015911211163) (lf 105015911211163)) (node (lf 14966939803) (lf 1080987063925211232) (lf 14966939803) (lf 14966939803)) (node (lf 893021) (lf 7969849208440028119066) (lf 893021) (lf 893021)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 8486340029205837201436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 139650191573046) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 1103490771094913056) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473609) (lf 3514795) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125925) (lf 1053941275965161512) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 131955086458956) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 738665112659066888) (lf 7315742765) (lf 7315742765))) (node (node (lf 118209782210711) (lf 10469212171) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074901) (lf 1080992560946429992) (lf 4094074901) (lf 4094074901)) (node (lf 9002984002601856041108) (lf 1144026463994839116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023669) (lf 7010483405318030360596) (lf 2023669) (lf 2023669))) (node (node (lf 12819112095) (lf 1080976068271767563) (lf 12819112095) (lf 12819112095)) (node (lf 12685107357) (lf 100067638165556) (lf 12685107357) (lf 12685107357)) (node (lf 1810637) (lf 1144046255204139120) (lf 1810637) (lf 1810637)) (node (lf 1720444884832141406) (lf 7453250307880231714852) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1122437) (lf 3522869) (lf 1122437) (lf 1122437)) (node (lf 2751782921) (lf 8486421093999130017820) (lf 2751782921) (lf 2751782921)) (node (lf 14564237449) (lf 963870383869182006) (lf 14564237449) (lf 14564237449)) (node (lf 130307497681061) (lf 90168208719908) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 1026922976333217832) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 14362280022) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 7969930263337716285448) (lf 15906480301) (lf 15906480301))) (node (node (lf 118757994446984) (lf 123154362794024) (lf 118757994446984) (lf 118757994446984)) (node (lf 7986405415) (lf 7822239236948668891180) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068487) (lf 8634112170965712289876) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007269) (lf 6493992586751244533782) (lf 2007269) (lf 2007269))) (node (node (lf 123705863954589) (lf 1026943867054456843) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551866527) (lf 128654940913716) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321375) (lf 134699302060040) (lf 15101321375) (lf 15101321375)) (node (lf 141304291786976) (lf 792724800862027814) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 7969849220534656024624) (lf 1335429)) (node (lf 15235080355) (lf 963856087935942684) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 8412724202890844700724) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517712) (lf 1103469879568367636) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774704907479523460) (lf 3342663) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129204227498147) (lf 1008892086491807772) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 8633995063081749282874) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243941) (lf 134704133898320) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10537312403) (lf 3424633) (lf 10537312403) (lf 10537312403)) (node (lf 11215841098488869093392) (lf 112158239719464) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 16107110512) (lf 15101206673) (lf 15101206673)) (node (lf 1080992568866095278) (lf 6125057699778824273932) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 33537050976269) (lf 1053941277911760948) (lf 33537050976269) (lf 33537050976269)) (node (lf 171531867439156) (lf 8265060173910305767468) (lf 171531867439156) (lf 171531867439156)) (node (lf 1777879) (lf 9371981935014948159574) (lf 1777879) (lf 1777879)) (node (lf 1144050110474928310) (lf 972859989864153110) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 8633886960198017777692) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369609413) (lf 102266795671606) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 1103466581167652886) (lf 1859683) (lf 1859683))) (node (node (lf 1433735) (lf 3359063) (lf 1433735) (lf 1433735)) (node (lf 33538393350181) (lf 1008900880973791272) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 9371972912422530613306) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288167125515646877738) (lf 6493920521460625080328) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7822230220957683957892) (lf 3441023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 1035951066443415592) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 8486529206778466173004) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 7453277316283856453644) (lf 958563) (lf 958563))) (node (node (lf 1302559) (lf 15301927012) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 8634085127377715462188) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060556288154) (lf 9371981942711529554020) (lf 122060556288154) (lf 122060556288154)) (node (lf 2105589) (lf 7969741125347505913888) (lf 2105589) (lf 2105589)))) (node (node (node (lf 188423) (lf 3391789) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 116558702215196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430101703) (lf 8412634131997808754742) (lf 14430101703) (lf 14430101703)) (node (lf 59930430972003) (lf 134700912672800) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 9731940489) (lf 3457381) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 12214255656) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 123159530176596) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 7453232278088559411208) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563860629) (lf 1026906486007955484) (lf 14563860629) (lf 14563860629)) (node (lf 103915996881045) (lf 139646433427496) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721043) (lf 963886876543598676) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023651) (lf 7010510426915794632724) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 1008922871206674443) (lf 14966579355) (lf 14966579355)) (node (lf 851282596235411612) (lf 8633895980591412068404) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101304989) (lf 1103464381204840456) (lf 15101304989) (lf 15101304989)) (node (lf 17249067255) (lf 7453277329477995986980) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 352267) (lf 3359035) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 9371864809538799108124) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362498449544) (lf 8634103147273783115830) (lf 114362498449544) (lf 114362498449544)) (node (lf 1099008066820260004) (lf 972868787232243750) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10134659219) (lf 3539307) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 1144016568389681192) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 128657893703776) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175161551) (lf 7010429357724455305228) (lf 16175161551) (lf 16175161551))) (node (node (lf 10404098780955983101962) (lf 918828887084204043) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642841255) (lf 102266124582956) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 8855491114249139077204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 7231916392896497319958) (lf 8523817079) (lf 8523817079))) (node (node (lf 123705863938193) (lf 1053967664244621323) (lf 123705863938193) (lf 123705863938193)) (node (lf 1144019321196298414) (lf 7822338320538517733428) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202833862863) (lf 1103469879031496716) (lf 140202833862863) (lf 140202833862863)) (node (lf 3482023) (lf 855775195645329446) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 7969885257028256448574) (lf 1597575)) (node (lf 1351717) (lf 1080949679992406044) (lf 1351717) (lf 1351717)) (node (lf 46734412128323) (lf 1008905280631341108) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025212113) (lf 1103475377126588436) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 918828892453707908) (lf 3440973) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129205167022243) (lf 1035913684256079900) (lf 129205167022243) (lf 129205167022243)) (node (lf 51132727140421) (lf 8412670162993851039802) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243881) (lf 134705073422430) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 1035944469373550632) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 8412670172889455689804) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7453223273088327909388) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736230924) (lf 12214255623) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576115755) (lf 918828890037256236) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843417) (lf 8634103170363527299168) (lf 1843417) (lf 1843417)) (node (lf 13872496543863466164312) (lf 6272631660065350516762) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000343173) (lf 3277089) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 7822239228152575868956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 116560447045686) (lf 15369543813) (lf 15369543813)) (node (lf 6913024035) (lf 1103496267982045206) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695919) (lf 3211615) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651596) (lf 94566053412904) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 1080966173204283450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772442827) (lf 7969687068957837836296) (lf 15772442827) (lf 15772442827))) (node (node (lf 10256777044239291965446) (lf 98965106622475) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 1035953265466703912) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 9371972922318135263308) (lf 51132995510293) (lf 51132995510293)) (node (lf 974899) (lf 909804097522712588) (lf 974899) (lf 974899))) (node (node (lf 2080595991) (lf 15704342539) (lf 2080595991) (lf 2080595991)) (node (lf 4094124085) (lf 1026915281094344748) (lf 4094124085) (lf 4094124085)) (node (lf 6510321749) (lf 1080989262948466788) (lf 6510321749) (lf 6510321749)) (node (lf 2007277) (lf 792721502327144480) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1237127) (lf 3522861) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 126454307012636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 8412670160794827784246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930430971973) (lf 1103489671851704356) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10805715081) (lf 3408231) (lf 10805715081) (lf 10805715081)) (node (lf 103915460010125) (lf 1008906378532012072) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 131955623329876) (lf 13893198023) (lf 13893198023)) (node (lf 15906726117) (lf 7969759126551875895304) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805747849) (lf 1080949679992307723) (lf 10805747849) (lf 10805747849)) (node (lf 9002857884217955877012) (lf 7896017206044386557996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 8855446078252865290324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 7010555462912068419604) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843104918) (lf 1080980467862077524) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705583) (lf 8264979113515059462196) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 1103473177297993736) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 7969849213937586257956) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 80999653353768227677749252) (lf 3506491) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670217) (lf 8634031075386093895708) (lf 3288670217) (lf 3288670217)) (node (lf 1663051) (lf 1035927977907241014) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 936845487771353136) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 15033172008) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 126459138850916) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175128751) (lf 6493929530858903093260) (lf 16175128751) (lf 16175128751))) (node (node (lf 10537361555) (lf 1053936877918584843) (lf 10537361555) (lf 10537361555)) (node (lf 135802505322647) (lf 837764096744439852) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 8412724221582542372950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 792716004769005590) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 125352379449355) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8855355988668131672116) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 792710508083281932) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 7969930279830390702118) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 792726999885283370) (lf 286725)) (node (lf 3422904355) (lf 128650914381835) (lf 3422904355) (lf 3422904355)) (node (lf 13356277955) (lf 8634031088580233429044) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918370892693662) (lf 909804098797781004) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 95118293082253) (lf 3350935) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 8486466129995403804700) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 123157785346106) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504007335) (lf 1103496271069052996) (lf 15504007335) (lf 15504007335))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 983080) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 128658296356966) (lf 15101206733) (lf 15101206733)) (node (lf 15772475567) (lf 7010456379322219577356) (lf 15772475567) (lf 15772475567))) (node (node (lf 837756402579759250) (lf 12080021511) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1107989974220062870) (lf 125355869110316) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769431) (lf 8634103164865969160278) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 7453376400973216923670) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1089541) (lf 3293463) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 8486276978811053899804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 8634112153373526245428) (lf 13758931139) (lf 13758931139)) (node (lf 141302345441489) (lf 1103490770289606676) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (node (lf 1053944579064422562) (lf 810742494416699432) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100344827939107644646129676) (lf 8412724206189379584058) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642281) (lf 6124949611188743929864) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12147925125) (lf 3441021) (lf 12147925125) (lf 12147925125)) (node (lf 131953275011216) (lf 1008923970718318632) (lf 131953275011216) (lf 131953275011216)) (node (lf 14295916691) (lf 9371900864724097204300) (lf 14295916691) (lf 14295916691)) (node (lf 13577312604388730732592) (lf 747674510937079820) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 103914654638221) (lf 13690830859) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178115550791936065562) (lf 8634031084182186917932) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832722075) (lf 9371981940512506298464) (lf 14832722075) (lf 14832722075)) (node (lf 1007709) (lf 7305676349792728727578) (lf 1007709) (lf 1007709)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 7822257242551085383708) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172895966150788) (lf 128655075131446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772475619) (lf 1103500666297057306) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288473613) (lf 3408225) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 963869282075574312) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 125358016593996) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 6125057697579801018376) (lf 7584194667) (lf 7584194667))) (node (node (lf 14429708439) (lf 128651921014795) (lf 14429708439) (lf 14429708439)) (node (lf 3557187605) (lf 1080990361923141672) (lf 3557187605) (lf 3557187605)) (node (lf 102762974726248130400518164) (lf 1053954471044661324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811059) (lf 7010456383720266088468) (lf 811059) (lf 811059))) (node (node (lf 6375858207) (lf 17046683659) (lf 6375858207) (lf 6375858207)) (node (lf 4094009373) (lf 9371999926323713490988) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1144040757646000230) (lf 6241755165) (lf 6241755165)) (node (lf 1810621) (lf 7969741127546529169444) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1188959098322862084) (lf 3424565) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288670247) (lf 7822338307344378200092) (lf 3288670247) (lf 3288670247)) (node (lf 14564253833) (lf 8265105215404137693238) (lf 14564253833) (lf 14564253833)) (node (lf 107598678076771388835266596) (lf 1103500666968145956) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14027202705) (lf 3309929) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486540) (lf 918836583665713192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827023) (lf 126458199326806) (lf 1827023) (lf 1827023)) (node (lf 16175177901) (lf 7231979435594699227144) (lf 16175177901) (lf 16175177901))) (node (node (lf 972865490509791368) (lf 327691) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228309031) (lf 9371756731943835041836) (lf 4228309031) (lf 4228309031)) (node (lf 135804653084887) (lf 8855464092651374805076) (lf 135804653084887) (lf 135804653084887)) (node (lf 958565) (lf 693636812966674454) (lf 958565) (lf 958565))) (node (node (lf 10625756950164884652048) (lf 1026938371845161046) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911309471) (lf 123157382692916) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321431) (lf 1103496267042521096) (lf 15101321431) (lf 15101321431)) (node (lf 17249067249) (lf 7010555472807673069606) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 909820590197129258) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 10469310492) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 8265105214304626065460) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 134699570495500) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112710479093893) (lf 3211591) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 8486511165991677591580) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772246211) (lf 131953878499386) (lf 15772246211) (lf 15772246211)) (node (lf 15503777959) (lf 1103496271471706186) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62125695688749) (lf 1035940071326973992) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556881) (lf 131957099724906) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114652847) (lf 7010483400919983849484) (lf 17114652847) (lf 17114652847))) (node (node (lf 15944730714125) (lf 963869285364187188) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623145) (lf 11543707692) (lf 8120623145) (lf 8120623145)) (node (lf 14564384981) (lf 8634112172065223917654) (lf 14564384981) (lf 14564384981)) (node (lf 16577781975) (lf 7969903249436533407766) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630585349) (lf 3244315) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 7527082315773431414812) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1053941276905127988) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005126304) (lf 1103500665894404116) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1433745) (lf 3473749) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 918828887084204072) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 8634103149472806371386) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355992207901063921738) (lf 5682263782215928414216) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 117108525670533) (lf 3359103) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 117655797940264) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 8634085144969901506636) (lf 1728707) (lf 1728707)) (node (lf 16174948529) (lf 8191120057635816423436) (lf 16174948529) (lf 16174948529))) (node (node (lf 8117414157133615939724) (lf 14362001419) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 8412679162496524402732) (lf 102816351084699) (lf 102816351084699)) (node (lf 14161633435) (lf 1144037459111116896) (lf 14161633435) (lf 14161633435)) (node (lf 892989) (lf 7453223284083444187168) (lf 892989) (lf 892989)))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360931) (lf 8633913981795782049820) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893165251) (lf 7822338321638029361206) (lf 13893165251) (lf 13893165251)) (node (lf 15772442787) (lf 1103496268653133856) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957257) (lf 3375461) (lf 5435957257) (lf 5435957257)) (node (lf 103915460059277) (lf 1080962874132037672) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 13691191372) (lf 5302214727) (lf 5302214727)) (node (lf 7584194661) (lf 6272640657369000624136) (lf 7584194661) (lf 7584194661))) (node (node (lf 7896026205551422750854) (lf 954848891969896476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557072917) (lf 128650914381864) (lf 3557072917) (lf 3557072917)) (node (lf 9003002017000365523092) (lf 8412679184486756958292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 7305631310497920057364) (lf 2007267) (lf 2007267))) (node (node (lf 14966595743) (lf 112158239719435) (lf 14966595743) (lf 14966595743)) (node (lf 12685058221) (lf 7822239241346715402292) (lf 12685058221) (lf 12685058221)) (node (lf 1810589) (lf 134699570651148) (lf 1810589) (lf 1810589)) (node (lf 1720444884832141374) (lf 8191120070829955956772) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1187977) (lf 3178809) (lf 1187977) (lf 1187977)) (node (lf 7046766631) (lf 8633995046589074866204) (lf 7046766631) (lf 7046766631)) (node (lf 14564335753) (lf 9371909859828724056118) (lf 14564335753) (lf 14564335753)) (node (lf 125909316706469) (lf 792724801734443046) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812111379) (lf 3441003) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 1053944574500093992) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 139652339056726) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 972852293282758664) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118757994430600) (lf 125351036780555) (lf 118757994430600) (lf 118757994430600)) (node (lf 34638307680279) (lf 8412535047308448284716) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976533143) (lf 8855473099850629562452) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007253) (lf 7969741119849947774998) (lf 2007253) (lf 2007253))) (node (node (lf 15100813471) (lf 1053965467167572064) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833775) (lf 131953475846196) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025162959) (lf 1103463281961631756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195139) (lf 7231979452087373643814) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 855780693203468336) (lf 1597573)) (node (lf 12013887651) (lf 1008892084880736284) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 8486511179185817124916) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517664) (lf 720657312494387220) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 918820095555379332) (lf 3195211) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167038635) (lf 8634103132980131954716) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132727140427) (lf 918836586618650682) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500755045) (lf 1103503968992739416) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12147925139) (lf 3449251) (lf 12147925139) (lf 12147925139)) (node (lf 91882494582086001678942224) (lf 963886874261880872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948497) (lf 139654083887216) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262452601006) (lf 6272631652368769122316) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 85837127663781805736280084) (lf 1080962875676033076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 171531867439144) (lf 8412634126500250615852) (lf 171531867439144) (lf 171531867439144)) (node (lf 15101272277) (lf 1053959968602800214) (lf 15101272277) (lf 15101272277)) (node (lf 8121147497) (lf 6125039693076896153626) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 8855247889082935050268) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758931077) (lf 8412553067204515938358) (lf 13758931077) (lf 13758931077)) (node (lf 6913040483) (lf 1103469879702585366) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695879) (lf 3408215) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 1026915279751708712) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1035930176930496570) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 666607518621007880) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1053965465221333032) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 8634103159368411021388) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007735) (lf 792710507210866700) (lf 1007735) (lf 1007735))) (node (node (lf 2214846491) (lf 15301640203) (lf 2214846491) (lf 2214846491)) (node (lf 846779546229620890) (lf 1008900882584829996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120960373571738) (lf 8855491123045232099428) (lf 120960373571738) (lf 120960373571738)) (node (lf 2105581) (lf 747685506053357600) (lf 2105581) (lf 2105581)))) (node (node (node (lf 319495) (lf 3440941) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 117658213859356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503843527) (lf 8855355989767643299894) (lf 15503843527) (lf 15503843527)) (node (lf 57731139264581) (lf 1103473179177041956) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 10805715085) (lf 3506533) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577765) (lf 918834384642424872) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 125358553464916) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 7969741112153366380552) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805764233) (lf 1026906483658555403) (lf 10805764233) (lf 10805764233)) (node (lf 1098981675319574692) (lf 98967589650476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232775721031) (lf 8412724220483030745172) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 7453232284685629177876) (lf 2023635) (lf 2023635))) (node (node (lf 12819095703) (lf 1026937272333533268) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 819754096281436212) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1103466580228128776) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953151) (lf 7969786163542802956324) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 614411) (lf 3391803) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 8265096193911231774748) (lf 2751766537) (lf 2751766537)) (node (lf 118760544960648) (lf 8855464076158700388406) (lf 118760544960648) (lf 118760544960648)) (node (lf 1099004218327990436) (lf 91267720347686) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 13690830888) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220432) (lf 131956428636256) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175161519) (lf 7305577262904345001996) (lf 16175161519) (lf 16175161519))) (node (node (lf 102815008792731) (lf 954857684640038923) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642841239) (lf 8412553061706957799468) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 1053958869091172436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 7305703369191469744150) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813457) (lf 1080989263955099748) (lf 15100813457) (lf 15100813457)) (node (lf 1144019321196298398) (lf 8265060178308352278580) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202833862815) (lf 1103472078054785036) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 7969876236634862157862) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3162391) (lf 7969903271426765963326) (lf 1335443)) (node (lf 29140078370853) (lf 85769960357916) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 8486529193584326639668) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 1103478675661520916) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 139275) (lf 3457357) (lf 139275) (lf 139275)) (node (lf 837765199746654370) (lf 1053928082765594652) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 59928820162629) (lf 8634031091878768312378) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500754985) (lf 5460866824533992112136) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457409680) (lf 1053958868151468072) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167571) (lf 8486457149184428113996) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 738667311682322444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521223397525) (lf 12214919222) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 7896161321232462676012) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967087307) (lf 8855464099248444571744) (lf 14967087307) (lf 14967087307)) (node (lf 1040507) (lf 7453223280784909303834) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 8264961085922410414108) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 117659958689846) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 1103469879971020826) (lf 15504023779) (lf 15504023779))) (node (node (lf 927837191354318982) (lf 3244383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238057828838834188) (lf 837768490630152232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1144016568390189114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 6125039683181291503624) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546515) (lf 116557292929035) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 1053967664244621352) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 8634112166567665778764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007715) (lf 7969930265536739541004) (lf 1007715) (lf 1007715))) (node (node (lf 4228112411) (lf 16107233392) (lf 4228112411) (lf 4228112411)) (node (lf 4094124077) (lf 9371972904725949218860) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 1144039658134372452) (lf 6510321741) (lf 6510321741)) (node (lf 2007261) (lf 7969849211738563002400) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1368199) (lf 3178801) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 128653330300956) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027382981) (lf 8634031089679745056822) (lf 14027382981) (lf 14027382981)) (node (lf 57731139018789) (lf 1103490771363348516) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456905) (lf 3424615) (lf 11879456905) (lf 11879456905)) (node (lf 130303739076749) (lf 1026920777309929512) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 14228062292) (lf 14966972619) (lf 14966972619)) (node (lf 15906726093) (lf 7010555456314998652936) (lf 15906726093) (lf 15906726093))) (node (node (lf 14563942549) (lf 94560953106443) (lf 14563942549) (lf 14563942549)) (node (lf 1098981675319459988) (lf 8412526040109193527340) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038939215151126) (lf 1008922872817385556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 792714905257377812) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1080980466318344203) (lf 1318945) (lf 1318945)) (node (lf 69823216705567) (lf 8633913994989921583156) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001999) (lf 1103475376321282056) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114783935) (lf 855774096133701668) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046832169) (lf 8855392004271011168284) (lf 7046832169) (lf 7046832169)) (node (lf 12175202411205714526218) (lf 1080963974181027894) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273252903) (lf 1103500667773452336) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (node (lf 1450159) (lf 15301640232) (lf 1450159) (lf 1450159)) (node (lf 132505178595533) (lf 128658162139236) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734799) (lf 7305586270103599759372) (lf 17114734799) (lf 17114734799))) (node (node (lf 12550643867) (lf 1080958476085461003) (lf 12550643867) (lf 12550643867)) (node (lf 855784546461073558) (lf 112161729380396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 8486511197877514797142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 7969849206241004863510) (lf 8523800663) (lf 8523800663))) (node (node (lf 2885984291) (lf 1144039658134208523) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 7896161325630509187124) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 792710508485935116) (lf 17114587343) (lf 17114587343)) (node (lf 3227913) (lf 8191327237512327004198) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 7969849217236121141290) (lf 548869)) (node (lf 11208532131) (lf 1144042957273284714) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 8855392017465150701620) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1103496267310956556) (lf 1843297) (lf 1843297))) (node (node (lf 112710479126669) (lf 3547567) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 8634040082585348653084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772262603) (lf 125356808634426) (lf 15772262603) (lf 15772262603)) (node (lf 127008828350631) (lf 1103503967650562116) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (node (lf 1433767) (lf 17046683688) (lf 1433767) (lf 1433767)) (node (lf 16174948557) (lf 131956831289446) (lf 16174948557) (lf 16174948557)) (node (lf 17114685647) (lf 7305604284502109274124) (lf 17114685647) (lf 17114685647))) (node (node (lf 1286173) (lf 12080701492) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 126455380754476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 8855464093750886432854) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783975) (lf 7969885235038023893014) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3326231) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 8633850931400998748188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295802051) (lf 8855473082258443518004) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397716005191888) (lf 1103492969312894996) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 81605370723245044590002182) (lf 3375445) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 819749693805658152) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 8634085135074296856634) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960349040680) (lf 6493884492663606050824) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14295408773) (lf 3473789) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 1026938369496236072) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 963882478497087564) (lf 1761491) (lf 1761491)) (node (lf 16175177905) (lf 7231889365801174908940) (lf 16175177905) (lf 16175177905))) (node (node (lf 6936696433977169445004) (lf 14228185172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911276715) (lf 954857687056285740) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967005387) (lf 8855491120846208843872) (lf 14967005387) (lf 14967005387)) (node (lf 1007677) (lf 7453250302382673575962) (lf 1007677) (lf 1007677)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 8264979100320919928860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1103472079396962336) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957261) (lf 3440993) (lf 5435957261) (lf 5435957261)) (node (lf 103915460059301) (lf 1026919677798285352) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 126457528238156) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 7453223270889304653832) (lf 7315742821) (lf 7315742821))) (node (node (lf 14429905047) (lf 774704900767711243) (lf 14429905047) (lf 14429905047)) (node (lf 33538661834789) (lf 126451891093544) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 9371999943915899535436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 679987) (lf 7305604288900155785236) (lf 679987) (lf 679987))) (node (node (lf 10805829787) (lf 1026932871938015243) (lf 10805829787) (lf 10805829787)) (node (lf 12685107381) (lf 1080958476622889004) (lf 12685107381) (lf 12685107381)) (node (lf 1843421) (lf 1080992561483350122) (lf 1843421) (lf 1843421)) (node (lf 1153055660864929980) (lf 747687705076613156) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1188972292462395396) (lf 3473717) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26940786663433) (lf 8265060165114212745244) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564335813) (lf 8412679167994082541622) (lf 14564335813) (lf 14564335813)) (node (lf 107598678076773038304034852) (lf 1103503965503078436) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7674638256168252833928) (lf 3342697) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709974640019669132) (lf 954865381221548072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 128657222615126) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 7969849198544423469064) (lf 15906676941) (lf 15906676941))) (node (node (lf 118757994446996) (lf 116557292929064) (lf 118757994446996) (lf 118757994446996)) (node (lf 4228309015) (lf 100067101294636) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881943) (lf 1026937271326900308) (lf 122610110881943) (lf 122610110881943)) (node (lf 958549) (lf 7305631311597431685142) (lf 958549) (lf 958549))) (node (node (lf 1297089471455674384) (lf 117656804851798) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 140200551866551) (lf 125356405981236) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321423) (lf 1103500665089097736) (lf 15101321423) (lf 15101321423)) (node (lf 17249067233) (lf 7453277330577507614758) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 972870984980430890) (lf 1106053)) (node (lf 11476983971) (lf 918820090991149084) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 8634040095779488186420) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 76974069186572) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552835717) (lf 3227975) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361732267) (lf 8634085118581622439964) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053955576194228418) (lf 12483231802) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 135805189808295) (lf 1103500669920936016) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182981046450943836164) (lf 3375481) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62125695688745) (lf 1053954470104891432) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 15704457322) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262452797646) (lf 7305631306099873546252) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 18143888187405) (lf 1008905281637974068) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606761) (lf 139649520484396) (lf 8120606761) (lf 8120606761)) (node (lf 15101272279) (lf 8855473100950141190230) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 8191264178321450680342) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 7822230220953321111580) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 9371999930721760002100) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397715736690848) (lf 1103503964429336596) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1695889) (lf 3490133) (lf 1695889) (lf 1695889)) (node (lf 33538124898341) (lf 954857684640038952) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 8855464078357723643962) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992207901063921706) (lf 5903624711100845686792) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 1144031961552699432) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 8855446073854818779212) (lf 1728659) (lf 1728659)) (node (lf 1153054011597390000) (lf 765688909446594572) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 8117414155484147122316) (lf 15033491552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295844221098) (lf 8634040091381441675308) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122060556353738) (lf 8855473108646722584676) (lf 122060556353738) (lf 122060556353738)) (node (lf 761917) (lf 6494001599448057430048) (lf 761917) (lf 761917)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 837755300651417628) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430036163) (lf 7896125297933001785398) (lf 14430036163) (lf 14430036163)) (node (lf 8634112179769926238370) (lf 1103500666699710496) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288604689) (lf 3391845) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125901) (lf 98964099989544) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 139651667968076) (lf 6375989323) (lf 6375989323)) (node (lf 7584194637) (lf 6494001586253917896712) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805764245) (lf 963856091224653852) (lf 10805764245) (lf 10805764245)) (node (lf 93091568025196665124454420) (lf 1144042956669141032) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834291348) (lf 8486466160781729382484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007251) (lf 7453223277486374420500) (lf 2007251) (lf 2007251))) (node (node (lf 10671579287) (lf 963886877550231636) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 7896026217641687826484) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 1103458883646619656) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 765702103586127908) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 106507) (lf 3227961) (lf 106507) (lf 106507)) (node (lf 57727112241161) (lf 8855355975473992138780) (lf 57727112241161) (lf 57727112241161)) (node (lf 118761216065732) (lf 8412724203990356328502) (lf 118761216065732) (lf 118761216065732)) (node (lf 130307497435301) (lf 1103496269055787046) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812127763) (lf 3457387) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 1080966172666970152) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418129) (lf 125359358771296) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175161575) (lf 6124985642184786214924) (lf 16175161575) (lf 16175161575))) (node (node (lf 1269787) (lf 837764092583575563) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8633895976193365557292) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1035944470581657684) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007221) (lf 747680008495218710) (lf 2007221) (lf 2007221))) (node (node (lf 10805813393) (lf 1053965465221333003) (lf 10805813393) (lf 10805813393)) (node (lf 140200551833759) (lf 12080578612) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862871) (lf 1103464381473275916) (lf 140202833862871) (lf 140202833862871)) (node (lf 3318163) (lf 7453340380972290916390) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 972874283515314224) (lf 1204359)) (node (lf 15235113123) (lf 1026906483658653724) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 8634085131775761973300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600452128) (lf 1103472078591655956) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 918828891648401540) (lf 3244363) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082649251) (lf 1026906485001322524) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 7896161328929044070458) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498665) (lf 134704670769240) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14295408787) (lf 3473785) (lf 14295408787) (lf 14295408787)) (node (lf 11216124826914795094032) (lf 1008922871206674472) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 17046683768) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262184165550) (lf 6493992581253686394892) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 85837127663781805736280076) (lf 98965107179572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 8633995055385167888428) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1080981566367072342) (lf 15101272277) (lf 15101272277)) (node (lf 8121147481) (lf 7010483408616565243930) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 100066027552796) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15369674949) (lf 837769594302578742) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433759) (lf 3424599) (lf 1433759) (lf 1433759)) (node (lf 33538124849165) (lf 1053936877918584872) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1053944575440011322) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 5903651732698609958920) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256632915856606773254) (lf 3506559) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 123153356161064) (lf 12550856883) (lf 12550856883)) (node (lf 51132995625029) (lf 8855464088253328293964) (lf 51132995625029) (lf 51132995625029)) (node (lf 974947) (lf 7231979437793722482700) (lf 974947) (lf 974947))) (node (node (lf 2214846487) (lf 15436144742) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 8634103141776224976940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122059885199514) (lf 1053967665184194660) (lf 122059885199514) (lf 122059885199514)) (node (lf 2105565) (lf 7453250305681208459296) (lf 2105565) (lf 2105565)))) (node (node (node (lf 581639) (lf 3457325) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 123155772080156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503909063) (lf 7896161326730020814902) (lf 15503909063) (lf 15503909063)) (node (lf 59930162520133) (lf 1103475378200330276) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 11879456909) (lf 3539301) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511117) (lf 954863182198259752) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 126458065109076) (lf 14966989007) (lf 14966989007)) (node (lf 7315497005) (lf 747672311913824264) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563942551) (lf 1053928083772227612) (lf 14563942551) (lf 14563942551)) (node (lf 1098981675319574676) (lf 7527082324569524437036) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232775720983) (lf 8486511196778003169364) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 747678908983590932) (lf 2023603) (lf 2023603))) (node (node (lf 14966579351) (lf 1053958870097805396) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148527) (lf 102266661453876) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 1103469878763061256) (lf 14832803997) (lf 14832803997)) (node (lf 17249067231) (lf 792723701350400036) (lf 17249067231) (lf 17249067231)))) (node (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 7046766629) (lf 8412670146501176623132) (lf 7046766629) (lf 7046766629)) (node (lf 118761216065672) (lf 1026920778652483638) (lf 118761216065672) (lf 118761216065672)) (node (lf 9003074083391570215076) (lf 1103496269324222506) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 14227767336) (lf 11879702699) (lf 11879702699)) (node (lf 12396716473473078771728) (lf 15033368672) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114734823) (lf 6051207673089068548108) (lf 17114734823) (lf 17114734823))) (node (node (lf 10671595675) (lf 1008900880973791243) (lf 10671595675) (lf 10671595675)) (node (lf 105015642742935) (lf 8486340038001930223660) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 9371999948313946046548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 7453277321781414592534) (lf 8121147479) (lf 8121147479))) (node (node (lf 1008894837821505680) (lf 1080989262411497483) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1144019321196232862) (lf 8412634130898297126964) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 14967038159) (lf 1103473177566429196) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 7969885243834116915238) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 972881980096708670) (lf 1597587)) (node (lf 55528357437477) (lf 94568469331996) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412128261) (lf 8634103146174271488052) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345490641) (lf 792714906532446228) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 253969) (lf 3490125) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 9371999917527620468764) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 44535388872717) (lf 954865383637680186) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 5682227753418909384712) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537312389) (lf 3375485) (lf 10537312389) (lf 10537312389)) (node (lf 131953275027628) (lf 1080980466318344232) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430150867) (lf 8634031101774372962380) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792527921232) (lf 6494001588452941152268) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88521223397517) (lf 12214255627) (lf 88521223397517) (lf 88521223397517)) (node (lf 94905178124558541550665770) (lf 8265096202707324796972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967087259) (lf 1026943868396666976) (lf 14967087259) (lf 14967087259)) (node (lf 1007723) (lf 7453232287984164061210) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 8412535038512355262492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 123157516910646) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 1103472078994309146) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187857) (lf 3277151) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307602444) (lf 12080021544) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 116561923440716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129207851638955) (lf 6493974564656153624584) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12282159251) (lf 117656804573195) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 1080989262411497512) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 8855473095452583051340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007699) (lf 8191327223218675843084) (lf 1007699) (lf 1007699))) (node (node (lf 6375596059) (lf 16107044875) (lf 6375596059) (lf 6375596059)) (node (lf 4094124061) (lf 1035922480349102124) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 8855491124144743727206) (lf 6510321693) (lf 6510321693)) (node (lf 2007229) (lf 972865487422292000) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1630343) (lf 3244337) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 131951865233436) (lf 2751782949) (lf 2751782949)) (node (lf 14564253893) (lf 8855392018564662329398) (lf 14564253893) (lf 14564253893)) (node (lf 107598678076773038304280644) (lf 1103492970386636836) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14026940553) (lf 3457383) (lf 14026940553) (lf 14026940553)) (node (lf 6936768500368374268044) (lf 1053942375476805672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695947) (lf 139652204838996) (lf 1695947) (lf 1695947)) (node (lf 15906726061) (lf 7453277314084833198088) (lf 15906726061) (lf 15906726061))) (node (node (lf 14563844233) (lf 98965106622504) (lf 14563844233) (lf 14563844233)) (node (lf 1499191) (lf 8633886968994110799916) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 9371954912317672259668) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1108019663920054450) (lf 7305604289999667413014) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 53328528793629) (lf 116557293224020) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216672799) (lf 112162266251316) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701911) (lf 1103486371437723656) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204310257855) (lf 972867686445547556) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 86321394720901) (lf 3244351) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727649128457) (lf 954848890963263516) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328513094792527882) (lf 112162668904506) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13208400238713586335814) (lf 972874284790382640) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 15435874344) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 131956697071716) (lf 15101206735) (lf 15101206735)) (node (lf 17114734767) (lf 675616916899020812) (lf 17114734767) (lf 17114734767))) (node (node (lf 10671579283) (lf 94566053412875) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974220161190) (lf 116559775957036) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 8634085150467459645526) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 855766399552307222) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422855203) (lf 126452897874022) (lf 3422855203) (lf 3422855203)) (node (lf 5033730115) (lf 8265096207105371308084) (lf 5033730115) (lf 5033730115)) (node (lf 17114587295) (lf 1103486371706159116) (lf 17114587295) (lf 17114587295)) (node (lf 3260681) (lf 972868785957175334) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p39034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230c42148bf91ea22fa438c8f510e120ee47a883a801b2474006483f923a20fa3d8c92b0f61249649487b0924324843d8491f923e1ec2485c9270f61242649287b08e93242c3a4490792121d22480c9070e911fb64808748801b1fb400650e581920144872489580aa2252863c0ef00a6431a878c05d21e11f3e3ce87cea1070f1c84146738ed619ca1acc76f06b10d6e3b7835a84a70174129425b80ba096a12bc05d04ad095602e825484b3017412c45498eda15220a6c05b029919c63b586708cf31dac33c46758ed619d233bc76b0ced153e3b6854e8a971db42a545478eda151a2a6c76d0a990d5e3b7835686bb1dbc1ae43558ede0d52834c76f20d1451e3f387c6a1d30c2487450e5a1ca018a8a2c64b0045215e3f587c6835323fc42b41a783521f140d3428b879a1bac17041bd80e606f41ce828b02e120be37584b888b7017c22d428b905e0a2a8a1c605109f149c2da482f909e20ba441c8c31105000e0dd8369000520a648d8828a2830da41328ad2a27f03ac09b513d803e111289dc0f5004544e60e480bca26f00842225135827e0412899c207047544c60a28578a25f115c2bc481386061c62189c25d0625029e40980a6a25b0e34647512b8b3618c2894c51d2085449e26b80bca24b1444318512381ba02f240dc8f510354486288872ea23f03640d8511d91161fe288dc59b0c4d446606c8098a15b0364049489585e242b2447c91d1129204617b80bc901b0c6c05e4065808a0252003c0a7101a204448d890d0ff2223c03280070891445e02e82f901794456285872ea227010c04d436f86de000a888c5090179443e013807c90971ff442550d3898e0144869510d8a1e02f2885c30305494426022809286e31ff4451436d86e20db482150af901a029a034c05100d1092685782489207248c4818748a17b0144130802b00c521260288064904b01440168064800b183c27b400380a2000c4618849048e002c00290bc8007014440088250005220647a8880901f0034053880f0fd9441e17e8718911324344444893910a224a882c209046d439687281e2a207011c1038236a1ff014406090fea20302ac18e50ff80f6019487ec7fd100d0a1e1ce8286a14b017485250fb80e60a1a43ac92310e9213e47a884c9017213c461880aa1f3184467950f781ae0b4c18e50f58216336286dc0d705a6436a879c20f05fe0a92878c2f904a543be3d88911124624823fac7f5115d429617c90a4922724544894815902a029a45cc8b9119624da454c92311511f3e3be85df0f9d43b619683d90741432e06a90caa1d712cc04b492d925e24b484a50e989b202f286bc0d321ad439e3978714a1cb20e43fec90d0ff921ce4978872900b247440250438e921ec48218900a1c7437c3e750e18ec6425486fc7b1208624b286ed02d119942e63a490b91199436e0218092a1b3011404b50d78072024a86ac90d111d434e200844aa1a30c04152400380c6000c09b50cf83960fda866c4d30179218643080a69043243441048619042243440847ef8fde2182865c1a32151207648d881ca157029c85587f8a19307441fb50bb86020fda422d0bb1089431e0dd8136a18b246c422482b923a20aa850c0ab2141430e17482090549222e48d888a901f247440750c185f60fda85fc30507ed42f609b8063103a42ee48d87f8902f247440b50b9925e240241ec83d216f07f485ac34d006a0892859c305070542c649888eb924623aa857c849014e1fbc40a424186020a8211cc23900260902856c203048d0c4e18980a710ba42ae48d880ca153010404950a780ba0c14852c20704a5428e02e8305040e095247ec9350e421fce3f988fca14302b41fb502f8ee61f3447bd02f0f351fde00a8021046d1fc649689330fee1fc447b88dd0e420994340509f8b062e021fac0dd06410fce1fa80b707e542763b684310baa151a84dc21104261d7a3fac7f5123142660a38382a12f021c26150958ee64212431c92310c5424e1e7812121231dbc1978356a11f417c011508d808608ea845c77f0f9d422609181aaa10f1db428f858d0bae048c2a450858f3a1f3a841c76d066204a41ab4905920a1d22419c83311572454455508181c20c7283fc8a7116724bc459507d87620ecc19e829e90cb2454432507b8bb2021c0f981aca0f30bfc14f50778dba172c24384b8a0eb184c463c913122a231a839c20b04120ed2838c3b1076a0824837c301053d41b610482c7053941ae1e483b4904723d44115069878e0cc41aa5067816a008a832c6cd20c71d9433390618f62234448a8924a0bf082c106875ea0bb1cbc17e905b89ca02f282cc5d1097d415e3a987590aed415600f8409081604cc1a8875ea0a717442615051815202c40fb504f971a0f24647504d8646187e05b81f68af7045411480228aeb15ec3aa85748c37187c30d87c6a09708d41168022a0931bac3a790478bb20f443e350458bb21f1a821c92f123d410618182a0a07f083c14e503d9222233e49188cea0770ae481cc7b110ae23fc49350378e9e1bac81ac5d10f8d40ce07c8103035540c627f8513017940be487902d925e24b26c0c7590eaa1a4418382529aa335446ad85831b0135462c285871aa140ae1e28b8aa053148c2928022a04f1b3c2de84a0a04b40941c68c3d0b0a30fa812caf90b0a2bea3cdc7630f35) (ReplayFast.packedGroup 6 0xb9207dc1cf01f60532430c1b710c204ea936c1d107560c041f8526b8d5a49a61ea832585060eba16cc2d901ae025a18fc325015a0c7a933c5d9012206c2932d26524ce2b3c3508c22a4cf1a9434f8ac6a4cb30c456686a31841498e3d792590bbe4986453925fa05a1f2a92ec5cd0f8d3db61b38f6ca4b718d433052598a3a160429f52578d022364466524f8a3a493a92ac7af0b02177c3e792538c2a49464648936a49f16043e7853f115624ca926c12106ad492e0948356a493173c3e352478b9e151a922c5270b61490e07a8184a4831d64338523f8a42427291ec8e7243948ee18083f8a473179c24752378a42151a836c30320d948d636c87c6a467036428c52318cbe48be46888eca45b1b84397522b92161fcc392522981b2025a913c75b0ced48964578924a44717242908548a443121c8bf521f9152233c32f87430a7947d620c91f4a43b1b14358521b8a42153290cc23106b5485e1988356a42b172c048817d035d484e3659211923e2394358520f828e48363c8857ca4170cbc8f752098f220e02903c51f0a95481621b854ea40722ac2a2520181c2189c0e6905ca24b1fa489251ff915614f28fec90b11ce1aba8fdc51f0a9147e61978358a3ef239442851f58a0a41da8f9c5950a8d47c621e8676a3df1e440a38380a3db08c483451eb852a41aa8f4c5cb090e16ba8f3c5cd23bd47963c8814723c7164c2bb51e18832151a8efc17d0b6147763218022a3b722ac29f51d98c86190401151d791ca247a8eac5870a7e14f408384190362130c0ee84e70c31474e29085ae901b0c6440651d187921f1a8e7c6ff017907ce0f981eb01794736097835aa397048c2a451c9835221e28e3c3090e2547160858198a387216c15e51c18b2a189a8dfc3a510e620c28ddd1bb123d46f648f832b237721cc1d250efa1de1e6a8dcc295075d46de19583a4a36b0c0c8d9c209053d46a603a806f235146c603a8073234546be097835ca35b1abc3cd91ab922623b28d4c4ed0945469e3ef83b0a34b145c05e51a38c6e1aba8d0c4df0e25467e06a80bca33b004411b519b8f861f1425c51998b9616d2480c68111be2402310c0e30c41447688e8062a24f07340719126902b0bbc1f040c58ede1dac11e407d85de205444183e08067031424c803300f9465e2e981b0a32b00b402b9193a23a21228c8c0390129463e26c8712a31b149c2d7518b839e03ec0c251898dd613028c3c367026d18be2cd86298c5e1edc314518582020cc40c251838ebe417c0118641047d46060dc90e4a2ff149c2e385e50b5d45f60a6856702d945ee07a81c7033a06128bcc239079e45de11c823b22eb0ccc1ab5173818e00cc24f807ca2931b6c8a45171830a040c2d7516f8cba3cea8a2c64d228945b634186890ebd45ae327875ea2d3175c3e351678822103c3af5165879e0d5285ec749073d21162368166848f07ec85e8845048d458e1978354a2c303b401a515f89c2116a8aec05b03aa02f28adc26b00d145663c487e70bde1f8a8abc6dd0d81455631f867090130fdc1fc83cb1011454e17e831ca273016c89c51518ffa2122310c62103ed453e37187c6a29b17543e34809866e0ed20f1c07b101220ec0f1505b83b2416a8a5c7170e2a1914360510f8b16147c84e46f38de602f2874c0f3029904360ea805b21d100d601a834d02190dee272910e86eb0dec1ba875ea0b70c2482d51498c7e1b0289fc6d90d810b8e1718894a21f1f8487550ff86560e7a16ec61103c90b6e16e82db0f8d43b682f823a8e9321f43a450eb86121c5a871c49109e94386202845aa15f417c11f508b86120fc2423c3fd00ad135626a845a85c7211c438839085bf0b8c3e182dea0ab141c39747d986121f641fb504d8086035416d81a5834a024a817c6dd0f8d40ae3f0902786120fe2497c0d921d5102e20584090ebd220618487d907f106f60c681bc870b24944648612837b03b40de437d86fa1d5c1c243958f320e52426c84d11020f82495c7fd00c5092602a824892531e748714927809241522bdc1250af506f617981bc850f01cc143400589960012491c2ef062d24863ce90e0923b01bc87f491b81c2413248ac1b7227d2436037910e920b1e8487648ff8f3a40ba359c79d2115018e028806280cf014403346b18f3e1ac2357c79f0d651ab63cf86ae8ccb1e7c35646638eca198a225c7650cc905c60388170848f0154123407d80de01f2144c073051105ce038817280af015c225407b80de01ea224c0570891092e02a824a8273014c09c413b80a604ea09bc053026d11f603a847c91eb13b4813434f8ed20d3a2a0c7670a8115163b385448a871d9c2a1453f8ece14fa23fc07508fd1f2e3ce87ca873f1e841cf43a58f420e921d1c7a107450e863d083a08a7b1d9c29e47cd8f3a1f323e8c79d0fa123be8158a5e8ccf1d94333465f8eca197a330c7650cc123a648a890491bb245446e48b7922a22da468c91511a1238e49189209133248c44c48539246214a465c90d11c521be486886e9033243440c4887923642ba43ec88710f921ae443886a90b7221c42d4837910e20da464c8cb119122be46588ae913f232c44f4835919620d2473c8ff11dd237e47f88de913b23fc44e48d391fe234a3f6c92f0fd9239649788e891b324bc46c4885910a239a452c8851149230e46188e49087)) (q (ReplayFast.packedGroup 6 0x25fe4da86c300de01cc4bf89cd12e61b8c36e8a0312fa272e8d88223078227268e188f292e72734361806f00e6272c4b986d904460f044e48a05857a47dc8d849cd8dca1bac4e5497f939a25fc37589a4939b1da4361806f00e6088c1e082bd10b64e6c361807300de088c1e082bd10a223948d8885511a2198434f8a050dba27324bfc7690d8625cc36e897b0f3e46c431b88ed11ce23444bf869f27394e7e19b837ea57b088495e539d92160d24330539b8e7a1ec29ccc5950a42491a9cbc5930ae94e561e383aea7271a5c10f86d524b5464e00e80110479001e00380010012464a9a4c2f901ae4d220d2c0d503494e461038256a71f1b3432f538d8c7e1b6c339538b8eba0e0a9c4c02923014e1e19883c707614e16874816ca707137c18186bd0e254e063c485270bf215ca9bfc5f924894df63f387e2a6f7011c099507f8a3a41fa9bccc81077e294a9b9c3bf14a941fe9b9858320fd32ae34f869919554dde20e9280a6eb4dd49bb86cf0d9a34d29bbd3751b6a1b4c6a153758d8a1b243638d36a6e7160c28e855ea6e3173c2a44dc58f021ddc3be8dc4a6df03940708628a6db1b3494286610c6e34f29b5c0dd06454da6085924ea6cf35bc20e8d40a6cb1b3433392e90e414d8e30884f6a323034c8c85361841208ea9afc5210b614d760e99242a6b71d7c20593598c92008a47bc77311ee1f2a9abc5bb0b0e4aba83cc20f20f14d5694e875f0d7e0a929a9c0c900c5489e1e69226a67b174c1e887e926794d469a88cd30b0633da9a8c5810b0a3372388c1d507f11c3e38780bb0e214d3e14a82e0a4af18d492b9284a4f31b4c32f49e393c627442c289ce93c7161c2c189e2849317542a641fb83f6092230cd2790c31078e0c780c303c53c8603780751e414d363f287c68273070c2ac8138a697172c25f534985ae0c72416c05f001e00640628e5c821f1e441c3402f805e06340874819903220b29a3c7590a994d1602f805d0f1a1a429a1c017001e165c099534180be016c3ac87530af91fd63fa879aa67f1d5c2be424784c2091a99ec6e50f8d092612e8248a67705f419b83b0a67322a42a24f998fda243a787c6370d8e1982783c63d0ce53afe3ac87530af13ade3b78ebe9d5f18d432f436f85ea0dba756cead1f3206347874ead831e06247834ea18ee61f2a74fc6eb0122130a74ece9f1d5e3a740c58eac9d3f3a7c750818d1d6d3a7e0c781891d3d4cde11186d50ccd4cd62dd8614a08b0f2c822533389221112998c6e10ce14b8636a92e0a65f147429e519587fa4652933c3d124cd41162e6817d03553afe1e790449d7b3af41348ebe9f5f09bc13f8faea65b0b0418e4eb39eba3acc1378f50a44f1ba4118922706a94cae02e805b065e0e0a994c63d0d214c9e3df80c505cd20560dc881484930bb41244fbb87920ec2279c4f3125724ac4514889802a006c01090290a95108e263849308fa108c44488969f6b3eec1338fb48c3b03840fb861d02d14c96076818d02e54c8e84d8252a30f0f2c82241c1838203ac8c35321882a1d7a98fc0a9080e0124011531da6361d7a93dc58f0c4e49ec818531b89be1aec20a848ea63311ec2d953078a1a07cc98353179216239c3325315849e0dfa989c05b01794c4602e80bca61f2444467865e9a6718dc31c8d32a5df01e41e292eea61b1dd43cd530b8f221d7a26ac47509aa11e2984c6370cbd4c1e2e9862ca60b072c93b53038ee61e6a927c5bb249d129e1e284a6a2931f0c3e081ad0356010404b506da0da4522980c48709814bfe31e8670a5fb227c46a44a78dae01e4485889d094d4bee3c88572a4631b3431b92310cc94be619a811d06b54bde46688e50cc94bd631c8664a5e70f44375809105c94bc6214843b00454bbe0cd88330a8544f6008913ca5db165c91152eb808a026a974c8d111f54b9e20c854aa5cb22cc2ae52e38b761d9c19683d91e094b8610f8666a5bf18d43b29042a5bb13b41c252dba4f2185296cd22524b14b5e20e8907920e4b56457853ca5a722bc48352d18dc21f1a967c5d9097d4b360ee8166a597176c49052c98b321522433c8d310cd4b1e2e7858923f54b163d8883703314b0e15882a91e614b0678c82ad1fa14afe31b8660a57b1a84330507fa0fe14fa95dc7a1244922c643588b08c2f24dc4648616a573242c3f9871ea5471b9417250df91ce21e27cbc90b1e97234c32f4f0da1be1f32782c7a1077a4a8a779cf051de63d2c0c68f0c9e0b3c147cb50fd915e14fa79ccfab1f7a062c79c490d804e212487e890ca56f1fd429f52b591d224ca959c7f31215476e8ed8908a563489429e52af8ec61e6c4888f45919e238c39e86609e0b3d140c78f049de706240c58ef2a55b0bfc1078254a5570be4954c20704a94a9e39b87430ab54a963ce86cb11c624c494852a38d960a14950c91f10e60e7a94fc7b3253b085410b875ea5371d7c10b83b4a53348a41e88094a52f172c922529584c207ec112529383a20eac0c252918ef61f32947c0e1251b072c05e528b81c2073405e528985ee0b04943c20905393b8e9438ee304d63faa943c27d04ca09ec76b52858d9a496a496c92d121d49ee02d927aa507149c8ef52818c6e112a93fc72124fb1fcc48b5193a326112293dc05f0ae949e64648924a4ef0c0405e52758096008a939c64724e31e3c3af526f8112) (q (ReplayFast.packedGroup 6 0x21cc4ba89a30d561f0c038807f0b563e6c839809d808608fa03fc07500de1b0c4bf807312fa0f0415e8859113e128c273885110e625d44d1883509220b644e989bf00e201bc039895b0136065c021860f1f99000635a898912fe12443b486c304ba1e7c000809d0d6e01fc037807300ea3ca44bf86c30dd20b2c4fb8f1b236223c444f916f09491ade000809d00de01d437280731e52262435b91b51e351ade37086e512d902764c486b504ba1e7c4bf84910ed21b0c35b809d00fd25be2478521080e1532495c06f00e63cac0388f031e5a0d34778819d1e1618b43078977044627aa43cc4df059f123c010841323be0a8a04ec09d000201bc03989890d6a1adc370823912da3c52150c013002a028614f80bb091d02764c486b50d6e0c0c4bf8491053e0084004c4df091d00064c486b5001209743cf897f09221da436189cd059e000403fc97d0dda0f048d44001814203643e087b501aa18b406980d7015a0974167897f09221b0c03a806f00e61b84000807f013a402c8048fb70c1e25dc4e589ea814746c411189c8813b02b412e9079053e0a8410492330145000604e800100ea01cc04d801300860a7c8058fcb1db240247db897912560012050c25d059e25fc24887c10d860264050897d0dda0f044e2887912ea27644d140a192fe124404c87c10d861b8405089d912dd02862488097008600e404c81870f3e1da404e8001014201c403a806f00e627cc8058fa71f963b640cf89791f6e018c3ff883b03ca183c4d249f38922025c02080430072004c04c9079053e0c0417b896d030e01c403a8f9d1fa63b1c7a78fc31fb2067c13393891f5927660be85b2859f25fc3e087bb0f6a1b0c03a806f00e61ba437282db059e27dc7e591b111e2227c252865d201927364c486b512fe12444e680af01b2034c2478407081a11ca4e6c97f09221adc86c8097002a00e424784d309b611ca4dfc7c30f8226ee0be89ad8b621d741da4979844208744bc46b78dca26fa12ec97f0f821b0c03a806f00e6280c35b86e1078209724bac07100e646da4aec04124350b663e087b52381098605680af053e008424740098d6a26244bf87c10d8601d40378073135a002450186b70dc209764f98223057a216444f84a5083210744e689d88013262435a89ad12fe12443b486c300ea01bc039879f1376002412e8f2904c2086c021809b0f62470c4ba426180e601d47e5806f1e521da44bf89bb09220b6404d804104c10b6603a807300e23e9c0378f29034209861a68f5884bb00244c486b523921b843b489ad137601d4037907904ba02b414f82a10026082405180d71e763c8478d826305b1028e370807500de028c4b68f1a81471b844bf84910d8601c403a80d3013609840d083ab014509764c487690d6a26b44dd907900124724370895d0e4e08e403780751e363c843708f3304ba0b624dac4e512e30c0c05e496d936a25c24aed0790dc225fc24886c300e201d404c8097002600e40218041053e0c0417b80a304c33e7c7ce826105b1028e0c3807500de01cc0cf80a304c225b44ae8a0505b325b4111895c84c3098476382671fa5098612e82611dbd028e7e18fef1eaa3f9c7d88ed304e64e22004c9890d6a4724370876912fe26b44dd879f09221b0c04e80090002028c038807500de01cc26e848f0042005420685ab047e484c7818f9b1f4a025c16c80d31f463ae413980630ff2222c02b863923f9484e181829ea3931da44bf89ad13761e7c24886c312fa1bb48d4c90b138b01d403780730352227447382bd094a1abc10d84190c6619d24ddc79f0d861ba437289f723ae46c24d6c3c307821adc4ba895b0dca251a4bac97f0f821b0c03a806f135a25f43708979236223c444f84a5083210744bd8974935b25fc3e086c300ea01bc37486e513ee46c4478889f094a106420e89dd12f71484091854c8d6f280c372897a8d6b262435b86b4930313b430946b7935a1adc4bf87690d8626ec36f86db130221640d4889f2352274c2f489c50f3a242a35bd2330dbe26ea35ac9890d6a4e8c35b83bb13411ade35a93a3135a1b0c03880731376268436f86db065626048e483a48d6b25fc3e087b50d8601d403786b50d6e128c273911a8d6f1adc36d86df135a484c36188a110b626060378073273a25c235ac6b70db61b7c4d692130e3625fc24886c313a613b48d488a1113a216c35a8980a74726b43e187c102fa16c42d9875d076a1ae44dd5233878225c235bc9ad13751ad635b807500de01cc35a8707201248cc794539d857a26d611189b493031da4485879d13014e6e3b487a10776242a4b7c3bb078225ba4fec757075d26060378073130227bc4fe521387860f044ac86df128d27be11182bc93a725fc3e086c300ea01bc03989ef0dbe1b6c4bb89eb0782088c15e8859113e129420c841d13a6273629089b18b32151a4d6c97f0d8601d403789cd12e21ba49cd88f1113e46a425284a309ce4e74361897f24264e6c478889f2352239c49a85db138a1f2c4d8877d0bca26b29cdc07500e64872909c9cd24261ba44b8521392fe1b0c03a806f00e6484c35788f1113e46a425284a309ce4e6c9cec9b5273a26c29d0c17d26bd4e7620e87c10f6a189c2ca89a8a73717a44d852138c6e26d24e6c79f0ed201d403983c124252696485889d094525fe4bf86e71349) (ReplayFast.packedGroup 6 0x3cec799495392a6281c4ab4f5997c20f0c5294f55980230147a7c765140d275e23d8433086a008c4a6c98b13ae25344ea87690786281a79dc98707862522799c9b3140e26e2796cd011e530e2c6204f158fc61e1c9c14edf99fa32946454ec78026004415280b703093a6e05680ab054a00740c24c5d9aea0e2c62e4e2b81ea04ca70ec46b02c532963668e30948f1b1467f49ed94fe0e2c51d498f8a12254621a84c28d13394c74d860f1d250c4e8ff88ec859b16b40b785cb0902120c141847b00ee0b2416284af09560b3404780890d120c4c3d989511e4e263c33b875b0ea60c0c9aa498f931e1da470e87691e2a27b45458a470d8e27d24f6c79f0786471478588310d8e21cc8db8ca493d31b143638d9c931f2f6c6098a311cc23b7c60b495193da263c4a889d10f3e3c2c363867913d10c4e0b7828308f60a9c3e387610ed638ac7938ec7062638765228c991aaa38746ac431382de1dac715876105063c54795831302162a2c5238e1d8d8e38c2189c3031e420a9405e801d041e06cc0e381331c32384c70b8e2f1c52388470e805505ea034426583129e2b2a3c65383c31e293b1e5ed8c13146239847638c169e4f0a340c080bc9c5727a44f6898f12a22744363879f1e151a2616486891c5619e4141847b17b21da45228e5199b227c63cf89f119a929161dd83c314892b2e565860b0c223942790c3012526074400b80bc9e371b143638d649ae71da46b98c9d1ac61b344fa4bd9980228bc5ec8c051cc23b7e3b28ec78d8e18dc1df91fc9c57060c1488e15934e008a503c79f13e31b1c76f4689859219e416682c500ee1a2476389f093eb0eec71849f18ece05bc141847b026627d450389f1030a071c7958e2b1c2a38c45268a490f3e3b7e31b91fc9c631e848de4e2b9dbe3cac7934e1582163c2c7188e2b0c1e38524f8c16f051a060405e89f11e4226e2503c76702de0a0c23d87e5140e3ca47958f270f3e3c6a795c3bb0786290a794c7ad1e4e1b1c6438f1514b13c9e52e8c8b1e2b042c19591bf0331281e0b7828d030202f44d98f15140e3c863cf8f0b1291281e50389570f3a3c2a78ac6c7137127d6949816f050611ec3e387510e961cbc4fa8185231602c4011820f070e3b6478a8f029e37247c785887311ca1abc3a28637074a292278ac79f1e16297c521921d11ce4e6a785c7670786042c9624f039a1e3bc61c58c449db33b6476fc6c50d8e33fa76cccfd0d9a3432500cdc70d9a36da4fac28d030202f402c805f08e527c64f886c50d8e27d24f8c9f10d9a2802769c3030e291a262d686891d8f00740c1910a97a328ac5eb8bed077e2f4274acbeb0d8e2f9a730c7a10f3e2f726fcc5870b023042502ca0317de2f9c502869f17d92b2e727860f1d291a2616682c50d1127de0e381f68d130c0c949828308f637e43d98e610e32261c011929d0f1e1a242bf8acb13ee3ae65f78a051d3f1a8c55f4acb93e6008c94e878f13ee1b1c6168acb071a2f4a730c7d3253e261c0114e058f3e48426fcc7c70e961f8c8734c2b97ba0efc5194c238f3a1e7c6174bd1a3ae4872502cbef17d62f9c5f893030c6e46ac3574a039406307c3628c2094071b343638c2a93ef2f44563838d18451a263d9830313ee008c94e87d30e321a2423749f780b2017c23849f393221b1c4c949eb8b864bba279c0cd09e5129e2e284a693bb075c8be400384d6000a4ecc77720fd274e0669362939b1a4c92b49cb8f764c9a211c77b0cfd0ffe1ff842293933ebc7da49c7a5864b024e2c52723c926963be926293471b3495e497f8d8e4dda4bec6df269d00be076802e92f3172c980497780564a524bac2fb251d25ce1e5921492db1fa4890495d8dc64152143c2f3050d001606880049247033c491491d804e24724adc5cf23e525662e689d892ab17249d049478bb23a7a495c6c72501245636292f490b30f3c92646b98d264a1235bc1d920551ad62dd92588c43036494c449b8b9a4a0a16cc1cd0c4109860298914847f0eec4ba419786624e52051c2ff207d027604a804512b9000600087af13121f043da86c300e201bc03986e50db21b8c37081970b8a028c130809d1e0608fc24784d3047216ac4958f14847f027437286d90dc61b0c4c480010f5e1b840cb85c5014609842de806f00e6008400a8407047e3c9c78a849b1e563cbc32e851113d509863e0887909ba097624780212425028e037807312b2251c0518954832f1b84371871b12e6271a04ec6e50db21b8c04e80af09a6136c86c8097007211ca04ec48f002a101c20680972452034c239407f8dca1b64371807500fe02bc4df809880ff1b9436c86e300ea123c4df8015013501d613082a1012d00064c487690d8601d403780730d6a000436c86df0db625f44fb83c104460af442d807f013a38143d8409d80fe000436c86b50db627dc4c4897f00de01d436180730dbe25f41e08223057a2144439897513461244038809d1f4e3f2c021817d0135027603f80010db21ad436d89f7131201bc03a86c300e61b7c4be83c104460af4428887312ea268c42d87690536027473087b080ff000436c86b50db627dc4c4806f0d8601cc36f897d0782088c15e885b0ed21ae403f8df90f6101fe00086b90db21ad436d89f7131225fc03780750d8601cc36f897d0782088c15e8859113e129420e89dd10a2)))) (q (q (ReplayFast.packedGroup 6 0x27841048672a01322bc48c9302937b27cc4de8f9c9cc31fa47304e3993b62fac3ac874f0b961f1c1638c130e9e1f1c1dc82c312ba38e27f7c72f095219da7cec2a50166008a730cc8b19e629746738d111cc216042ef810b0efa0f541ec853f188a229c1c388b31b4f04d42ae49db97d61d643aa874f0a36276c3f3903705860b1c88a8c1326fa0f541418da693b73e743f289db1e561d9c4c1cc8b1a1a339c67e8d0f26a21e84366877713053e762e582830f8e1f8c16383d51f3a304c6d3cf2b0ece4022653cca71b4e3fbc6cd50099916343467e8fef8f420cac36692a09f3b1bdc6098f2b0ece322c6738cfd1a0a1e8419587810c6a42f2790c8a71da740b494849db86060a944dec2091825260e471869f1f4d06462e585b10a5e1d743ac87550e9e146c9228483050611ec1e482911f761f1c1ea81910ed226f43f487e713063d644ed8cd89307120c23d8ec71306008c4f98361078629645318a6114be295434f858311fd25365038dbd129a36ea4c1c7691e76260c4e14ec79372008c64d89f31c731da46888ce713c3343467e8d0f0d9a160c34f8c2a937b0a441468481050638e44de8ed293b73a6c4f9802313b625344f04e9b940e35944a68d689cc3297467393691a2126f61f389bd1c2b0f0c5eeca61148f0e2c51b49bd890611ec4de8cd913e227cc70a49f18ed227c24dec3e7090611ec7818a4713e6008c4e089e312921e7c3b4810b0a7e22bc49286c51379291e3b48a071a022f7452c85870f3e1da4085853f115e291c4924e3987aa1f9471c8f590786295c5318a550696493a71cc4810906172c1e4804f22ba1da41ea847b1c72008c4f98e61140e33546818cef14b2042c9278ce29cc333646888cf314ba042c9278ce69c7301740588a0587060fe20c8c5cb0b621d3c1e487c70eba3eec1ea82910a5e1d649228483050611ec0c88a0517d62fc45f6921d11ce24d43e687730efa3042712c9350f9d30be61787cf181d384609990090045281623d87e7140a1eb47ac8beb1e76008c4f98be51bf232965f38bef17da2f8c31b869f0eee46b2502c99108f62fac5038987140a008a0c8c5cb0b621d3c1e487c70eba3eec1ea82910a5e1d6492282830fd21f945f58ca51eb22fc45f28a2b17c6493c0c89254994b2644241847b140e264c502cbe713e711044ccc2330ced264e099802312a7414480542cd8a0e10cc239400789020a0c23d816f059a001c3f487e7075a462c74d8f2112a61da4795899313321b144a68e3119212666240918b1d363c848798d1307160df46234993a1e6343c1c5837d1889254e611847b050627ca1d6c0070fd21ee42e58481090611ec1d6895307863cec52e8a5f14c23c9c28680891fde130c52c84191f39254e1d682910306120400387e70fd2172c241847b1326254a4cac57f0a8a14f4085851d0b222a1a4c9c7690506270c4dc8983929a26f21d6c2910306001c3f387e90f72172c2408483050611ec1d68f3b1e4e008c286808909863fbc02582e926de15fc50243ad8522060c2e5848109060a0c23d83ad12a73c9c011850d011225421d6c993132e26644ca87631299001e00385cb0902260c74d8f21075a3b4a4a6c79d1d8d0d863b48fb0800f172c24083c907561f1c3a587e31da6172c1e487c70522060c1b084810906142c3138007009f02a4044900d0045001e3b583ab0ed20a0c23d8f27009e016402d805d00be3cec9a1894d12a6042c7178e211c2238647128dd11c52071417a84d10ab203340034bd191d223b21b0c5cb050611ec1b08e61130627ce4c58bea93231d8c3b38c0893172f843b38bd09307142c31681c7030a007488543ad8b96120478a83030a160a94316801906c7071c05e43618b5a172c2408483050611ec1e48183075a0eac14887c70e961f8c1b08f2700461434044862d09860384652436198461dac3a5876100b6017402f89911326265c4f9898b13320e1c2be86370ee6260c4c686af0a3a23b4474836306c238e27f7c2910306172c7f780230882130a806c50f0636130c652c04b05d130664f4879f140e242c91e8d9c97bb2f7460bc3c314ad304e219867697bb33bc3b48a0697a71da46cd8ca7194a369a430c05310c1255e6098c171832499491842cd859a255a522c79f23f9255e52289570952141c97f938297a32fb43628bd0948b3f642408e9b1e42255c23d816f0506141c52290f3231605bc1418bd317ba3cac3b3900c98eb36ec1c5837d18e940361418fb097bb2f7476fc3bb078629325eec76717b930ae3ce88e312224c0a5eec16f1dbe34325e9c7671cc2280c5e88e610ece2f7461587b110fa0e94196837d17a5402e02d900980b2058a7f7c29103063c9c01180e504660ba27ecc18112ae12042848f27001e38ac7ec4fe7a3564c327ecc05b00b207dc0b14fd3a45e19827e6c6c51b753f2e5308fc3871e28327dbcafd071e34027dacd0f071e2c027d8ca070f3e33fc763d21d0d8a475a64dc3c314b929165ec8769148a35cc78d8a071c62326a4abc9570b963b1c2614faf8f721cac7d6c30321853e9e488879a9d8f3b1c7158e9b231627dc70e4fa597ae3e8e1df8a2a9f3f281c5f34f9d8d3e48c27cdccb7140238c270ece1d02cd275e2bf816692af172c26184830506060c14889d70b96130c21987670522060c2e584c309060a0c23d84350046) (q (ReplayFast.packedGroup 6 0x82c18483ae847f0f242e58007135a060c241823f0032003c02d90511c2108fe00383c9090612042e589ad0306060411f83af075b0c24037423f87920cf44c381f3901a008c04782e483230f242e58481000e11ec4c987e506c20fa48e8876100de3cec4dc89b300e31e7c31b86c7262d01be406926f0179001e00380910bb2120c24081f2800f001c0c8898913523cac4a5807100de47144188873047e26820c8c833075a0642419c291000e01c403784830322060c4a18945059212bc047867700464d0449d8941127a24e449f810b0786066441986b4928b3f640c849438322060c2418291000e0a0c23d89430046023c7ec49439286251479d8f4ea36f17542549236a363053c2ba51ad8f121d7a8d4c6330ce144d69288612918f045c89a46158c2a231c3cd513b8a8e1524203913a9937326c5f551a3a2f618aa799c52122f9265e79987630ed2265a8bec599213945be1dd8c8ea2430e3c58350ff802a08f2879c38b1875439e3bc8c44a18714a401150bd8d8e468a83fc147272d41560839266a09307a405e503f8bb2244448c88a911924752815c419128d3e967958fa4a01b1e342b9500b84be1a02331d0b90cc53fbe45788d49f97105420386709f631e3c1bf4ec79d8e2fba7d7c52b00453eb60858a5c9f3f1a649864f9d8eb21d4c2b94f9b88664bfa7aac69911fd3c6e3a3853e9e2b0e2c6234edf883219da763c3c314c13a6e67385750716051c6224e618a0a189a728c57f0b0615cc6074e3991560d2c29f4e318ed2281c52c4d739e062faa657c6350d261b347cb4caba44a150a653c639148932963bd87ca98eb03941914c2187ca0e0260cc3c314bd2f661e18a6297a71da450383c31f9527d6295875e93d314ac0a4920c937b487c488499387d60d824c1cf591ca10b1e1e487e911021f1c98282c692af0e34580494d9eb23d52440c7e90c590d863f287e30e961f1a163c7511f75001e24184810b96001c04881f386c2264c0bb81f3058d1d26180930724ed07ce3a4809107a226f40f942c781220d841e882c71f591dc657183a3871a30ca163c957090612042e5809106c2264c0bb85ad0e9243cc16383d105ee204415280e101ba039493384c3020e0e8c44046b188ae4e021d1c4190ed205bc141847b07461fac3e3876b0d620eec74d8c19129a30848db46b18d6232021d1c4190ed205bc141847b07464a7c3b887d50f161e1c3c480fb02d615fc2198983077627d450386c518e9260e6408c8f0a8a22bc48c879b10ef32ac64643a38ed20a0c23d87c71e2a1dac1ea83a31e3627d464043a38ed21ac41dd83a3140e38c443b86c513d222ac4f88dba8d631da464789830f5a1ac464288ed115627c24c1ca071c0a1b146574881883205bc14189830fd61f1c3b5888119160eec5e98bd9236d30862c3920310ed260e20c876902de308494f87890866322c1dd898298431da414187c71e2a1dac1ea888119160eec1d18ca717b321dc4558d7313e3161c2a24957890612042e5809106c2264c0bb817b058e255c5ec89f117d52f663a4809107a207ce17482f7102207cc286862e93270f440d781ad0b6214bc4c982e90412011c7ce49938e9203840f4881092af0b1c1b0874901220f442e5848109060a0c23d817b0b5a05dc4ab8993060249b493b82a50f16082494e82e90ed60c2c0728a0324ca130c20c8beb0d6223b447588d111f24c243908c2092af02441e8847b17d6255c4f882e892af1d2404883d11022038407284c308321fac3e3876b24ca1a244ab49f1850611ec10d82091f3a08cc5018bed157e2f9c90e86370d423f4a4edd38502d5264e04883d108f63c545f589bd13260ba24dec2092215264e3a4809105060bdc40882a501c20374072929f09861e2c3c480fb02d615fc2198a031949262e1dd91b691031da465b83bb1f351d2600c80b305490d8604883d10b961204241817d052225cc0d685b101f2053c3aa875d20923eec0e5836100ba0e0c4404361804625d402382e8858f12042418361058602441e885cb035e06b42d880f9023e0f447ce81e9058d0d862418481058602441e8817b02ee0b1c1528f9d05ee0ba40258507128d0b1e00c8209101a0ba2161c09107a2172c146817d052225cc0d685b101f2053c3aa875d2092013c7dd87e5260a072c02e8a04800f001c16185cb0b621d64297819109060a0c23d9379058e33644de89f0858f120c141847b137a2f62161c0070322172c2d8852f0eb21d3c922848308f6276c3a482c7058626f41418f2b06c10b0e2e58483131627cc7ce82090cee12bc7d787c705863fba4c5cf2b0ece0a0c23d898b0fd2281c4c949e18efa204c3e586911266111c45b855a932734046718a5919de340c3bb810b0bbe498435a498b8b961f1c161895c858f1e7c141847b1316120c1638fa50fd20a0c23d89e113e6264c1048677095e3eba163c5cb050611ec3e383b905860b1c7f789e098271f3c92893348e9306442e585b10a5e1d643aa874f0a364914241828308f638e43a489bd1e561d9c7d8474985061f9437b87c70fc60b1c1ea8c131e561d9c503879f19c6321c67d832b21fe18e43c087489c7306447d2847b0906172c2d88759032214bc14189bd13c31d9c7cf49db800e06442e585b10a5e1d743ac87550a3649145f589db1c723b7c8798e610ece120c6738d111d8e) (ReplayFast.packedGroup 6 0x26f4986423f93e208fc003806f0792064c64d876708f62fac68889b9199233cc3ce87e90b8e260c4d6876b030233f4369841d124a0c4c457880d132a35fe2698626847f27c4003806f032635fc4a5823f14c629845288a5713061d2c3b58a590c6e107474a8e510afe160c2b98a5483e74bec0f9423f8f3e0f24003806f03261d9c8288d7f129646fc3f485c7130626b43a8876b02de06041d783f91f5a042c1e1823f23ab1b248e4c6c719893eb65f78fad0afe160c8e1d2fb17c546fe4f891bd97ca33dc4fec38f15f508fe3d88f0b106e01dc0ca82e5047e07744fe4bf78d921b1c5fb49fd8c5a134c40641f383e615cc1fc89fc93e327c47dacfb517d527c6003806f0c0e27c460e8a60a0a302b405d8319091e0b9400a80949aff1d742d6906a93e31e7c0c989f10ece001c4a58d7f199a2fbc58286c902160f0c3d8892510d622bc35a8ceb0a4e41442bf92fb07123122828c5450a7e10643a3834f043619e26bfc79f0ece161c6bf810b078626a43648925071e0e2c4578ad30d6a14fc57c851b241d35fe3b58bf1157e35fc1c68bca9aff161c19b905120d624cc2d689131afe4c0c87cc69d17d141463b983c9066e0ebc79dc3d50f9927c60c9800700de11ec4f88cf314ae365679d879f0ece0f245f28cef1b2a330a79dc6c90d8e34a24f8c00700de3cec6878c9b14ba1d9c5f58cfd1a22332408586d30f3a107449288af13e13cee0c9800700de11ec79d8a611f873f0c3cf8767079234046668bef1b2b10741e189251216227c4698d949f871b243638d389e77001c4a5806f0b0e3f0c79d4fd981b202527e1c5870f3e1d9c7d6810b07863edc3638925071e22bc4f8841d15e93ede2c3879f0ece331436489251e5222bc29f86b50a36483c6714fad97e22f9c5ef8637083a3a7c7284f3b94b2298c5288637083a394474ac6a31419394693c903d260538c636486c714d138ae20e89f09c2b26b42d68d7e9c2322bc2a24e058716312a6cac97f094a086c03b82e69aff0cdc3c7931c995701c45fb4ca789ce189a60ecfc31455303e1c58c3897bb2f2c1c68abe8327064c00389a0950f33344d4c38f15e9268626f89979f96123a4c1c7e90b8e47424a6d2f10ce11e9e29781830b6112862bf858309422a1a388c4d3091d1286293900c86271b4c492889f0942139c39741938506001c037847b03261f9437b83470626385437b83130e223d3c3d38d0e90d321a443588af0f621cfc2a147a79e9e3bc2388c6f7062633f43b4899719890c4e4a68bef06261eb464d8be717d242f434a88ed11a24c2420e8bde86271d9c1898f4f17d50d1e1f3878b0fc50c4e5fb8c1f127e30720c9c283000e01bc23d81930ed2260c0c98283000e01bc23d831319360f0c52c8a51217a23b4468897f04422832189c3130a4e064c3b4828d0506001c4a5806f08f60d1c7a787a70afe15cc2ba92fb0eae1d2c3888fbb02de16948e887e91a221e744d0841d0da61ec44928837113e12844d48a9d0b0e2a3a4d4c10b21f206524d0cd450b0e34b23d3cf4f199210743698fad0ed2151445789250f3a34421a3c3130a4e064c1468283000e252c037847b068e15fc2b9857525f61d5c3a5878d0e223eec2d291d10fd21e9c4d08db70b0e366a4d0c769132f24fc67d47a79a72161c6944347998a33f43b4879f0d9229144928743115e14fc0858e308627064c3b48283000e01bc23d898303261da4141800700de11ec18987a719360f0c5ec8a5914aa29443be8637217a147447688e911a20d1c4bf493f8d92329a189c1930ed20a0c003806f08f60c4c7a78997127e372454e8d451b2a1e74085841d0da61474655493f8afe24fc3f485c70a22189a4cbcf4f0ed2339c52e8d1119921474085879d0da6476a49cd2250a890c4e0c98283000e01bc23d89390fd2171c18989a10afe18ac31380e309a6265c79349a199fa1e7c3b48ce3198a296428e86c90216476a49cc93919f9250e6cf85811b1124e63b482830f3e38c40858ce319de331435a86c924490c4e4a18944832711ec003806f05062534146894b17de064c3f485c723a2250c3a7874b128a060493d893919362f7c5f38be3083a42f428e8583062524e63b38c231272307c6078bf91ca2147420e86d3256124e63b389391c09064e23d800700de0a0c5f7894d0ece2f7c5f38be514562fac74a841d217a161c50388ed11e222ac44f8545032612924a9c33724e5252e20684db091d25162d8875d1f75250e00383ab128316c42098008927f161c2c18d7f140e35ea49cc6c91e9e2fda418c46f007e11da037c3c90b9a05f42d889ad0a5e104c148848f20ce022c08f81ae800f0f242e58007137601ba1d6c4df0759082e4fe87e283e707cc0e881d5267e0ed20f9c3af07661d5c0e7857c83231b1c494406f800e01bc2e583c9090612044d681830302064402c805f0599064640681f304560b82037c0070792172c4d6818103061204241806f134e0f24418406f800e12042e583c9135a06040c88833041601ba11fc00f003208f4173420b801e38ac4a9406f800e12042e583c9135a06040c88833047e060c0b78483101a01bc0f982e105ca082c03b83af07c63ed449c8bdc927b1e7c31b86c71277418433049398f3e3c2c3638fb690670f243f491d10ea21d2c1d783ad00b601740598a049063203403781f305c2))) (q (ReplayFast.packedGroup 6 0x16c43ae8d03170a33bc67183b107821b2c4f0c5bb0bbe0f544904749984a01bc2e58481000e278428587e9110228ac1e587490ea21f1a4f0c5cb090228ac5f88be502fa126c45085870b622f8c83c851b0eaa1d642ef89e08e930f2c0be88a103d60ec44c3874893a30f2c0be89d0a23718dc363892b0832130c3978077061619948fb82be9e37021c0f781ac984b01bc003825d184a343c67e810b0786170c2e591c51e36142c88d4f1b9712088c36a87671a2233cc3ce85871e3547163b387e919e62e24688858704461b543ce8f1b921221944558f1b069d41463c881470aed3096003825d08f6414461251bf8a1618b2828c47b000e09741e185c30ece01c4003825d1f5b0e3c57e425d84ba2faa616c50b0c4d2a1e3c684570ae5299e83c939e931f020c4c7406f80de26845338a870fca0d1c61d838b19b92a1e4d08be114cf001c0378a8714ce30b452e847b150e296450f8a51078208562e08214985b28ac543c5cd11421bf41674a6780de001c5338a87185935ce25292fd089530b63d4810b0786170c23d8cc9171233f4434c07910d120de20e8079106d2a1e003806f14ce1f941a3847b150e30961e185c30ece01c46804a87875a1e7c08583c30b861d9c3d8892510d622bc1c58fad1f863ca2533c6f708f6097444dc5c317f22d7c3d48c1f184a107403c8635094a226c46892790d2a30b212ec47b0b86299a037c06f04ba2a1c4508d72950f2284543406f84ba22840378a5300de33644d0806f000e11ec8288769078611ec5d7505196b230041e28fb78eca01c2728c76307862ebe0388cd495330be406e831c80df0974450806f175e2972250c41d153a1e743b389251212418c45788d10d2a112c54c8743094214f25d7c9a1000e0974450806f145611ec4508baf17a31e7c1e08a51137629625d7c8a1143d26ee20e86c90ece24944848a07113e234425282b112fd22862e683cb137501be4d08007114201bc4a5847b175e1ea408583c308f62f0c6a280791b6e21a63b38223083a21a4252834f113a1d044854bc588264c825d7c7a907861d9c4a08cc900f234443ce8925113e129420e8cfc92831ea408583c30ece2e5c5db8bc5083a1e74492838b115e2dbc2a285430afe160c28d92fb175d01be3b3847b18462fe45af86d7078a394403748a193422f4412e8007128120de08583c3094a226c45088ab106e150c8e2851b1c2b05bc2d84941875a042c1e1879f0ece11ec3d8892511c620dc44f89311c2a3edc4a087c50b8e169482883b3076a01e410a83d5066e128c0cd8dbd18ee367c30786b292833edc3cf83c3075a414403c8f0b02de2502828c76708f601c469c4fb7878611ec10a8bba9c2b1d9c3cf83c3075a2494457889f0f6221ac41b810b08f60e2c70a87c50b8e16941d983b507aa0cdc7d68fc318f2314c637892100f2128c307819a9f5b1d9c7db4e15875a11ec7d683c302161d9c3cf87b110d624944578fc3113e20dc23d8e15198a01e478584a3033605bc27381dd0b624914316851b0a7e40de2c185871af53f0e3b38223127a0d3c3a387990a7d38563b3879f07860e2c48588e708f61ecc3dc89ad02de3c2c03c92f5198e385461c4fb780e22db27d6c3c31e4f1d9c0388b84875b1b1c1d64bd1800e2f446af879f0ece2d541e28e51924a227c23d8bdf00f2129420c931b0ce1357e36586c916ad346649887cc81cb039418e4bd1800e2f42655c76716ae0f146554bd188f6299e5f38215140b0f145aa42158ece01c2050c0a1054201d483c821493a316c44c9c74f0f8d085616783cb02fa06b405d80b90912419c2d881af20fa08543aa814f140925161e08b7e906723444bf47a98f521b543698b968f532edc36b8d34875b1b2c3648b9486c32d7c1e2806e84bb001c26f825c858740e415e406f8ece01ba050c01d003e0282037cb5f183e2fe436b841d009f01e4492889f0949001e1e480070b7201bc02787e506c2264c8e8874f0b620eac0be83ad134e170c4a4404f80de120400385b90792013c4d6818102fa20cc16182c7858e334a161c5b90b76170c4198a56809f01bc2408483000e0b0c533804f058f16fc529404f94ce01bc00385b907921e9c2418291009e12043d489df1aba3c9c28582c68f53299c03780070b720f243d384830522013c24087a50f5225143f490370b62269c793494585220a34141848109061e9c23d8d5f13a22ffc6ac8773017a008c79389450b620f9428d875918b227cc1948d550c6e2f4485e4a67800e170c2dd806f0b720f243d384830522013c24082c314ae1fa481b85b112923c9a532ca671a3229942de8a749a3316fc2e28d1894cf17042dd85c314cd01be03780071c572a1c6b94d9594fe17146914d73997e17145294a878b82170c52849f1a0a20fe24caccdd062743cc5f04007800e08fe5f08cdd04170e3c57b419384422c12003c23f0fca0d1c6b983c9000e064c0379051047e1f9410583eb132a0d1c1898a61137b291c51549958b8e1bf4247801b017a203428b82e5233e2202189c79f047e064c1e487e5068e1bdc3b38007129611ec189876b23a216941da83270eb61bf424784070cee086c4ca810b07860d3c43587b10d922a1a4cacbdd17dd0c4e8ea83131f861e7c3b391d507862494457810b1b2a3edc7158c0e86272fbc5f28be717be2fa42c3841d0d2a) (q (ReplayFast.packedGroup 6 0x1cee1e18e948cab176484b43618caa410a15dc6d517110ade369841d150509768908d16842b107490f41fb8782088c49e406f8d962e12003c5d11859000623d80070f6a1b9437086e3000201bc1a384a1042a07ec4f68a2e842b317460241fb97c233740fd8cbe80df000466c80070dca1b8c12e800114a6085403783c30ed2001c00086e108f6359c15b86e3197d08560378001000e0f0c3b486e30dc211ec10a8cbf056f1714038421588f6346c0fdc5c51ca101be00386e50dc609740008b5917e628bc1e285c50dc230043b28c0508f601c2000c0070dc61b8437287c10f6a1b0c23d82150dee0d1c250800100de29747788d451b6e0d845e1406f913628ca000c0070dca1b8c10a84a1000207ec15b83c10dc61b8423d82bb152e01bc53842bb87821b8c23d82bb14a201be3cf806e89431f0443c89be85771ed41a386e11e510ade3728b8d0f6a0d1c3728b5c83f71b8c37086e508f62d543cf86c317ce2f7c2e089bb056e28ac85e8283137d01fe14190bc8003170c0c3879f000e085437b87670dc61b8403f80010dca1f0c3e086c308f60aec1e1891f11ca12840fd8d330cc912861e185c31e4d0aee2e1879f0dc61b844f083c517ce26ec5ef4215800e1b8c4a586e10dca1b0c23d825d042a0aec54f8a951466289c53682230782170425042bb8dc61b8437287c10d860aea1b0c5c3106d0aee2e1876705760d8408583c30e76088c4348d470f3a242c492890911a622bc432834f0e8a1d1c330853f0f323512434c3c30216170c434473b8b8625045e143618b86308c1b042bb8b861d9c69a8db9183e2edc03c879d02160f0c785890b124a05bc44e8835115e4914251819b1b0a139c0ee86b51102366a10ac0070dc21b94371825d05761cec2e08cab042a11ec5e842bb8e7632ac10a80070dca1b8c12e807f00021f0c3e086c303f701e408585c107821e7c3b387a708f6242c4928f0b0352227441a816f0946066c2d889ad036a0344209828320f20a84247893f05760af409984c503f63bba39dc0070dca1b8c12e873b0dc6294239dccab042a001c37186e10f861f043da86c308f623c439d8cc49c4b14743f6473b8446042c2e183c10f3e1d9c503892512120a0c41a88af10ca26b47e1834f02de1d1c193873b032a14fc1d781dd0afe0f5431589290c1a34c2478c6e30dc21b0c4784d3b8e8e0d3a478cd3b0216170c1e0879f0ece352c4928909115e21947e14215800e1b94371825d042a23c2708ce1111a923c600386e5143d0856712847b11e208546554e25800e1b943718b7c91e3001c37286e1170908561e1821491db0f0c03842b7883a170447688f111a2227c4bf82b7094932ae712879f000e1b94371825d08f6443465585c114560f144dd4cab8dc61b84372847b145a170c655510d8dc22f9a7a7c3e524ed389600389e18dca2d523a4c5df0f9509763e080a1137d01be2e089ba800f001c03785cb0f4e278403785cb0e921f947818e2513a209747ac86ff0902001c23d8cd519b22dfc4d3910d1e9d3c0e0c083eb0b621d543f14e2597c2097603785cb0f4e001c4f0825c96bb0e2c5b345378b7628f212ec06f0b961d243f289d1000e097452e85cb0fca27441a3847b14561e7c3b386f714b21b1c31b866511da234450f8a5b146e0f041118783065201c4495853711d109763a4800704ba11ec5ae8baf8fca0d1c7814b5d8fca0d1c1e185c30ece01c47964a218d8e1b2c5ae474980de001c3a48baf144247dc5294a21975e1d2403785cb000e11ec712850b0fd227445108a7b145e29dc1e08f4f8d96088c7a74e2588f601bc3a48baf19b2172c52983cb02fa126c45085b105061d7466a8cd319be334485e83b111ce0f547124baf80de172c3d3800713c22eba84fc6790ce611048ee4baf8e9201bc2e58007175e2f841e18b7f19aa088c84f8cd8975f1d2490183c3175e16fc6694baf99b211ec3b48baea4072f843a4c00700de1d242e587a713c147fe17e872ea20f441c39751fd8bbe24a28fbc3cb0b9612040be88a10b621d643ae9071076219dc18084af053e06b478d8019260927862e5843313c247ce3388679079605f48f2c75b20e147163c78382a3071ad445388b306ce157288dc767188a30f436592d89827177c60949e18866141c261867121ae1d6c166805f13c1309629392fa8b5b16b43af49e18ed610cc26186710cf21d643a9804323051d26612806f0b96001c3a489e10fd227446808a2b143e0f041118a5d213f1b543f4850b08f63d3e31b8f4e95071d9c95849e18e9230940038d0f1a021d9c23d89e111420a0c67b8b8d17de16ec1e08a0693c334043b3847b1456287c1e08a570b7601c23a4cc2500de172c0038749150627843f489d114b927862e58cfd14ba0f2c0be849b0b621d745c48d1119ce33cc1d883c10daa2782541c749184a01bc2e5800715061fa44e88a591d2a1fa4285847b0c6e1b1c50f82231e9f4bdc88d4a838e92309403785cb0902001c23d91c515060f2c0be849b114216c4141851b0eba42f41d888ed060222ac14f80191e364c140d681ab00ee041c7a787af0782427c29f4f4fa17a23cc42d86c71e9e16ec4f78b829507172c8e28a831d2b0f0450f4a839d2a15fc2c185871506149c828838b1479477e2dd8a569d2b1b1c3b38a5714c616ec74a8c2aa38b29641e5817d0936) (ReplayFast.packedGroup 6 0x48f437093311a5a10ec214875d067a0cfc833848f0b6922860be85cd114216ca947c5bd197d4a169078cd2a4fb3c9c93e8f9ea507245c46f8680a503139c93dc5db0c2549c648f902d1d413cf66968f3d067a0cfc9784ba58f1a2e92937c45708ed4486104912096bb0f045ae526b8c7a19d26afcd331d712fe63708f06974b115c348489d913a22b25c8cb910dae1b245d24b919a3e1b2c5c84b5f9abe2fe45af5263835606bc06a8096821f051c08752618e722a0a696d23d20e219ca5d9c76b0c7a49c25c9cbb30d921b2c5c94bb39a5a1b5c5d9525f8bf2126a92cc42d0ced495e5fb8beea49b31841c48b20a3e710cc8f9523d8eb6190c54f5233a44a48be6248389160948961c7838b15a547ce37391f2a43b13743025215a2fa0eba909c01904320a5c05e52118c8219c2907c43712f5480e31c86aca3ef1de43bb8bcea3cb04bc1ab51e18f6a19c2190c0d70641309e352869d184d2fe636b8bf8a3bb45f41d851d18a3e46b28e1c3cb14cd45f619e833f004544ee0f781b101a60592533c33707ce1e2c533512185ee0a7a886c76b0dc24d32877c5bd25b9425e203848ea0eb0f045c74a3394661b2436586c5173141be31c926b25212ede5db86cb0d8a2f1a7f3cfe70d921b2c5cd4fe797861b5c6a24fc38bbe161489a8ea092f7175c4bd4f3f9e7e3e6e36486cb16f93cfe5c486d719913cf633891e50cf13c9e34c871e9e1733dc75cc38b187d3a6e21b889e9d2b02dc0ec907c9ca30c1c3484db58dce3e6a6cdc5df0b0a23da6c2c5cd035e06ac03a8481233d350e78d80bc9a6b041c0ee81aa9a670cdc1f383b097830cdc1f383ae894713b403c84a29143173445080a10dce47da5dbcdc70da22f0a5d7c22320c5108e31a86b9119a234c81688d9122e329421185551f3d28ce5198d430dae2f025cbc77b0bbe497a519c6cf0da22e5a4d8c9b10da21b345db49b19b6a1b545e0485390a624424c1c3c11711066600085c903321fa429085b11466142c8e0419980e22fac0388baf033107ce37291d0833301c400089551936260c69481991a1e0f244a585c90a421e9c4aa8cf3136215fc2c292230a8e0124203848f0176419c14881f319cd26c652e8cf30ed216fc67e8cc91a221b4c61586a3160106660388d0f08f6000403885210b9225542d8816f1306326c3b48d290f5206644a589b10afe161474d49b188f6000403885210b9225542d8816f1306326c3b48d290f5206644d8840725d6123c05784d313ee29746648b8900f2166479e8f3f0c1e3c420cccda91a5a2a3c5d9879d033134a621b8caa9a371b8433c4cab8a4217244d8499789a6265a62ec3c1170d30b61e08b82983f18e46d84c0190ca1d163a2834e94cf299c1d74bf787822e325e9c78f0c921d7a5e8c04101ae024a54fc3b520de0ec2534d03d0f35291e3b190ee94431d6c1d741998b8a06624ddc9bb19ed01c60008f3300e126861c78962913f1b8497f407180e2129637089a080e3000429085c90b622554252807122fa28cc5024071800214848be800112aa129453080010a42172444f86370d8e01c42528bef08f633345c68079044628846b9489f9a021296000852112aa12948be889e948b1e343af489f8a4217242d88a3301391296000852122fa1292037c6c700dd1296000895500e2129439d87630a4217243cf83ad113e24244688a59143e088c4958a218b32478244fc071094a11ec000879f0a4217242d8816f12aa1cec1d6889f0ec6242446885990a8e1064434892a913f1d8c6628b850333249403c8835113e0662252c4a50002255451544a580e200044aa85210b9216c48be8a21106e1d8c0b7879f08f6249441a889f17be12945aa4a339466123c010801b002a165c89d4a338fd2134c8e044a580f2066625281990832041c2a649bb8b7e2982038c07113073ccc00048ed866e0f8c1d740718dca00043b6898312aa11ec4dd876900e2281468088ed14c128165028a710b7a2a4a502c5c50b7e34c2038c9bb00021db4372898312aa01c404e800112aa3ca45228a46929328cc2de85bf14d101c63b686e513062554038809d813a330c4a0c5c514ad02762de85bf14a101c623d89550dca17243b6876913061e9c502809d182e01c204ec9550b921e9c372847b07921db44a58a05066e148454f894917a2250452d878f12a61d7c2478649015e008c04e89ed05ce0a0c5e94bd18afe161497d8a54953f25542e487a7140a29163b4847b11d928168ea83370ed217243b683c90a421e7c23d89b314b20f0c48f88e525ea33ec3c789530ebe123c3198649015e2914011809d05062812519cd290b8a2a2a4f8c78f26b526ee5f7800112aa1db437289830b9247443f28bf117ee0f2429085b1030211ec519898717ce2f9431b8a9f13e20ebc19e84df0e5626ec4b782e50bbe01045f1858d22752a7e4c382910b32151c21c913a952b2a545fa85c514612a562de85bf145928ce19b800112aa1db437289830b9247443f28bf712960f243d3852108f6261c5f38be5146625045f4878f12a61d7c2478649015e008c04e89ed05ce0a0c75c4a338afe16148e14a0585ce27b62e485210096011c2a649e18d921b1c68d49bfa0ea4c0a4ddc66521623a824a0c6c725ea1a547f3493f8daa238a478c32925ad226e9848879a5aa2352434c22304422aaa41bca051455))))) (q (q (q (ReplayFast.packedGroup 6 0x3c6c24d44b1940e1f246e483cb02fa173490e83b1076a302c3a78e95039616cc05081ad000212c442b4a07940e484c1e5895502fa497c78d52139e2a281a8fdc5db25b547de20c854ea1cf01c47ccd0871e2b05f478a4f1b8bf6302a78ac3cb07621db42908955243a1f7c94d4ef18d8e40f274fc6c7065138962c591fa9c0b10644bd4cf59c0a2fc2503c1fb140e3442611c6a3169d281e03881fb19be161c2dd83cb02fa0ed414185cd0ec61e7c3638dc920ea242450388ab08f616d44ac851b0bb6308a038c07500e23402678ce25119901c60388c0f8b9a05f40fd83cb0eba1d5c19b921d23ce16d42fb85fb1a5a02cc056917d091e252c00a9263012e06b40ae931c80e301c468742178f224262038c17d07960ed414183b107aa24f40fd8d1700e202842ed90b080e307ec95883cb02fa0ec41da8a9f0032085c83c90710b9a3c6c03883e52426120482d895880e30f2c2e6817d18164c0474a85b313a201c43f5493d8daa1b1c5e141fb927a01d40fd91f307962f9c1c58a67188124f60fd80751a010abe34f82aa83f7497c0fd42ab8daa1d9415588e3123e24f447c88e50e420aa499042ab855623e446788eb257e0abc99048f18fca4c1a419c6950d462cca194c6a3207907ee95881fb19ee2e0c6798ce117ca1b5411193510eee40f434a869f19e21bdc67a41fb80ea07ec4d8934d075907ee1e5817d1a664d0499f85870b764ac43b281fb269a0ca44198b8117122d9c5be87770a3a1e7c31b88f09067088c1e08c0f1de21d943cf883286532fac5f18bdf0a3a3a7c96241fb879605f469985870b761d948fb81fb17022e245b38b8b0eee14743cf863706521a7c7cc879a83f716ec3b2822307823c5434f935703f6439a8fbc3cb02fa34cc3b28beb17da47dc5f1879f0c6e1a7c28e879b258a24445ef8903064e4d0a99fd3410b764ac43b28ceb1a1e2e345f793510a3a1e7c363863707822a0c484841d267e3334624833726854d363f293070ea24d0a9a0d2b126814d0e0be85cd22220f2c83883b507622a7c83c83eb042e3c6c909534199ba33445f08b7f19b24d443bb82230daa40f434a869f19ae1bdc66d503d8f3640f495f5327919e22a495f93270a7d4c1e3719186a29f1f948a748bf9fde25fa053c0a7117e178a616cc2d17c945f62e6817d0796120c983917ca67f0ca43c288e8a4a7494c84253358d421f2c86e92bea4ab495469a924ea1634c8485887d0a64f041c7e9c21b06b5186627686188567086c1aa42ab8c6e1c8415582b31fa64c824d8c9b10d8a1b2c3638bb8a64710642255075a0ea2fc2990c6370d59235e1e08b84857b088c15e88d7257d4c760a78578a5374a6c54f40a18b9a05f405085b2a43b17340be83cb23ce16d474a921ca3fb35a46a6877d23f94c5e3cf90612611235e42d88d6a60f047c04681aea60b02e438a4b6596ca493c5ad53018b9a05f41e58c0b03d23a542d984b1035937261e5817d1b914bf631c92fb8f06091434052f7886225ea888c5fd090216ca300c60108a615d227cc4f922214bbe2a18fef261120ce4198908a5bb22cc48f52d999aa2f845bf87a98eca07ea1d6c3ad0f514b5e8b3845aa5ab1d9449e52c5883a226a961c41926614b061839322a24f48a489381aca57b02bc302407580ea4ac61e592a182fa0cc46e4529f8d8a1b2c5c552998a52412a94ac38d16cd4a4e1888af6a50b0f541418196a47b14a48d6523b8a52113c20b51f38662216288dc9310e9142561888720a0fb146c5224f3d8a521d7a697c8ab1a5d3ae623d8419097134be697853e9b9341c48344d5f825608d41ad4d2f820e0d5a3a4c77d0e91308e29f8d3525b5302e1da923b076126b621d86749303086c20c8678918b170469748a186222bea150c433097101d61508bef241e0f2c0be91f313020a8491e85cd1abe01d49bf861717c2161c45085db17da2f7c276861317c6231428e88a90a7e14f4083841924c606bc021867491430f2c0be85cd135a16cc16784a1016a3cf230bc5bd0b762fca03acd5f241e05f48f98981054217343b588a10bb626441e58a330fd61f1c03a81dd18161ebc5f88bdf17da13b430b8ea09817308c60585bb0b0e4b6a03ac3cb1d2a06b48a480ad015e41f440480752285302e6118bf3181616f49384d5f85422f925fbc77f0f952d76471833d92621f2a150c769241e47cc4c0817d0b9a0cf47f38bf716ba0a849bf8cdd0b76344c6878ccd19d61e7c276858111c623140be85cd0796186430981dd0bb606b44d680750b650a868f98fe7241e26042e683cb0ed622843f585db0f8e33742dd8b9311c624c468b87d107aa0a82696c3f920f92e4e3ce879f1b912d7619e8cf6930305f42e683cb1a5924de26e848e867b05f42e691f3241e0f2c19e937f221a34cc49b90f316ba161c2dd8a330ed23c5460784ed07163bc43cf861903ba06ac5b38107223524de1e5833d02fa357a19ec769079605f42e691f3241e1dac45085db1a5a1fac3e38b9314660a841ea833d0b76161c49b90751a22333c68a879f25b924de4909095078224dc5be8b8b1192260219eca33128a4a3c4908cde85430f2c2e6817d1a5a3a541d983b10eba0cf419f907d0b6a02cc05680bb12960a849788519229218142c9926302b611c25c9d2851986170467c8c2d172605f41e5892107aa0ec419b8eb89a5b) (q (ReplayFast.packedGroup 6 0x10bc90e50bf83b242fa93bc33924ed02c602e80b3016124be022892ea56304fc0b2529b815a02bc38c527f8a4e41d293bc33b0045497e80a8ee904ce3fca92ac3d915c548e61838254a45f13943025225833e06840b647cb8f961dec684521d825e47ea909cc8f07b231228fec5db20e947ee97c835b0666008a8fbc17703d206aa12ec25d17e147963c8852b06761d7a0edc1e903b5469604892cea313051c1be517d82420d728a4c75d06fd449e0f88628848f0bb412350e799020f6461d4ee39dc60a0413e826d1d9d423607b80f90ebd2ef63b98bbca09307bc82450898bb2462283dceed123a3d0283ac5cd0b5d3d3e4b1869d136d3a560eb837c9b930df45d740fd81fa15e26c9c38f160502c602d80b107ee0df2696c52f0b6134663678a4697bb1dd46c94baf975a48bc5f74bada44a2f7246bc52d091d003e007801b00b2017c2228474852f0f045d7407580ea15fc14b88d689f733642c18ce6852f0cdc03883cb02fa0a5c83d83b5153e0ec427d80191e9d0a5e1e5817d076a2a7c68c82971759235e03a807111ae15fc2828d2c91af01c43f385d311ad34b603885d3079605f468c8c0b1a5a02cc8934d1980e20f2c74a81eb0c5127461418d1892ab05f42da407593a20cdc03a89551b913c0e8378d089b9301c41e5852102fa2a7c0108dc892ab01d44e8833700e20f2c0be895507622a7c1da907b1e06179c00c927693a301d44e8908700e2174c83a908901f6048c0b350898796422283ac1f100e1260e4c18bea9e2b1dec6c84dc98ba6255491c85b49a3311ec3574d15815a02ac1fc4c0f8446088455d49ef83e218c24e8c0710b2e01d2429c50323490b3e31b866480eb01d484690e700e902863b98d1880eb01d442980710fd20f2c0be89d101420ed41678c0a90a737244d88c0f079605f403a83b1076a3c541ea828300ee452468a85c110a60f2c0be83b5153e0a5c1d88bed19962eb41c583e5188d214e1e58c0f1b9205f403a83b107aa0ed41418f1500ee26c468a87af0d3e41d45f58d11171227bc42993029a2b45f43b28bed1a2a2e2c1e089ef0f3a40e28bec69f0eca41d45f589831856344283ac69f11fe41d45f882bd171d45264d891490f5e2f8466d8cd916fe1a7c15e4d778f3a1e7c6bb514999b6336434f92d8a25349fc9814c0f981e423489450b18b364492846c0710ba61d441e587e90f8e4c1c3ae90b1211944a660790e78ea201c42e983cb21ce1bb43e380710fce0cdc3ae85d3079605f48f385b50bd6179c311848f035a34b400a80ad012d449e3ae817d22fa16d2873c75d21620cdc3ae80710ba60f2c0be91e70b6a17ac69680b322f942c67cc8070a11b0cdc3ae8071079605f48f385eb1a5a02b40f891489f3317a48f3449b8bca126a794c21f20c53c5603885d3079607c40d64c0f80ea303c1d68f1481430f2c03885d302fa2a7c009926307620ed418090790042006405081f10bce449c318848f02a616d43aa83829e2b343c1e5817d076a0a0c1d883d50142176c8588d16859f01c42e980b90bd60b3c4ac4f03879605d474a4d858b3611e269ac77d180a1f2a4e8c6e300e21fa41e5817d13a2006454f4c0f80e2174c1e5817d07620ed41808bad0bd607ac4ac81ad095618ba5dec77d0efe31aa4e8c5d3079605f44e883b1076a41ec2f385eb24ed2eb61e5807102fa2a7c83d8019017a12042f3895897431ae468448d783e21436282912a89431e1489442ab8d260aaa0fdc50d09f602f203ac0710fce0f2c2e9817d0bd20ec454f8f0312b227441f48019094241ec88880bc80e301c403a8cef03f601c403a8cfc90af082484641fb981e01c403a8f1511ae07ec42b48d783f6303c87388d71f3216ec038807507963ca46b48d4d02fa48743b985df07620ed428d875507aa41e48428933116e157409a838291af3e6403a8071181e3ca40fd83cb02fa17341d883d511ae1b2c5d08bbd175a493c69a8c1291af0f2c0be8a9f0032439c1d883e507c60f540fd921d0a360ed42e6807500e2303c79487630f3e37245f388d7124a47f4457853f020e06ac6c281dd23f62562873c07500e2303c6e48e389e5340dc78dc5851a9907ee0fd807500e2303c78ac337066238e67948be683f70f2c53381fb181e01d40388f2883f701c403a8be7079647940fd4c0f80ea01c46804b5b82464b22038c07116b6421c6074b5b80e21d741e5817d0b9a303c90e91e70b6a17f409185d70a9a06bc257896e80e33e6403849fd8f1a1d7c258c64726b101c60388b5b096227f26a1cbd300452d6e258885917c9215e5ad885696731a8c59c4c2f88561532602c8b90ab92d9608391f686531b1c10f8328940f04d41be44b1940e12c45adc3cb02fa149c24d85cd07622a7c2da85fb0bee0f8c00c80211a86123a503cf152426281c87387c9079605f490e83b10a360f545ad8b9d16fe16ec5b286c717112e762c2858717392d965bf8b810bbe1f3c4908e3912652d6e5ad85bb04152d6e1e086d50ee61e743b28f0c940f3c545034b59a5ca243a503d2130f92439c6e483cb02fa17341d883d5140e2d6c5ac8585182634d45b24a07879605f41da828307620f542e686d5140e30bc2dd8c0517fa177c8584c2f8f921e743b288e31216248449888e70bb630bc98c90bc940f2f8c92a8be08963281c3e488571e2a12c242bc3cb02fa) (ReplayFast.packedGroup 6 0x16b62d683b487671b7c14a83b3075e1d6c2d586c0a88b1394a1b54438dce19e2a20c5d70a993c063df87bd035506260c781891e0150fe2418416a2931d548a4543d8aaa1e646754d0b9a1632241ec8c429fd703040314fc18e1e1c4c27287e29e9b3d3413e827704da3f027a6cf4d04be09c47f54f4d9fae09947e34f498baa153a7a3c62701c618aa7a1c7670b86238a77acf471de93bbe7a18eee9e8f3d340c58f469e873d0c0c58f48a87736bca1d8b4116a21a4c5a34daf9b5e50f459f8699167550f634a869f168936be34e86a30d4a36baa1dd43b1b761a6c6d8543b8d2e1a846e14f2584ce3c92139c02b04e550e60158848a86f0c2438a5435a5821a42a19d29d053950c60e883ab22e109ce1398062a85f03fc0a6509789a6425aa16c32d074150ae0e98184a85300f411e82370dd219c216ec0d105b90bfe10782ff04a5509e6cc8d610b0e36c226dc4db081a116aa12c6090b6a16c433a9423880e24daa10c4872331507e2e385e90b614f0618382589aff179c6bf85aea77f30e41c58bdea56b051c0b5528382520d72894c4c709e943ee3da86729e4f4afc011811506ad36161e3835a922b173c28887e9238124061aa87c30ce5230632384590d2122f628e8583201214fa45dc32f27824e52441c69f0d9a21363b292af0e6e1cd449d47f18a223612340c1290b32152a304c7590b6216d420a89368bc74ad484245538eba1d5c2bb4495879e048489d44238ede4efa201c69908450e6e3e28548873312342d742f38a5615e2121c59b224d08161df88e2838b18e43b9879f0ec60e343f891290f9a3a840e282050e4223e447d88eb11ba2454356867f0d020bcc2aa824307320a141f0839b10fd0e6617981c50806238c1cc884c8807155426786090bc622f41cdd0d5089108163b986390fe21f3475081c522520e343cf876306220c3c132868111b6237447588fb122a1ab479384cf0c16081448085530806178c45d88c11106223c1f0847d07321254471420587360814426c84d21f544a631c877322521e6c1329282a4ff012c9cd48f58bf249fa44ec5c10b0223d444e932e961f1b3c587541d838e0612a0dd09b04ad4d7e1038252a3cf00a40768189019220ae0b9882b1091112626684010891469e2e4935e93c715fc8e589e293431d5c3aa817d23ce0f2c8d34987930e27021d8c7570eaa16c43e283b0930f26844c3541982fa0f2c1d851cb8bae472aa0bc6bd091d2d6e2eb8b5a81e303c4075853ea82b0cac1dd83a0a82716649115411886e4cc2a07d06124f150362e18544a817017402d875b0ea60e0aa04c3270fd94ade95b879aa80f22a4997540580be017402d94038f1e4f5c3ad8386a3730f248dc54018d1a48e29eac23d04764e961e6909097b32f645f849cd8ef62732990c5cd274942260489088a2fb0f3c8be42cf8d8e0b3a4aac5cd12a944462e591109abf1b1c9904837879e357a39dc73b106d27ce37589f2a6131b1c98451f18dce47c24bec3c912f925e636e8978a777171c9dd4d2d8b9a34b291bc6e927a9485e1e3921699731e7465c461d8b9248da25ec1cb0c3901f60dc807c897712f43e084baa7ff00f4847493f8eca24fa9fec61324a242129fdc4570b2611da7a2c7651e8946a63f385c723514fe61e687c6a7ef165c9b851cf8dfa473a68cc6991a314fd617e928aa35317a43164345921222ac29f8a83068a10648d49042a7e74fcc6e386cf1a894fce36286c91a9124b64969302a7e302b40578714a60b02dc98253ef8fd2189c31881eb20b94fb60a48ebea7d705241c153e9827e0e0a9f3c14720a21d7490453e58eaa1d5c08253e381a6025a9f0c641085e19c2785cf0b17c94f7e3ad8753070120ae41587fa9e2b1dcc78a53dd8bb618aa9edc1d907ed4f668678162a7af1e3c348521d888648729eac643045619ca9e9c51d1a694f4637786fb05494f3e83a8022a79b190c9d74f3d866e085a6e2c7911e792f766e28bdca7970b9c174831905494f262ef8384a78f048c0f885970c56069c2d48548a60f08d498353c593522f7a9e1c2372783081c10b53bf865e49ca9dec28505714eee2f29244a773048c9764cb98f421e7c65c53b7885e148c2a653b58dae1b2c66453b38f7206c29d8d3b11aba16f469153b18b76170469853af8dc219ca9d6c1d907614eae93b930aa7532dfc2dd8b82a51f16ec94753a7815202cc18e53a5879e04640bd81ae9a5b05ec696530b8a4e4c2a9d0c0bb27414b2631f86732592012c3385101816e44029d1c2fb0639454e94d9152a74302bc18e539d877a291a8cec01d23394e6e2038022a5331d741ab49f58ed64e0c3b589f5253126463b489909e2b371478a5307879e4c1a9cac147042e48249c4c30504a94e161848718a5cb18fc37086c104124b929c1c32f26154dde24184b8a0eb1734297817b20ea24dc2da50758b9a41d42d8848f02f6419a9b4c1770b614c1e82592bf260d4d8e3c792770ebd4d6647286ac880b101495f5355a4aa2b4a4eec9dd02c54d461958f04a69f14f428e934d97c64d0e1c78af8a683082c5f0533fa0263f6c1549006a63b0e0c07f875ea6331b2c541530782320d5a2b0c5610aca417a4fac79113e94c06339875b06a94b9636086f505394b6e339875b0c82190c1ad92d98232008a964c63f0d82441433952bf86660cd4011521d879e))) (q (ReplayFast.packedGroup 6 0x1b9c33850eb8baa10f49a391f0a1731e7c36485c511c5426600f852d23323e5ea1585ae9e03298c9488a5a934728ac52f89a3141929a653493089d130f2416282fb076a074405e4e7d94fe16ec5494a778b7e16ec53b4d9d8792367414892149b3b008c0c191dc9b0f12042f385ae867f0a5419f818320d5266637484431331354e14a83c912fa282617389ff81ae02524f3d069242e011ca3247bb878a16fc471400f8b0a003a087c10f0f76279c50447bb9b0e36744ff838f07160d34087894f0216277c08387bd0f7e1eec6a98a0a9b0f36746c389ff821e041c4ff8cea93cf1eec4f34d538362354c2c98e649aa71dac3b78d528f77041c3dd4e518f3a418a6cec76f17c6043c08389ff8ede2ebc3ddc1470f75275620e93088f77164c0b3471d89be43aa087c9ff19d61ecc4ea87bb0e5e36744a7810f0b263a3a087c9ff13aa253c2c98e7d0e3a043a6cec94f0b263a5a4ffcd9d13aa253c3b5876f17c62f9c2c989ff17da1a7c74b4d9d93aa361e3d987bb071e361c3978b029b0f0e3c3b58afd071e1db457b894f06960d34441869f0b763a5c2c9859b19c135962c78bcd8bca189a4ffc7b30f761cba4eac9d513fd2b0620e8ac093ff1dbc4f1cbe313bf4d0c67549d581c2041c2c9896b8e961dbc3a88baf213201748f789df12d5253e083857f001e35944a789e312d727544b549e78eda1dbc4f3924d1811279e3b690f30eda1dbc5e6838d158525ae4b5876f175e07dc0a380db02d127563a587510ede1d3c0f78baf028e47bc84c90510af20c1427089d493c735944b4c76f141227fc8de494f9aca15fc3a78969129e278c4f34d65801e07d42bf87510ede35945d789df23dd35ee6b382211641359600781f128d135863b78bae801f15fc083800f02d9354e1698238801f15fc083876f02ce003c5048147175d003e29c800f1aa611a47444d53801e394c2bf87bd0f661dbc3188e931a9b18448de4ac58c22398a50dc76b0eda1dbc6aa8b1704422ffa50cd0b90cbd18362bf8acb1c9a18343088e90895f12bc2224a138c6a3e5a504c76d19a127fe2c38cea93df07b42f8862a93cb1b1c98b49df93be1d2c3a8874f12d2414484c85ed060a02f24efc7bd0f6607b40ec862a89af02e43d987bb09ae41724ead049017a074c780496b8e961d3c0e681c90aed25a63a5874f00b6017c2bc49678a02138c23b41e98f7a1ecc3dd8388801f15fc3de876b0f761dbc00781e912ce25a45628b2d164e042c2c3869f14262c944b58b2a92cf259c675496ba8d614449f749678afe1ef43b587b30f76161c35286a31af6361c4f283898a2225b4900912483d31db46a68d52801f15fc4b3800f13aa161c1c489670ed61dbc4b5810b24ca2b1c0f48695159125ae3b58a170d3e1a5450d81e914310e263de87b313be27bc3b5896b16620e2441949df820e1d2c3a789df0af2016c3b58389287614444198b3093bf1ef43b587b313be07c4315856d08c605924efcb3108ae20ca4eac00f16091d3628a872e8713041c3de874d0e961efc3a784570af215cc34881451ac9003e2bf800f13a907a63a584570e9e15cc272857903ae1ecc3dd86fb28de4c4a007c9670d2e1a8c35081070e961ecc3dd876f0e9e003c08791ff0e5e0e2461489ff02162a6c0f489df08a613942b949df8f7a1efc82480bd01ae06c21c4c74d268a4fec37c806d1ac1043e3b5874d0e961d3c504943b08ae4fec2bc85730d2201b40a284e5060e02f2007c9670d2e1a8c35081070f7a1dac3a6874b0f7e1dbc3a7800f141250ec9328457021615e42b986911542051426b83072092447c05e400f820e1dac3b6876f0a021454283800f1ac230a40858a9b021e07a63a5874f028a07a42bb89df0af1043e3b78c290ea202f41838309021e0e2463d4d618e961d3c22b8579028a1bec05e49d593aa35826b2c4e5060e4c4c6b290490361359606c80d308ed35863b58d0093bf1ef43df913b0f661eec0b28f0108c6074c82e49d58afe259c2c3869d0d4a27544ef805f0afe1a743b587b30eda1eec22b942728763584a3585f120b9277e2bf87bd0ed61ecc3b68457284e358431349d58e9e1d2c2bf85730af2075c3b5874d13aa277c26b93131ca235863b5876d284e1444a1d49df8a2a144c6ce49d583ae016c3de876b0f661eec23b81550c623674036905c92cf1dac3a587b30eda1eec3a7896713be359c4ea869d0d4a3584a3694711ac9277e3a587b30eda1eec3a786970d461a846b789df28e635e24b3c76b0e961ecc3b687bb0e9e259c58c8b210d3e1a5458f8b1b28e7115ca38c5790ae6075c27286fb017a51be28a872f01ba11daa36c76b0eda115c6b04d4d8ed61db46a686a3162951ae3de87b3139f144c4c6c1f50c61253e3b6876f139e253c085898ca8d31db43b78cd117c6042c52a54678f1e0e1a86ec7cd21ba3c3aa32c295053608eaa31c08505d145a63b683d122d1518610f8f0ea8bf4d742d753bd877a4ef2a2ed21f1f4d516e020809aa8b30ccc1aa54578dd208c478354558dd219caa29c5d5087a151a9fac4e527e9256624389588c071e2430187e2a75b074c9d649f1a4ee27c2463c521066e060c46354518a3e513e3c881470af151363b685c90f8d30163be8c052109512e28e877d0f9e177c2c08c04a7c7165c2a7403980724f8aa24c0432451511e1ec832d073d) (q (ReplayFast.packedGroup 6 0x1114032801b030e067c0d193f51c7e385c73380ed005206fc41542278eda1dbc248809109ea04cc4518e170ffa00a442441c785a6027a0b9c2d3019a027e3968e6280c70c6403180c90182391c87b8df280c7018c396876b0eda0c64153809f1cc63a1487b82c10096381c4e580a5a666243204fc063001a1db43b782a7013e05cc0528e491c0224740c3818f26f6388a052c2c113961dac3b682a70096111424880a5121a37ca052c76b0ede012c11e820700321db416089cb088a124400682a70e36089c9bd890d1bda00a44248803114a13d40e380a523ce37c2113c76b0eda272c22284910f7a1efc1538187035a24746fb81c711461ff48ad41c78e36001427a8e0b098a074c40641738eda1dbc7238e5b1bea24740c3818f1c2e03be0248132813f018c3b5876d05a6396c022809f080e12ba04fc06305a6396c0228e47001a1ef43b6876f0e9e0c6438d8e5f013e21240148e17026606842da409f898e1fe4401888b114a274c27a8e650922117c0298e5d21a639a433d867d04aa3952031c72d06320a9c38d802d013e018c1698e6310921ff440188a301de04e472f40ef85a6398c006871b114a001473385ab1c7e06d43b6876f1092479c3fc87ff1c2e20a441d80410266061c16e81731cca03bc0a98e3680c70a9c18c872d013e00b400687bd0f7e1db43b7871b00c6381c6fa8849100622940028e0b0272380c2d58df1035a06d48f3937b1bd904e6249912880c70034153802d0272018c7314139805a1db43b78849123a1fec0c3818f100a4dec8b98e28813f00b47238e4d21ee37cc031d17322a2201a029c76b0eda004c89b400d80a603cc3b780170e961d4418d8baf02260e0404f8139063200743a5875100a603cc3b78baf0706095433d838106be044c07a8107001a01843b59193002e0c6c38d816b0e5a50040e3802b04ea018c40088c304ea15fc33d83d50ede01843b6871b0b3611cc8de86f708323ac482d825d0d121aa49a093390141071e3b5876d1c6e38fc7318e5d218e13248ca88271cb62294871913c82731d2c3a8805301e61dbc5d7838106be044c07a800d0ed6464c00b831b0192027c71a8e3d1c8e431c015827501d3208c3ff8066813f072c0ae81e903ed014e00680610ea21d3c029813d020a071c0b140538ede014c074876f0ed6464c0068227002e2034280809f098a007c008876d0e3618347318e171c6e00a427188491cba1fe4401881d114a04e427a8e67092213742228e5f0926396a306c0e90ede1dac8c9800d044e005c4068501013e1834006802b098a018400f80110ed61db438d84e31092200c45284f509224772306c00d01d21dbc3b59193044e005c4068501013e0c6c3728e3b0c1a1fe440e84e31d1604e49f78e908c1b50e4006409f8ede0a9c04f80cd019203047148e4d1c0e055c1628e3b1cee2ebc1af8137103a398c13a883c844f0034030822689e304fc0b44371819a13dc1b88848844f1dbc029816883871db43b781c3044e16042c28c08844f070c3b7942b1435070e3b581c31436160c6cf8221166d070e3b5876d0b0216146bd41bb8e961d443b78ec4801b0c6c006876f002e0c6439681bb0df202f409e822703862eba113c13d0df2005c00e874b0ea243c411381e90702005c3b7905b12ea0ff6131860d2379098e3b78e8f159646f2113c13d0e961d443a7815f0702074408241c38e961d441c141bb8632007412a8d610e961d441c1876f00a704fc5d7400d801a1cb46f2403792ea0e02006c76d0ed6003489e849103760c6c6b0813f1ba60d7c07480170e364fd46f484cb038604dc41388a509ea13c4063860b1b9e379c048815d1f8d00360dd8d61027e374c029835f0ede1dac8c98dd901d2005c00e82a71bc200dc6f5865d27ea37a40e18137103e201441f91731b9e0b146ee807303fa003411383fd04c6378ca008dda8377375c0688d6106be0c6c07483190e3651a407980f50226374c6ea81bb026e209c45294271bd2044ca3580f301a2005c3a587510ede13d426280bd03b251b61c08baea8d7007c008876b0eda124422280951bc2127c6e7546989ce0c6c37293ef1bae139c3de87b30c5a37a430794438ede46f2a15c5831835509e265801f00221dac3b6800509ea124404a84451be6127c72453ef802e1d443d9874f20ba075c835c1d302093f1e00b87510e9e3d5c0e481c702093d5e0fb859b03d13d4695692ab05cd272e010801513953c961af8bae9d8b0e0c5d74ec383024e1a75ecebd1f8e0a047624ebd84ea09dc76b4eb5a0d607441d74eb383da18a2755c1ed0c553a9e7558eb31d4e09a47524eb384de09fc78f4eab9e6a3c9475549c993923af47614eb18b7616fc50842679d663ac475a82671ead040608081849d633d441348eb0a6b32afc4348afca68f170c2e28d1ca68b147c522534388ba19c2991c5d303e242c298bc433288518662de8618868b14741a252658a3a160c29f524d886e49aa892c5952249490621b924112b548062e99146a1ab173c2ca9204a08f1b245414f5184de09fc7a84f098dd6411a428d3bd050a4d644284ef5831a3c22756c75b0ce5225e7568ef488fb171c2da44018802133424c847d112e435402b51dd888a11ca84fc6e7213d44ee28387c50f721f0c21984c30cf2436c4ae49018ea61d5c480511f8a361d0c9919440a1e7) (ReplayFast.packedGroup 6 0x1dbc0358067175e051c05240c18f6607743de863106363584131814309ae2032039c0290e961d443b7831b28da077403940a58ede46f400d8ac4813f017482d846f20a2018a039c7b30f7a18c402e876f20b60ff2028c1dd00a205aa031c4e300c5019e3b5876f040e08f2031d4010d1a008422d400f801e46f2014c1dd00021ef418d81bb00b600a46b08143101a42c43b791bd0a02379430784d71bd1014602d80011ac2050c40681dd0ede379c00585011a9a3792014c1bb00b607743b7815102b2002c0148e2d175e46f40a18611101a1404714402983ba06ec0ac800b00b604d43a587510ede2ebc8de814306fe20341ea80290a02043a014c76d0ede00a4028934080531dbc0148051a8961bf412e4035a6ce36c2014c76d19b9003e3b6894f001e00662c08cdc8017016c3de87b30c6218ac28181d71019001682d8e6680031dbc3b6800d000a002c01382c500320c6c18c82a7175e09d40008157227207240a38029030e067c0f8801b1cf238b472281fd216a458440d88408053131413a802b0f7a1ecc0fb86070a06189c270803500ca124403384f30ff620fc014403580c211c2000c76f175e1db401380610f7a1d2c3a8874f07020e0c0e59117006a12f40fb85af0916361c2448000806b072c0cf86fd1011009e0d181be8017002c3de90b080170014162801900560184006876d0ede0c6c153871b175e09d400581bf02c6016c0a1880d098a140403384e30ff6200c41f88a50052033427a849100ca11ca005c76f175e0d7c00c8275000a0b140158061054e061c013800b02c6068401a8e3d1c6a03a4863403584ea00ac01a8e33036a439201ac1b721c9002e13a802b02a6019c3fc87fb218a205c41f80511c3642d4005803480a30d7c13a802b03fa225485a8e191c260ddc8c08e20805339dc85b8e28804f1dbc8de8019175e0014030922502d6016c0a18147101a006c013872d1d1d009e3de874f159613742da401b838625a2002c01900561ef43d9876f06361b9400d84e7019a21243fc881d004e00a413a80051c1228340288df30c623532028c1f10ede2ebc1af84e7237a070c305810f1c1637b40e6814f03ee37bc0ce8050800b09d4066802b1092200c45287fb102e1dbc4c380051be605740ab8ded1bde03ac01a400589ce1ecc38d80052302382c6ff81d920b901468638df08053061c013801b019a00640158849100622943fd883f102e139c37287bf04360b9c00687bd0eda1dbc3a782a70e3609d401484190272130c70180631bda04cc00a805080c71dac3b790b5069a002c5638ac1022100a60c38dcd0eda1d843b78e0101de37b485a834d021e002c10081ff02222b3c2e1851d0eee160c48340278036033400c802b10921ffc43887fb100a1dbc153890d123a45cc2488497030e2ebc13a835f0052009c1a6839080531dbc37287bf04360b9c00687bd0eda1d3c0998015009201447414027854e24740c3801b019a243424b8491003200ac42487fb100a45cc37287bf04360b9c00687bd0eda1dbc3a78e231c4e101c028401b8dca1efc00c821b05ce00343b6876f054e006c0138133002a012401480c1121a12443de876d0ede1d3c396807300a31af400040298ed6380470682790cba2bf2013c187123a014200dc01b0e5a38a200dc6e50f7e006410d82e706360a9c00d80610e961d443b78baf069a09d4280895f1022050c01b816280371db43b78e07123a061c0c7818d1c9a390c4fb834d021e09d45678ac30b36160c7474019804e033400d80290582272c03183190e36027c05280191c02209440188a509ea131426584c91c1620b49454019813e006c014876b0ede012c11e82071bee1b9401384e70f7a1db416089cb088a12fc00c80cd00c60c6c18c84df1c1a44e4406897504de37bc0d9836f1bfd02963b5876d09220294076c04b0889029624884e700c238042498e0309be11cc23c848f0b261bbc22d409f804e006c01482c113961dbc0318061001a1db418d82a7013e029424f891d030e4dec711818d1c821fc44fb40a5819a243204fc0cd0ed61db402580a4804f006c01482c113961dac3b682a7004e012c22284910a0e381c060890c80e73a1424c8e8c804f006c02882a70182243400d802700a31cb470340278922006c01482c113960034153802700a201cc24c872d1d0901ce3968e8c80a31ef43b6876f0e9e00040c3891c804f009c16082a70d561bbc955872d1cde3a4c73b820305e209bc144884b1fd500062478937017200040c285b08053027c00d8df5004e03044248803114a0a9c48e8187121a1244031876b0eda0c6c38d8497093e397c72d84070052111472e80490992385c27b818d0c0e27dc71f402980be006c6fa802700c61c6c22f8e6527ea399c265860b06e1006e00d81c702e60b4c1628e5700e6018c18d8319044e061c0cf81a31c7e385c01480ed00be014427193f51092467c89c89751cce1fe40d98e371cb2132c40e8829110e05c41eb8136844f006c02f81c702e60b4c1628e5700e6018c028800d0eda1dbc18c81bf1c2e00a4113801309c64fd4a00919f1cce395442481b309960bc485542278636025400d805f038e05cc1698063001a1c6c11384cb27ea399a00dc1c709ce05cc169806300c2003418d871b1cba006c23941bf808204ca00dc4c905a61dac3b68045044e)))) (q (q (ReplayFast.packedGroup 6 0x4bc4998429f8c7e0ff4373820112f2082402182c9053d350e50f83bd148530861e28b8296730f141df8b7a880b017c20249398ece24e215ac07700a63da415a8f7095973f4413a8edc8133035404c42058f420812563d08b0fc52b160238043035d112688e844887e3072c0fb80ad07e12b0e14284d695831aa4a1d4a1b92121cf432f49ef883a4bba4e9c0f92185272e35690df073d204e4099385075d26b619784231a8525aea2f884e92d3476411884c492cf0f3411891fa92bf01047ec494f8082025248ec3271fa52436297852d2095230e3f49234914b1dbc95f875e9147164c897489584da3af2445cebd04d6097c76548518042212e181829c9093161c52348478c9a0ff2421c01d002208ea420d1d90ce920f636f829507920b9a416c4ed0e3d20ae2e3914690531b8c3f49034904b1fa4924482382860cdc61046f38dea1bca40fc3cd257e0d6a40dd3ed23b1205e33a86790eb61f0c1ad4811883a49e2404c43f0491201e31e89ac8ffb0cbc09283588fe31ce439a85c323b51ef61e881aa8ec3051c2c88689049e09443d987610a5211642bc47b3865e47bc2c8916320d20fdc3dc87c513dd1d8635e874b808e00f40b446bd804604549ea46a98ce61a3e3e191628d130cbc10b468788ae4ca2308d0692141183e850915c8c1b0f3490c460b83ea18ba300c58f028e180216ec58f0ae90aa616e8f351e3a0aa479745598a0a414a27bc7550eba0e0227ac6cd0d2618d438f92e90cbd09ce02e827282330f3419a8119243113ce2e584e0809f0f1436b804e85870f1436b80790b8a0b0a270c76f27f1135e3629202898f10c47a444c58dd219da25ec3cf239912be9c6942489571b6c14d92f122a9127e3518b248933160c24bc51d083a170429e446d96723682232c6df052a1b02208c13113da09e21fec48722ad0f5e117813106b50a7e04980ad01b241dc14f43b79cfa170c2df8d5c87231edc3da84b9215a13021b8c6eb23490dbe3ad875306fd0bc6368863910a10bbe184928c85bb0b7480282b11fad0b7615a82ad1f9d0b4e3db93b2858b12ac91480150e210a962e584c285131c3c38b84df0d8109e61988d8484e7081c0aa42638b0a161c668425b85ee4cb212cc8431001089e84d82548407132442342018c7e19da0ffc2fb2101079624785cb0b61078e1528fbb053d071e343868f0ebd070e2978104837f3eec83c83b6837705c423941b7a53a0a920d1c7c10e5d06860658272833f077409a8162833b138c22d417383aa05320b8c059224505860dc82ef110d055620592748297050c1c040cd8952425a042c3d1010a06c2005c68d060e138c00580cd08b6136c010841104b644fc1f78718819b149c346800b03b20334271830707de1c641b981d10b6e491435d87bd2615043e007810f16a904e63e18354822333bc2c38cd4821f003c1de8bd681d731041ec8c8681d32d9c5b983d9171d033634693c0818b484c68b40c1a42602968738587187e0f64642409f99be33e42c38d1680170174005840d0d1a136c183825902965004009803680e70f2475a405380a60ac41548efa80a73bdc1568f6a80a33374530810b17dd00de93b920880531e442bb40278f22478a012c5cd26d1006e3f2860280171a3418384e30016116c208913f0e321f94005868d060e138c22d802104b61c643c585ff0fc5003e1e083bb16e500362ec84b880171a3418384e300161ed436c86030e31002e346830709c600343f2800a801b1a3418384e30c06002e38c86c10eb6084c12d814b241100160108213275e1112000c74b0ea200040058d61001a0e0c02d80051bae0724406800f12cd00360058001000a375c6b0874b0ea20c6c18c805d001a140489c8036801b003c00280010016375c6b0800d06360c64372801b049e5004012401b9bce1ef43df87b30eda1dbc3a78f512556009c6ec816912d6006c6bf9138804b002c23b800f801600040028dd71ac21d2c3a8815d02ae37441c183811ba601740e5880d0a02043c2718de30ab213946f4400b8ede2ebc01280050ede00a402881550016384c0078e4e80a300a4012874b0ea2059c1c1838100b2072c40685010e9e0c6c37286f9013e137c7ab9239234a014a014c029004a0164002874b0ea20c6c0b081591c26392c71a8383070201cc723846d08d6043c7298559019900a601280590e961d4423284e3101a050c01b8166804b016400287bd0e961d443b7874f02b605440af90b11c9e2ebc1c1838100e6391c00d85770af2114c0ec880c800b1dbc79281dd004a00140b1874b0ea2009400080051ac20e046e9872d1bca00a402e800d0f7e0c6c37280511ea2093c0528047018902960148d610dca1efc7a8824f00ba02941734051836e03443b6876f037e06840c38dd5218e208441c81e520b6183c6f4400580a2057c3b78baf005201cc02880250e5a01743a58751063600141c040a58df24f441f2880c800b07743de90b108ca11ac002905b01d2510c06080a481d31dbc34491bc819b416c05240c18c1e38a471d8e8b0ab2043a052c2770ed61dbc7178e87069a197456340058ede398c8de860f000901ce01e8066804b0144014800106320a9c0ac8d6102a60ddc6e88ddf037201cc6ec90f700ce373c01281e280e71dbc1a68abf04ee37aa028c72d0f6607743de863100a200a402e80730182) (q (ReplayFast.packedGroup 6 0xf341dc82a7209e1e7467b8a6117de16fc3b4891f10e62414a0a8c4907aa0e020e3c7bf038d12a629383c907a2462c8f144158f8a1ee42fc937f0f121f8c20a8f50858f16ec5184027858e170c8ef401787920f447a484150f22149c3df87c3002e164c0a38579089e009a0cac75b06762532013c1470f22149c79286bb0e963ab200bc4a9032a005c01385fb0bee0f241e88f490f22149c3e283cd0f721f0c2c989870af2203439782d90a2a118c0b286f3129625aa254c1471e91065600b81950c9d005e3df83c907a23d2401385fb1ee221ec3e28ef70a4e1f0c00b8f97109e50842548ed90cf219c41198fbb00b612442b6881a9f771d6c3c886ba9f2f1e447cb40178f7e0f241e88f49004e17ec7b8887b0f22149c3e18fbb1db25084243918b020206149a5801d002e022482d9239070d3eee3e287bf0f721f0c219931705b6130a43dcdb510f63b627b8c0270bf617dc1e483d11e9210543dc87c30a0e3dc428380270bee0f241e88f49082a1ee43e1872f220e0b5c243934a9f2f462c08082269ee347fc39783f7280a203240dc81b275521ee29386452842040498546bb9766089a013c5270f8a3d241e883c9248a462c013464f998a1b3466544158f22149c3e287bf0f7217e49bf87e310f60fb41f785af09be462c20a931b0d760614906801d0d06193c89d8712853f10cc14f4f6b82823afa7b4c5e5000d3d5e29385f926fe1e248c58576838f071c1c14f5183a22b1a796d3bf19993c963c8852701624eac93b863d044d3c5698d85ae916342840fb4195832a1b241e688b11d163ed2458c195079a1efc21d8429116218fc5d78987275522c636483cd1f690d3e458834e90f7149c2fc937f0f121f8c8d681d1020106562c981948923159c8c59244832b06543698147079a3cb45f340eb81d6340a0cac6d30d9e33fc7a887c50bf60f342fc8987032a213c36986c9092233f443d8791175d21ee2938579079a0f243df931b0de61d7c8508be71e5a0df419c9400832b3d442fd85f91e4a1b4c1e883cd07920ee40b7935d2316040464386d31e2a2f9c52c8cd50656065448283a118820f54904419590f620d496681949ea3149c3e283d1079249148c580291e930f345d74f258f8a163491185270a8e3d242fb8f249e931f141e483d1248a462c8bd857508c205aa797d3bb0bca468a792c6d30922149c3e283d1079a0f243df8547244601244b58407091e488c4c38be71e5a4eac78ec64d1c253c563698d02836f1d5c3a8875d036d391e7cb85b498db1de43b98c6c9c27045c093802293e304fc4f84e0d8b92384a10ac6d30429038e0718e0c832b0f0c0ca4dd79bae391a451c78d11453be63b693449def120c84c43b387920eca765c6cb277939a600e8e6880eb194403a4ec58b2a48fa717c5991c5d182e289860a89e71bac2794eb585f2095242bc2c910ad0f5e1e683d6985f17546174e938fc25112748c58d28a123063c688c09d1f1f2478a4e8d8b92474a745c6db22a934663ba8d189d0f01649ff4e85879e4b6a741cea10f95241e3b389069cfb0cec98e4e798dca4f2a73bc6c7258939be3639334855f1e7415742bd8daa0af2251c5bf0945226e363889a9ae71b4c6b94c2b8ec630aa03ec0cf00f939a600890749ccf174c9e342ab8f3e0aaa732c5cb26ed398e3b7938297bb1dcc5ee450d8ba21432730c5cd23ed2f4e19c8bd292e31b04271897090330354032402fa64a20640174e5f808e423a72ec7552715396e2e886e70a0a0a82003c7e9000d382e31a86950b06382a72cc5bd083a161ca2e4e57825238926b1cb1d0d46358a72ac5bb24c22122729c5992409393e28d8759258614f2392c30b09ce1c92726c6351af61a4c7f788109c97177c9fe4e498dca45a2723c0710dd6461a722c419094d1ac62c986b09c87095495586430ce51d36370874c9c83177c1ec89289c7f1dac9684e3d8eea1a5436a8a469c17382c9974e3b948e1e6c39e930e9c6f11e487084769b4f146c6d384f69c6b224c1014e338a422d6a717c1270872152a416c6cf1059386699483071c3138b612782189c531d9c8ed4e27884e151a711c12302d92d665ac879a9c43165c8e54e1b8ba2451a70cc4e50e2908562e082149c2f166c7304e138c3a03348e94e0d89b20bba705cfef0cbd20963b688249c131fa42e891be9c0f14844f690ec9c07042ca0641958216170c0ca4e018c6211a40b248678cc2219c6ed4dff97da311c1c58d129bef33d468b42bb8d8e0aea6facf27024a42426f9ccdf0216298a6f8c4870f6e1ed436087590fae16ba6f7c3c500f2171481c82be9bdb0f2c2e6817d24c537ae293875e9bd31b5c3dd4de788664cc26f2c6c106061c5a6f1d3f50e5d0ad62ea854680a70ad40298ef89bc346749bd4ddf8d364bf26eec29b0431376e19583bb069d2a7e1e5817d153d089e1c08383060a089a6ecc1d107f127d619789f49baf1b748c342018db608026eac1470fee1d2c93b93c29ba714cc8214dd18f420cb44814dcf8bb632924e2c5f9138937362fc852723d1368647d88dd25f5304e8489163024a44ca431c58118251d1636a8223119e218c3a286609b0f1cdc3e64d8587fa1d64a104d7f8b0a40f24c5c285131535ee2c0849691fb408c1368ffa912b451489f488b912a222a3e8c8fd0fa11c9e39587270f8d35363ad833b0672) (ReplayFast.packedGroup 6 0x499464c44cd8eee1dcc67643738d422c1202bc3c9075d00ce02b9391007a081c9ea9389006604d4081837288ff1d943b38d6688471ddc63640c7818e034478844018dca25b21fdc5950b9e153a1cacc3d19d60e3457c40578206081c01e83948067040c103803d0066054402b83959d6a448a02bc151040e00f402c9391027e4f548ec80568067081c019923886e74f7c02bd0b7285100ce86982070206448c1b9806d007a016434683070d1611bc9af84d9065e44fc88b815b00664bfc6da8e8b0f6a1f0428c8e930c5500ce197911706a61a2c89f868d08de0c1c103913318ea0a9c849835f08de136433d905b0d7a02f41fd83ef03a21c5435586df0846452c42b83951f5e00cc02b4395872a3e142678f88872b13442668f8e80af3d7c7b18f61287a3d92019c0331eea3dcc77d84011eed00ce01980571f163e1c7b38efd04fa1e640c58a1c8067224443880331f060e547c04033912221c44468805006611fc1ca8f8c88ff223c23f40339dfe00cc7c850d3840e040c891803d02be3ad688b832f21850dce0818207007a0dcc0af895f113e434a4afc20724710dce081806d229a14042838207007a016475a9123113e44cc1e69155060a429c1bc8373212221644af872d0dca081c17280bd10464f428aac20702063ad489190c322a31e3c89f4eb5820645342838207007a3ad49c892ad2712454484993df23224cc489983cd254545469ef9428a29b040c103940108dd451e709854aa27f0cbc1c04ce199c2160c6694d7f8eee35fa211c4231be944f63af91378a5e44da7d7c8a30a523eba3dec1f10ba61ef289bc52d004544b61df8c33225a2b8a897cc411a020e3457e5129941a28dc1c68a60a24700f411e863d2851108e2098422a22f44241ab87c325fd439637585588207081c0819238872b09f41ca4103a18e445c02c820721ca00f421492f124ee1a14033912302b6040c0e1512380b200f410390c7222e10a493b92f121ca11ac07c8166a23b160c2c38b24a22f016401e90c70d0a1e3c0338207226608f49ea83cd06a23f3a872c207007a01640a890e5218544261039133047a0f341ab50f78d4a439e1c68c46a1cb4f5409f92f0a1c709f458250e195a62b8c1ec8b06a1bf33fc68986a31605434e899823d079a4244861410388524bc4081936281f303e408a8bb30479431e10390c3860e094a85bd0910f8619c285ac27526a542ce31881cd0c4d42ae288846e81c71f9c9be862b01c6189a84cc5c10b06346225bc4b700c9425e26f8464a11f2f7c1e18a50928316f44a0507983ea039a65ec79d0f4232f283acd511b56365c2c08d789f3b1d647ce894b0b5d4146051824106fd3c7626f94168753060c0e1410183a20ea4080449d8c963c72249c49d09261992827d077250247a281ec77514d140e63b6914c9f3f3e7c8d584d6a06b06647464f7f86d23dfa2fdc17f0bf64912811c113034d00fe01f84449fdf149c2bb4feba42e42441f94d959b2a170c2e08a709fb3122c2e385e70b653f4e2128e649f9f1d7c1ab80f902a93f1e56d8ae10b0e2b5a7ddc7e90ba2142c39784bf01ae3e5a327c6e90c9e48dc9784e118b82107470888109f2f12fc88484b89ee33dc469c86d717753dc636a86d3173524f649e8bbb0d9636da7a8c6d50da62df2706c5991c193d263dc87c317f20b4439743898f8a1ee43e1859b07113cbe3c585e926f93c96a29875923e1131e2cc84c69db30a4c32682189d5b1b3496f4df78eca1b3410249e58eca27926f9cc410da630e235dc593028e059c35d801d0a5603dc451939497e31b2449c483f88663a2a112c83f044928c63dc87c30e5d25ae2198200929b0df443dc30907ed206e22b8e908f7f15d482b93428c9f193c33846bb828e059c95a803b02651ace625838d160d193e8ec82330cf117de91b894c8af328343528a5e895313dc1828e5c882b49dc20a41c79486071c53144158f2242cc01b41c787b228da04fc51f248d005e00b858f0f721f141e4801707a24eec8c585e51e5e189c2ba846302d1005e00b87911e91005e1e483d1082a005c1e681c70952345c4c884150f860ee45f88c910f42298c0138cdf013e37cc48489390fe2219420c8a471bb6086c32e86791a0512a61e483cd07a21f14254884f0a4e16c40e384150b1a261c2fb8df6838f1f1429384a90b62213c1e483d1002e0f342bc81c70c9d17de748856d2446149c3e285470092101c93b87bf2756045c2588226838f33dc2c68bef0ed21e741dc8a610b7e238c49889c10bb6149c3e292230a8e101c02485f712521acc3bd8c491a123a4493b856d038d17de1ea85f72425193e3ce87c50a4e16c42ed83c907a2005c1e683b913220edc47189310c9e484c0a388a31d05193e3ce88e3126224a4359877b189234240a388a28bef3a442b680368af315e43b1879d0f8a149c25485b10bb60f4400b83cd0772193c2fb8a2a8c9f15e43e28527095216c41e8838f141a1d8c3ce85db002e0ee42fbc5bf24e115e61e691bc895317dc2bc84a90bb6005c3b183b907920f443ce935d24e20f44013858d244517de1e483d1082a17dc53185bf19f117de1e883c9082a32442bc876307920f4425485fb0202462c0b78415002e0f341dc87a1123e21cc5f8941507aa0e2c1c08c4a8af30f441e484151a2e0f241e884a90bf604048c5816f002e))) (q (ReplayFast.packedGroup 6 0x148485742c78b860b1a90cc1470a4e228a8fbd1f70d3e437a711c1f11c4527663c7838327ae04d422389d8a42b1c2c386898c86c3170c1b051a38f42468a45cc51d0bbe16143c788b90eb60dbc1c183d5026a512a45cc77327ae111c2ad88b91d410d8628e8360a42707d41774c258bca3092904c1471146115c3ac907f27ae17c42f68251017a3ebc03693faa40b1b5c6f75203823a008a8fbd1f719fd26362cd87e722e63ebc4c64e9f8b8e3a7a8fdc5c70c6218ac2f58faea3ef1a9457e51e7884e384a8f1c447026a157a8efc33b27d147760bd81c2a15f1db44f690aea3b7177c9e9405787aa0a0c02b51d9896244f28e9c3c317cd36e63ce879f1b7132b63cf8caca39f4f5c22a87149bb7086c0838dda869f1474085834f0a7d473653b85c31515472e1e6832f274a15ee2bd8354948b274c52251c18f82151a294c52913f946fe246846493bb0cd44ee51af822a0d6288ac6e32229027e2c4809ea35717947f751a58fd2142c2e88630a3470ef449f519f88f645fa4eec5d303e2465c99e8829289200e44ee8880a32b1b8c75b519182524bb2381c7eb1d6d0e1e3818705017906fe19b81d703a606fc1c35187879e46ba8c0c1d1234d45ce2fa8eaaa2e300cc0b15161919a23946af498d931a02f27b2c78709621d7a733c12923f127061e6854d13821494291822f0452008a710c3cd25060d5c11782290eba30bc793461f815a187a392c725128d26d61e88f6485cf0b8417380d70645223e02591768967445c1ab41a78bae399c71081230b2e07c444786310c56011425985a9034d016602c89b4a27b016489e513780b244da071c05901c5451e02c9146893b016424e4e5f80b2397a7e7c0591f9d384e02c8e128c9f0164327438980b20e2220ac059082927c602c89f092e301644b845f780b217da0cac0590329375602c8dd49beb01646fa4de380b2378a44ac059112912ae02c84aa92cf01644b3484180b221026a6c0591a991d8602c8760903f016440f490d80b224324b4c05912d1274e02c89d28963016425849fd80b227f2452c059114926b602c89ac8de7016437950cd80b243320aac05902a9456e02c927e85df0164177403780b200da744c0591d11367602c8d9ca2ab01649b1514d80b247628a5c059242907a602c81e89e4f0164793514580b2473a8a1c059279d412602c90489d0b0164742512580b24e6a891c059260d27d602c89f4a22f016495f50d380b248720fdc05903f5214e02c8852a16f016493b44f980b213e284fc059213d417602c935aa0b70164978497580b225d2406c0591019412e02c919ea063016482d502980b241722bdc0590af5408e02c904a817b016405e4faf80b240c2011c05900453e4602c90289b0301646c04f8f87ce267271ac76f1c693e3602c86fd0bde45642c886ff07d6214c05e81f50c513e2e19b83e723dd3e2628e85831a5d235e2f4941f11ae16ca7c3c94b0b6d382e20e8e0a9f0b086c7874f83a2e216ca1b0c3610ca6196c48348798d3e1ebc20e8f770e6e1ce443c938e9f0304849334f7f8b82107427087370e7221e493c4f77842a3e9a7bac21b1ee7041c8fc4f678c724b4a784c7e51e1200044b192f304121bc48854f658dd602441734f63865e0f341aa4d1984360d621d5c5871a31020e02c9421030647a424386d90756225482d850f01064d2a510c29514421192190c2fd06413d7e7af83ab28413d8627291429ebf0ff4322837a9e9747a44ac87591e953d3e1e5925c9e97172c24383fd286216ca788c5c71dff1e2474f439980b244dc1cc80229d4f01648a24e9f80b217a40714e6383ea46a2405c5cb205d15de2f487e70c55120636f87c6885717e42bb436382f2408a143c6e720a501ee21582b4806300c415881fd00f6202c143431980b204ac96c41af80b202444b183190636176493381af06c613f4240837085ef038417b83229cb31cd439f92b69393147471449c384621ba498049c18c420d6a25ec12f097a1d74a2042a18dce0a824dcc9af06b526de1df8f42936718d428e8906935f1d749b849ab8b8e230a4d3c5c92435063e4e4818f1d4d26761e5933a8c431d742a641a7835618840d349878d8a410a4b1c3d101221bac17444e18da639621b0c361150502ce3698635281d02a631a8f4a80bb1fa4058405b825e0f3c94c944080b3016c05980a900ba01644b183231dc5017ea32833100ad016e270821b12c6261c02d89b700ba017c37789b913821bdc4e1877300b23b8c9d3872d28ae11dc4d9857f1d3d138602e80591116258a058c6e509c1016e4e0805d00b602c41ea837d1dfe2672412c36706ca3dba058c67b1e2226747a780b1130d02d62e791c08163502c02d805d1cba0df44e080b501664cac73187dd1356270c058871911fe0f1c36c85850b0626bc41289a69e9f19ec7a789c09e23270477fc38d12c53bf67bf8ff29df71b1c9934eb58c6a1a4c32f4e35878e20a2636c5cf22492eae3b28cae973f0ef41df8a28973b1d6c3ab875d28690c0e360830328650c0618081b691234ab49cf488f8bae153a249c4930e3d223632182070ce521c61f7801a900b1bc403846bd973a2eac2c18b9e8d1b1644759468b9856097209bc85b1d95040e745946480cf04dc71a88268067257c10381032246431c01e803306a2045403380590f1e12c489e44cf9942) (q (ReplayFast.packedGroup 6 0x18f40ff85f7234e2fe4125c13f070600cc846816883ff019c8d38e9b17f21b8497f843b0df21e3c25d8d4d0e3619449758237220a37840fc888d26521bec2308169028602f405f878f0cf60d7c1bf816d03fe3b8c35388e111962214862885f1006092c0348ecd1d4a3b3c17582ad0629469e03386e125fe10ec31e878f1a9a1dac22f9181a65242ce127913ca06b4a6c04944bb9bce19043a987590866141c98b876b097611e401991df1d0d12ee6f393171b6a1b8472585931bce190c32085071b6a10cc09f815900460b36166804309b612ea7e7c2550066187c0b14f2ba7c219c43ac8643228d392e3ad8e4a9d2b1dac8a681552661392e3a98d989c1b408c32089f49b6704548114d9987060e0444693888a1f4e54446821689fb143c27e80bc9b1702bc05c81f68beb1e2c1f785f50fc5350e975803908f129ae2e08a6a9a3b00cc23a4cfb970a0ef46434cad9506353a602c5bb0b7a34725a4cb87077a3222597c3c3021638a255ec5992446479c30e4ab787aa26720cfc51d0bbe16ec602924f033e494a431d24f2896218c0cfc107033d2aa62e387c6954b1b94545c80d0e5d019e0338a75916e33ec34e8afc93e3350c1df83c516e527860108015047522de34a86a315fd211642281629127224c45b49d98f4232b2418c831166122e68d384dd0d0922de5a1869d1b65224e34a86a3169120c634e8d98888f111c1e083bb15511a1629085c90d07391c07a85b48abf1b1c55b455b8eb216ba25bc5bb0b822c2a223cabd077a2a921bac0ab2579098632481b3849e410410c40678f1e47dc033876d03660cbc0948599274a47e4841909110861f1437b85490a9e09cc37c837f1cba1bec30741db87de0fb410141d980c611ca0dfc76d0a421d7a0d9c06723ee206c0d981db03b21bdc0df41db80ce06cc8c091f700ce06cc37786fb0dee40d41fb41b380ce16648fb881b0dee06cc37c86fb04c2075c1ba9403088e093c3428f9103b6166410181d30a4217242da861d244638bc08b91248367019c2cc91f7103612dc2ad814306ea20c42379403084e093c34281b28ab747dc033881b096e1be437d85990eda02f4036847708f211440318375087245244f844cf942a1a8c54544b78dde3832223c59900d610e423a437588a2018ca33875d1c5e42da0edc76d08de20c4213915483671db47c8915480cf47dc90c81db00ce1bdc0d981d9037f1be422341b3865e1e3c37b913f06fe075c12881b280cf076c8fb921906ea094403381d90dee06ce37c826081e303bc0b1406786ea093c12881db0bb647dc90c878f0cf61d8c1af86f71b161be4377806304c206fc0d981d71972133c25b849f2682097493c91bd0702147475085bb064e34d449889331f86240c45488b7254e4cbc0788066896f02ac3f483890b364c8c859846f08ee1f0425b803312da39e488044cf89ce14449a0825d24f246f42dd8fc286eb076c8fb92190df20dd40ec86f7088f1bec1304375a3ee1be40ed92190dee1bec74a82618c0a02f43f4859b03ea47ea0edd1f724321e3c37b81db099e0dd4128824f00c61be43428261088e0cbc3b7806d2142184423983c71f9d111e3c781db099e0dd412891f72432018c37c826106ee1a14127832f0ede0bbc45c81252279098689f8143017a01b41304375a3ee133c94681db065e1dbc90c929d0dee362c3c786ef0df20dfc1c183d5026a075437d83f724c645741e3921720d2111c228868300da0dd408381532396146c23c90710b4610643938ee30ab61f345978d6908da16ec4ec455b926224cc45488b70a82157c58a44cf83b6424c8fb9219253a1bdc6c584e70a22141c280851511260f542ad928104a20ddc86786ef1172041c93a8a650f9a24c493c8e4b099d22e68b891f8899f22a4532876324ca133c4f0820514e9224e197878f227e0dfc0a182510405209e01984728ab70cbc3c7810d0705098609f832f0ede11cc23b827302a647e2101c5010a2a02f20edd1f724324a7437b8d8b0cf60d7c0ed83d52682097493c851d251a46f42ef944b0b76493c3e793fd24a609844988933104e22a445b8893265e080c2ad41dba3ee486494e86f7251a46f49a0825d24f2076c93886ef0a3a177c3c78fb511721b1c79592c2a4e33eb493848b9866e0e0409a8d3483b747dc37c91f725464a348de93410b76486493c86f704ba177c45c8251253a076c05e806d00c611cc7508419280e24c2961c79d0b761d8c48f92bfa05a1d22795cf2b24e1076e0a181daa54722e412891f724321bdc27385110a0e140428a80bd0286076c53291bd04ba3f0c93c41db82ee076a94ec49f251b1be475948b9a3ee1be475986f704ba48648de9341117249e26b4cb230d4635a224fc49f25161a8c78dcf1b1aa94a2e58a8585162d127e81b85830b0e127a759c5110b36182c7599224a5030f8c1f280bca4ff0cdc1bf838307c645726c5c7731b1549e657c86a319c549de0798356a4eb2c1c3518d02a4e32afc3518be69b171ddc597cd8b0d462cba931c32f0f1e0dfc1c193d703aa192432383f7078e37d27ddc6e31f75480e0989202887f17542918f911c2610fc2a752498c921d643238e130a91491e824811f02c527864f08d6283471fa49b7851703463d1a8d2c7e90dc6142c0038de3234948a62d785b103324322912c6fb0179487685b837ea15f) (ReplayFast.packedGroup 6 0x10a402590b70c7a1e3c3b58237111a138c6a8932906fe4b2422e916d2426169c317445fa4d635f4233845e9bd7019c935863d271a1e3c014876b100e10a485b8d512279117e78387c10f6a49ac9c6863108be18b2508cb090b8a28426f0c5c1141d35f678387c10f6a49ac9c686310c56117470c4d518f1e093c8e7830906fd341e0a88e5c959b03d483840a1805202840ff8d0695932b2434c8acc9a5719d433c87592381341e01480a119c32b045814c978cea205c602c6410c86480a5a7c6e90bed2b0634c8afe920308cc33d867081e70cbc56083591202458c32183830f8603cc82d86788d1f1e7c5a7450184aa0be417044bb8d1e12ea0ffc6a50d3a341a05dc0ad01761462050c02900ce07fc0508437088e166423c41f7877a2aaa050c02900ce07fc28089a9014210ec21490b70c7a1e3c3b581f708c246024d4cd510d4a209e88e928a83ef019c050843b085242dc014878f03ee209c4d489e9a3be408a4d4c0670f1e07dc050802903fe10ec21490b70ed64ca48b6850122920f543ca8c972681209e3c7932908aa4e34a1b8fb083ef019c3c7863d0ed6028421d842903ed028601480670142111e31e86751d161e3c035803326521154228943724390286033863d0cea19c43748e8b005207fc2808db50f1e11cc22a8451104e473c982943705fa02841bf83371dc6111c4d4482780ce18f433a824f0ce21ba43e181ff08e611446fa82370086094422a84790052209c0a18157017a0c7c073482783fe11cc033863d0ce21ba433a87c308a2093c6fa80290a0208dc745825108aa36d4923873b1351140631e878f08ae4ca4127882720b6140470c89e8904f209c33a445f88be3862592c63d0d51138e3c7888d09c64ca2458c23305af065489e41ff80ce13640148db503fe1b6c9f8851883ff18f43c7876b0ce24d0c21d8429265207de85b90b28143408c11690931bea04fc08a83c7227e22c40b1402980ce07fc327801f239607dc28880670dc207fc327801f164a00a40ce859b08de106409f896d0fd247fc72182d724821e6412e934106fa4f141ea85c101412c9603381f703fe193c6a6878f17f218f4033876b0b36092a014c5110fd21b842c7852b0a02052401485ed220d07fe03386e1180a07dc4b687e90a2247fc18e929b271a07fc7458429045a2c92602c0670dc207fc6a6876b25fe1e3c5fc863d05d710ec1754b25871237d20ffc0670dc207dc3f4851123fe25b46a6831d2102440406e8c05253618fc592859b03fd301628887e90dc24bfc3c78bf9087608dc446932908be25c62e3863092cf480c4b348859c264fda050c0a111524d3a285c1ed02c50b5e3f486e10ed644542e8850b110a0b5c26f9107271a0b4446142d78a16416416b8828910b142c3b58f491051140e28b850322b914063b5863f23c907fe71b8477015e122c4b841f780ce07fc0fb86e1212612ec11a822d0cf64cc4214905b1e4e04fc08a83c7110912ee33987fd0cf50f8e82d914d0ce107de0fb8067241e07fc03384bb07c630147458419162a140412e9341237a4d3499792bf114d30160fb8067097607fc1f18c050c9e326600f8e68980b01c400789a984ba4d048de8fb5269a4b0c5af86c913512c5658a8c050b7616f434e8b08801f111c00790f8964b1e443b5863f1bd52c5664c84b70b821a7469548e18292392a456c149044d1a9e3708679279a416a0fbc0670dc207dc287c4370b323caa0fbc1ff03ee0f8c280c501162a161464c45018b0e160c6be869d16490f8e0ff83a98a1e019a0fbc1ff00ce0f8c456850f097635343538501083219b40fb864f212e0f2409f83a883ef02e405781f71bc2238470e45018a021b8433886410cf601ac0ce84728d4f07fc03383e30a1e02e405d84bb07ee232c35393309197190c12a836e8a1f3534370850e915b019c0ff86e10cf219cc21d867a87c70f8c03384bb03fe3534370850f0d4d0ea6532876304ba4d049e28fb50f3a0ea436488ad114e22bc49288e7205a41bc5f4838f07862832353c4190d4d221670e8fcf0c3e2212353ca6504ba4d048de934d265e177c453902d1d050f8e03383e30c9e04fc0ff86e11c9619c21d4c545020e0ea21f1c06703fe3534370850f17ba1a9c21d867b275e08dc44683e311964d0264ccd570d3a2c5a58acd4f0d3a2c52465c8cb026a0df41ea928100da325e12e91bd033e4d321f1c0670dc207fc6a6850f0d4e106421d84290cf64ebc6f0880307c61bd411b888d110a238609a9341119709748de91db2699221670e885fa19e0df21f1d105233a07fc39d806709762994370848f220e1edc42f8605110a1ee48a583e32452146c12e9341278a3ed43ce9046910b06142d9485f816e1c62401c51508d2119c0b681690c3e44e2353c1ff00ce1b846a6850f09761dac3388e8b1a361d643a986410c86392c247919d25ae3a1c0a184730c0a1454353923924fd1a9e8c585b68cf7392c09f914c85d708b489e41ff80ce1bec37092ff08522fe43c781ff2046045490b813f1c3a433c89f41ff80ce18f437d86e125fe1e3c5fc82ad0df2469c0ff9049062a17dc175460f992e161464c42eb80ce35341758bb2862b044c95842eb80ce1b8497f843b0df22fe43c78d4d046e223437786fb00e20e0c3079148855b1184019932884c7098c67041ff80ce1b846a6878f0ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a488b86e1045a0f8c05b910104a625b408a83571462139c2348fc31dc62bea5b6cc7316da1b1c5b74c738d961b546394dd986620f1c8348f2b1bb241c2795c331078e41a48d983ae984704a4a09406f857601bc67e49f59e5649d22afc50f001e157c8349217008e4d8437b9069066227d22afc9f10dee49d43b98c23001e1d8c89786a30abe238c49888ca8abf1b542af4f2b801e4d5435180ea9e2b3c5469d8a3c9e2b003c3b1912f0d464d5478a832d16023c145554f158d46003c5694d3b871a2b8a61ac35d06662e742289202947b003c56886a3186928e651c85bd1479219608583c312122cbc4328d3a9bc3378462685c5147537862e185c11471284650885c31bc11a1e3c686869d9f33142e28a589aab29dc8e68d54942b28547588b168abf157c55a4db9801e2db43518aa69a8744646a14c238f3a1e7c6118db89d9b003c62d86a315ad3a960078c730d462b7a73ec3cd138538663bb877918d1309610d8c24858f171c1634e0d845a3e42292c525204536fe34292229b331bac81c4d7d97160f045f641018bd20402645cccb0b8a297a080c10126f9309e1e28b84979f1dac3738e1a964b05dc2f48ac6962b2e2c1de8c8c94df170c2e08a6e95932fe4116889f009618f43b5878d00ce1d7c2958154948b1cfc29e4a158b8616ec50a49f5878e27760cb90711273074481348e1878a2aaa465d3550f991e5654189390a3a042c5e7434f87860d3a33dc5c71c8d14de2e185368c031dbc42c83cf024227748be45f787162f9a2f9c4b11489159e02392168a1f003c5d640678ede2e7422c9116801f003c69480668a031b8428744bb886e3092207c7a10f3e2de2163c7590bd23c520ddc0390361052e21690f281e70fbc0a540a1a55a1402007c00f037500a64868bb2801f019c007832f17662434592400f801e07fc079802901420fbc1f6870b058e02f216bc089097d0b1e2f4860a81e7003c0ff8067058e1ba431e9237005203cc3c5876b05ad0b1e00781ff00ce00a405083e707aa003c3808db5058d03ce00781ff0052003c07980a107aa0f9c033823300963a2c31e90f30ce20b1c3e09214858f0ea4163840f0d4a12dc9a042c78ec63ed41c78aab26a22b8a050c0a10377003c0ff40ff81fe0e02050c0f30142012c033876b0c7a10a48aa866f058e06ec2fb43a9957e1a945f642c7805203cc050804b00ce1dac21490b70f1646741d440a180ce36d431e80f300521e2c74586710d861ed43e087c30dd21f8c386921523661fdc2ed870b178224dc050904904c208dc85b931484c3010c02381b08143003c05089a901e646744f88a651c8e02843b18795269a3ed46d3879f25b906ce82481b081e7003c07981fe81c726342f980e281e7019c9c680290ed618f49359455100e10a48aa90b701e60f9c0d9913681e7019c3b5863d100e00a4935842922aa42dc78387c30f6a51549c6878b01e61f8a0ddc0ff09ed03ce3c5913d0b5234cc130400f814200a43c580670ed61b8437b87e50dfe1bf4007832f25ae03cc116823524723a540dd83ef03b61cbc0b884730cda39f20ddc6f70f161dac37086fd25ae1bfc3f287e31b32159c0eb9313040606ec3a640f38052003c03386f70975003e01480670dc21bf437f86f10fca1bdc050878b0ed603cc16384190cda3534219875f0a36159c1f783e703b61cbc552817112ea003c71b857f23522c549a08fb50f3e3cfc54145678ed61e2c3368d4d0ebe1b8437b8d9901fe0ea6139837e858f00a403386e10dfa1bfc3f286f701421e2c3b593310eb64b5c16383ef03b606ec39742c791964cc2079c0671a364ebc21d80670dc200a437b867a81770b1c51785bf17fd02866df80670ace0ea407980bb1c1a27d405088e0817736fc1d4856701e6019c05d843b0c020524334d14d0d5118062b383a900ce36fc07980bb0d5219a472540f3984e2b2205dc02900ce4e3430093171b7e1e2c33a86790c861ed43748c8b01764e2418f80f31e9a2b22645cea500510ea62b383a88e271e843cf8c8a8acf00a43c580670ed618f422b91e52652093c82d926b006635f205dc7e31f8215b42b380bb08dd18068ac83ed0c021c4a6dfce191b7e07fa752c78b00ce1dac741c6751c871d643ad82269c3336fc1d44deb8dc210cc1524dbf868200a43c580670ed618f422b91e52652093c82d926b285235f62c98474888f111c6df86c91a7d0b760a382dc9aa317e48c64ce1878642e2612c6750cf21d6432086430f82384c2a648c58d5204548a64885827e044c8ee471599961b5c5c5466b8b0633a2316cd0d0d92332a278c33720dd138e8bf894b1849111e36286cf1a79103e2078d5b0b7a3482207c5bb1189092e7c88884814319ac4fa4029805202840ffc1ff19c10286033863d0f1e092c19780a100521aa41168235088e1ed43e087c30db62ecc1ab8f27081e4ca470c83070e2a1364316847d82ba189a223c24b00ce18f43548235045a1e3c05086710b360f8c156811509e1092e12586a500522fb41c7824b805233846f5806704961ba43fb86db0c7a00a422390b71aa208da223cdeb008e019c125866f0052111c050859b0dd236d423c86db0fee1c4427f85130f1e1d2c0b6913903e2094493f82ef2316452423e424b9bd602842cd806725fe10a402590b70c7a1e3c014876b09c6092c2fb44e3a5fe) (ReplayFast.packedGroup 6 0x30d41aa4401a4060d5a172c439008e153a073cf910b3215242cc8e271c25019e033850f0bd60382033c0e10a1e019c073850f23e6019a073c0e7045e08a43b7800f10b20c640f1c4511739039e3b780e107a2003c1aa8333173a39e4228808b222d034e0ea87e28103160c632407388d2119c0b5406781c21b940078073015a02ac057851506362a9451887b70fca0fe4033898f01120ba417284c30412442c2128d9c80cf01cc05780ad01c214540558aa50fca0c6c38c800f07f228c4372850f1cfa1a9c04080e70f1a115c03388c10d22111432484b108e6034c17281e306ad039e039851501c20c6c20080af01562a9405687e50e32143c73e800f07f228c4372842301ce27d424f927481cf02040cb9069059201b430180e70cb7057490b4081845e0204174460388ee11e422884448bd739f453a41e381ea078a039c00f01c201cc73e8bac80e701cc37c8a748af706042bd85b30eba4eb22bdc1810b6901ce07080731cfa143a039c0730dee29d2236c2c1032d01ce00780e100e62eb4177c64f079a11b20a2cced0b06337a039c0e10dca01cc2008145101a17ac759407394ea0bbc070850f079a003c2bd83310df602f403982830d66196c1988a77001e44bc1ca8749126224cc4758f891abe358a2bdc60324e9127e24f857b0cb51a9e1e682ff04a608a417046038c06196e007912f0d462bea301c9f5093e003c211857b94ee003c3b19129225e0e5489685df0f9e24a4498865b0d8e22a49978d6285df143c070801705de193c236c231184e04541ad42ef81c2003c00b850f05de29d222dc22f024a09e21f8c3310af6485a177c59308ae0bbc4a4922485df1dbc5ce8d8104520d520d1c7511739051628887e9220d03a60a293ad272d038623680e1034622dc37086fd0a2203a43f28d690b3638da070c8b7106e22dc070800f175a1a9c90b40e1801e03a445b86e108da1f949e086fd054a44a45d68bf5184e0bbc3538359046a08b404d83e3003e116c1f8806d0e9a03840b1918b112e19f40c4ceef03123bd47ca43f18d4e1f9430183f1274648b408688448d4f1b8409281150d4e08b41f14603984e1bf43f28603245a45143df84291006045481186a68f7f1f949988d1b0eb21d4c32182351d2a1f8c09e811520d51ade69d8ad08c0744048a242ef8fca1e242c9860301561454036874d01c20bba301c6e10fca180c9d1922d021a1adc3df46038fca180c8a24aed8f421e7c57642a58dc2141c98b843312ba436c15242ef88ee2b1c2b6816a834714442f786fd0b1e45640d182ef0c5135c681b8f1a80370fac00d4d698e5e47fc880817094ef29dc3518eb091271dd470c446d88da224c41bc6e10a1e309c41b8e851a1708b41f1801f2245309e3ad8333066a292e82d9330941f216411b446d912638cc236474789323392236c0e911264c8c038800f1496309c1e7846d141e3b342dd8746984f003c07586951a15224e07488930fd2144445b91532459292e0748a4a96ef4d1c53c4b6f984e2962525c00f16dd224e44988b7282210dc3ac800f0d022eb2512ca4b144a0efc5bb4a4b878a0ef452548b7801e03a445b4d258f3e35dc2c38da898e735c42c38da4966b23845064b1d966a161c58e4b6f9c721a54621838b17d1224e5b78892989b296c5c3c3c5170d2dbe074800f175a0f1c8348bf50d2a44bc3708b6e97eb2bfc1c68c42916f22dc8974b6f866208d4116907103060f8a553c33120dd224e4f880e9001e224c5fa8b6f14ca1acc0748aa696df37ac5b7931697eb03a400785070d6629944f88aa7801e283c553869d18852a9e3b18aff26aa2b7c9528aa6912703a444980271e292dbe02190349067149c92285af2316252c2ba4831a4860d5a236c833106103a6074846d0a1e04bc1e7805b14730d5c30bc439084e445a236c6f701d24c8c2368bf9113e10a40748db51472003c5858e6920460e2c30b8bff0b822fd2236c0e9264611b2585cc3f0b7a16ec6264ac999f216ec66f4a81932a16ec785446d947211b407480710f561ebc2878a81001e44bc1ca8a0f0d463b349618ada95031dbc0078457173a2162236c46d0b7635a251cc0e9264628e2539c41d120d28f61e7916506ba04ac88b4319879e0c6251cc6f701d201c428783cf1472227c5fc8429224528e600789f514710c6688b831906ad28ee61983bd16cd28e63a38a0f8d660e3469d8af716022bec9718aaa8e8f32e400787631d4a36e451e8ecd16da3c141de89090e8e0c9c3cc8d2e92931e3422b9130928328e42df85c518a1157e2af8a810b8229ca2afc5c30b8a349229bca370b8630ea267c53718b216fc51d40e981d216e4287855f1d3625048c889490d46133c2df85bd141d133e4a486a3099e171458549418ede1b8c28384310986435c23984510a42269c098911722d9157e074800f128236d42af494181d2003c894912f0b861a8c57b48cb92822c2c2df8a0e8abf37841c68a1081d31bdc00791290d6603a447083c5252903a62af889f0876143c21491170dc22fe411683e30dee003c5b780e9078e302c07a921681d31d8c2af8e9b1b6a227c20c87990a1e2fe40078ac9072a1e74639893122521bdc211821b0f9a232c13e80e896df157c5b7850e98e722a4471932f172103a63ce876326aa03a41c693b51bde30e25b7cbf9001e2b241ca889f0876)) (q (ReplayFast.packedGroup 6 0x18363bc8e3304c6019c3cd891111520e343cf8af70c1a2d2c1ca86b5020e27425a5c7ad00ce01c463449d182322eba306c7791c66098c033879b122223ac467860d225e3c3c4e8821b22fa205a306c7791c66098c033879b122218345a58ce28c1b38cc1c68af70f5e0ee43bc826300ce1e6c48888a9121e0e2c3cf8763225e29f462a411984620464306875b0666416c2624ce1820e04841c58be10d6a2f8a5a5ccc1042a33421c2d0230709259e118896680bb171c02e4b3d967a1b345a5412f80b604ba64bc21b04623c3c6204c93a22e0d52637c22d06a931a657d8af715562b8c1de884898cb258c17b89b480b7016c2178ada936f283457189b715ed1eee3cf8763141a2bec3dd8aaa825b10bc88b411b825a046c8a64c5da14e0bfc0cb4c57928e44941b8412fa30e04bc02d804b22f106de37280ad063606dc170486990d24d6410f8b5498ab2f8c5ef849917c11c963928962989f1b2c4244aa7877227c46268aa714f130d63f29194985f1f9405849d18d8e2742610c6c918a930561938354981b1e7c6f088e316d31b2c3648b6893a33bc431b8a69043610644e84c0584061cba601cac10d1d2fd608c864e816b14144ad87b92336169c05a47bb8d961eea5f9c7e51c912e768f88c0521d5259e37493e1246e19e4221896690131d744044817902e1cea5c4c76919c11806849860096f31f9c8b94b778b2e388a5bac5871efd06be1e881ae8e8b0f043a24005840e00120e2c6c503892cbe0a5909e870b434c1c241018eae0402510c6cd1d691a361e48a208be317c43464b17805642d2587c79f17d517d62e58ef688ff1f9c2fa414b8c82052a1d3c76308fd0c061d383009613148c6174a1b8b7640fa4f7c5871ca91d863c68760935b1d9450d45e38f3a178a3f8c6d313dd013e2e2804e8e631cc43f848498b762122224c76f135905863b68e06805b00b422440cf819e0582002c01300092b7e36f8d528d3b0cbc9ca41c58d3a071256ec5c11ced0af61e082bc89471b5c2514adba24628f256ccc4f0b7a31924e8c9b513a24222526c7e903e5289e51383c5077a2932513cb79077e289a56bcef111aa1ce487e4ad594fa29ea568ca37078a2d9a52bcc2114ad2b065c083c514a929f631b8a7c954b30cc1df8a3695234dcc6414a8d99e6336435a8ce694fb1474a048efa94f72dfc1e28a5294a329441e28b7c94f3298c1e28b8e94ef2e241e28a5c94df29bc7bb937894df31fc1df8a5094d710942ac48b98d0a123c05c9243117104063ae8101283d29262058a2380921112505c40f12b519ae3358cda9387149c4fe49a99ab216fc53d49459f0a45f2499cc530b7a31ba404c3332406202488b42e3a01e0b8c7ff468f99a23d0c52a443987d60fa405e44278b862952207c439084e480c7c893f683ef1e843cf840f1c1e293403c8c9281c3153c3e2835c80cf1a3c07083b9001e24cc070806703ee35f43528579957e0f0455541f780ce03842bc83b903ee4a8458a41f780ce03842bc83b90d4a4a840fb493393862eba0fbc1f715c515e647786a511c215e244bcc5d17d120de4a28be0902f01c408746478c8e29241e28b748c8f0ef41df8a22827304e4643449580e233ea09cc3bf14b104ae3238451084a14b4a1f40e18d1e04ac24a8139241e038209cc495027210dc9358807045a3e44340450f8f0e44f224ac4950a1d12de25b8b170b7a2c2224ac00f0272201c1d4812b10b220da0f1cc150b76300a09cc8970d4a2b02095c50f0256047621b90d512b6325c08e8523204504ae033800f03c607fc1e785d303e204840d591970256166c6da813928ae025c07d849483c7019c0f181fe897b04a49634385825e12f4a2082351c1904ae21d82610256205a0f1c50f00ce003c3b188370b361a3ca2b8db5146604e444b86a5070a2844484879903c504e640383a9027120de287800f0d1e201c1d48837027304e434343a98ede0ea245bc77915b120de033850f0d1e26a444b86a51b6a515c51988370ec6078c484879f1601078e57b88ab100e1dbc00783950a3a4cbc20c92ff24d61f0c1168d2f03c63c9a09cc30704a608b409c888c900f08d4403489780ce003c3cad0e716051a3e007868f0d3e44ba347c06721bd0ea65ce8451222d0e1634787871d3d03860708d2907520e141e189330d4a003c1c58a0a870b019c0ff83851b6a225a1c2c06703fe225c41b89330d4a1a64007838b116e1d8c56d8ad515be282c7e38ad709da1e7c1c28795165e176c28d8593150d0206535808118b129ae2c3858518ad225e00789330d4a1a7c44b483780ce299453588371b6a1a7c6aa4a6d8f0e166c74f43a980ce0ea2535c8370d3228fe51f85bb0b862a3251fcd570b7e29e2517cb77268e29aa516ca3f145e17045164a3f8b8617145f949f593ea29ec2e08a6c93eb170c2e28d1e893f29bc24f494982164992432c5870b0630323cac763124a22bc3ca810b10ca1064932821b24d631a2499c00f00ce37fa460cc6f0b7e28fa347c79d0d1d22de3628b0e912f0e2c56e4837906e29f42df8d5a906f16ec2e18a909007471c8ac47bf98b6160c633475197d20f0c52d46f9a46e1a9e86186868bd7474c52c449f9a42171453e40e180ce003c6ff869f1c71019e07080670bd6143a033c0e100ce143c1e6849f045208bc7c88f27084e1a0224fc76d001e) (q (ReplayFast.packedGroup 6 0x19c57b89fd225e1b1c3cf879b1de2244410d9069136d0c4e2ea8e56814f029c1188440814f2ffc8438779071a44bc8be8afb15ee086c2c38ef0803716447b440018122176400b86e31e1223c437e86ff003600044a2904909fa4bcc13083630412315a04fc60d0a4e0c4c2f2859122fe252c806809f092a0b142e38eff08f6029c25e8a330f3e1d8c186890b11ce0e3497a8afe861b23bc53c8c4d038a2cd2162c1f102420f3c066d1970b2245fc2f282c5224d029e3068313013e18042c887e90b8e179441985c722fe17944a5862b2362485a04fc495019a1cec52b8a330c1a0c4c30385510f3e1de40338763013e38ac24d8cf511c60e2c9df8dff11f224c45aa8989130a4ae43908bf70f9a13a4277830d07be029a24dc5911e21027e24a80cd0c1a0c4c033809f086e1512066c3130c1a126c0f885d30b2245fc2f291271f3a18ac06691e089370c4c3069087092a019c24d810f0bee26542e093be94af1834189859114ae28aa2a2c73b013e10642a24a57a6460c4a25ec4bd1c5517be3f485110be21e242f78f8d158d28ae2e3917f0bca066441949d1871a2bd22fbd1d50f3e1d8c1c5890917c22f7c5f388d113a917ae8949069225912565d68e7d071a44bc57a8067092a0e3457b860d0626275446688e522fe11ec1674495892a0c4c306809f0832421c25e8067086e15161c593bf0bee28ac2e289e4892b0c4c306809f0832173c84384bd0eda019c2a28495086e17aa259cc1917d912561c58bd7149a2fb48cf9230862712cc1898a6f13a2125404e860d0626295c2bf806707162e740948a399cae481c3e28a38973b2e7420c843713ca2f9a5cec57f0c39295e4f8873b14ae161c8418a7a954f1de44ed4a6f8b0e2e724e8c9d1175a1254306801706261e7c3bc80670ec60274537838d1cfa0444363863713ca4b54484821b06aa0c9c474853315ed29be2bf80670252259c903841913ca44ba4e8cbad092a0c4c4e8838d14b72bdc4fec58715f527468949083225915161dd8fa2892b0c4c24a858709670e3457d44958c1a421c5ce43138c1a1e7c3bc8067092a0c4c7cd8a5b013a29bc2598a471f361dac3bc8067077227c453d879b0662244448b890f115223ac46f902d13fa0d6c2a28107024a0454370853f229a41f44e849fd93e20cc41dc876b046a41c42938183204645344fe923d154d12ce53784950c1a16340948e57240e1f142178443096529be52d809d06263e6c3cf877900ce205c5234a5b86263e6c306879f0ef2019c038908713b70e346344525948e296c65f85bd19a50c4e24a8bad12ce0c4c04e877900ce1d8c3cd8525122126e660b8be4862712545fa860d210e1e7c3bc80670f3624444dc831313b6296e3b188e31092170466149db8d923cb24dcc4951932276a4a2c80d28c602f224ac79f0ef2019c62a89b900de25146778cc50b7a291c24a8b6e928b1de40338945013a296c52889f114ae3bc45ba821b14f604a413c49458ef225124dcc77900ce32ac04e8a5b1956183462a8067225e1de43cd89111de2086c4dc906914dd26e62c689b8995731543bc912f128b019c3cd8911119e2512026c06b009931560338c550ef23c2c2fb899509c24efa62ac60d0ef2019c843809d18aa296e3cf87630f36291c4888a5b1c61315630690870ef2019c2f58a69182b1064655411983e204841e781ab01f604625ffc1f11f0126e61e68763025230544dc454584f2041c09281150a8a453476f450f8c7a143a220c6e7079e0d543ad8335066619dc216844100452ff60948b879612202442c4a7d8dce166c6da84331cb614142ac84db21ae11c24edc64f102d21964328bfd0b0a2ffa444c43500991a3e20c89a68c1b1e7c3bc80670ec61834444868f13b62eb408e838d16060e548948af70d8a170c2c1879b148e244429288e093a3274494f879f14fa3d0c47788e11bbe2e1a601c311202d2d2e080875e94fb336c66b8ddf15ed276e444868f175a0bbc37087e90b3614444b691ff22024e84840817113b51a3e897838d14fa2eb4306877900ce1d8c3478b9d169618dc363879f18060acc28e83b9078e37447a18a42973b0e3457b468f80ce1d8c1e68af716960ace363879f119e0acc787851d04361a3c8348a90969724443cd858307290ace31b879f119e240c787832705652cbe26d847094fb2eb4444877900ce1d8c2cb85cf025215242a7851b0eba10641ab83cd00de2cbc1968a7d225d2cbe8418d3a95ab08a440f4a7d8f3e18dc50c452591520f34118922720d20d541ae8419066a0ccc0838125004615142168a5326f242e465f443d887a2e745848525049122263068bad0ef20e3453e80e104c6019c3cd89111cfa1eea070c1290b3210dc2a588890a4a038253ecc2304c6009c1ca80670f36243c488879f0ec629f403788e307722b545b74a7d8f3e1d8c1e6912f14fa2bda52dc79f11c642e48e449d1941a297c6ef8a5a937318dc3cf88cf12064c2428d92e68c1b18340f885d3175a04841e781ab01f6166c0b341658296408c59741198242174c0f883cf035606c42cd811902ca00e472d85050b5618ba0d3c7b9034d103e1fd840f045226e2306c38d15f60e3471982630f3e1de4033879b1222233c454860d19c2274457b88490d962ebc08c8aaa93a31e7c3bc89d110921b1c89749d1932a33541e78f8506b9) (ReplayFast.packedGroup 6 0x6c5154119835603ac189809f175a06c408c8de114fa0d8c6f041b183561e7c04f8067023215dc0d88ad109de17da0d8cbad1cfa03aa04ac1b7012a39e208ccbad01d60c4c2e98118835703ac189811d175906963628c2081d70c4c5d681a501d6027c8c88537058a16e42c88eff17fe4c8c2f2917f0a4e252c806870e81d7027c18981a5175a464429b809f062606945d691910ede16e403381f102420f3c0d881ab18ce316c3df87770b8241143cd8c53121e0acc8168c7901d61f32159d1a9096a48020d5cbad079e0c4c033857703550abe61c85c5146d069604f8c4106260acc2c88bad070a1e7c04f80670d8e18dc22d89e525aa106410d84bd0ba23bfc267801b055e069419385330ee61aca299c7631ba6291a0d2c35506b21f0c3dc81250ab2069428642af96d6318c1578c5e899f4b5410d89e50ec61b1c3cf891f0c6e0f341aa832718761b8c29987970fd912f6033845b0ec61b1c3cf890b11a60e1404f84bc88b70c4c1598591175a1dbc1c2809f077215142e884cf1dfe2b44552801b0662116c90b83f10f2a312c56981150a52071462145458626027c0338545058a2b422a2c3b90c6e1b1c2c8876f187630e425e841d119a40b44728545154a0cc422d921707e204542278529188641bc9c08c4a8a8b07c42e9812122fa06c410d8077233e35ca159d12f0a8a2eb42bb83850f3e027c03386c7056617de5238c3b0b0630f2159c5770626027c03387630772133c61d8c3d0566160c7d34545813e310404f85f7175a15dc1c283130f3e019c3b185451216234c25e4545877206ac5528c3b242e30f461c81070a3a1fc20d5c1f10ba604848be81ab043603ec4eb8ef0899f2ffc03a8a3a897b30e44ea8c3a870b0c4c0338bad02524fdc3ae8357077218848974313813e0e142a28313097a133c540816590b20cd40b244bd887a2eba189c385013e180418984bd0c0d0c4e2a2809f06261eec306c5bb187d0c4e3008545070a027c0338313025215dc5848bfd11823bc44048d188c0315141c2809f15023c2c2df92f7146d15161c2809f175a151421e86070c020e145d6854506c6027c30686e70f3e019c3b18c3f16ce1b2c48589ef148e30ac0d484190e721dd46258e291886041c31e86f7242e19dc56987951866086c1888eca86c70f341b14545813e1e7c03387630cbe2db42a2890911a244bc787809f16ce087c56946018c021eee04f8c3a8cbf027c61f809f070a2eb430080670cbe30ec1e6858718821b8e3cf86c725aa291c10d873906ba041c714465f987630fc2c387ad1882197c5529069242e086c64b810715ad197e8be8859043608a4117875d0eb635fc18c8395084a113ca1f4601975a12f41c245458c022b42277c6cb16cd0e1604f84ef0a8a16e45858941024632649db83851e1616f49df4545813e15143038067013e197c3cf86e316d2291c2bb87751856027c0338b671896310c37b8ad3063e311c2c98c028dc7027c27785450cbe2eb43cf83cd0462489c1ae8419020e1b8c62c8bf118a11b8e9138419013e019c3cf8c3918761b244f7465f89de027c5d6860d8c1a2b448f68aa48c1b2fd43004607987e161c61d45778eee0e522a2cd2909df027c03384ef16162504843812315b21ddc91189a70afe1064534893289df027c0338607013e019c2bb84ef0c1a1512310c12925aa279410d841925060d643e286208a8b1514620460d8c0e420c5524607987e30e46208b75187513be04f806709dd18060388a3a89df30e42778c408bef1b1c3648c528aef027c0338c3f187231045e58b75187613bc51b83c30a8b30544f244ef987e2dd47198c3a89d326a42dd85c3151d10f6094843c897b04a4263449b9222244c46789ac888304a4710442b8b8e15da207c5270f1210aa1efc65f061b1d0c2a14287879a165c094840e813f027c4ab40cd8b063dda053c51d1435027e04f860d0f3e019c3b18bad0626029c0668287061a4a7c55385910ba20e3457b8aab225234ec77f85c3065a3c141ec86b2861b0334053860d013e2eb4189877900ce006c1c68af713fa1e6c3dd8910850f033404f830d014e18345d683130f3e019c3b183c707be4a7c2208bcf071a44a43ca921720d2376457b85c311c2049408a9023015a4ae4216809309ce0a1a220d29f0f3e1de41c6912915f62bdc470884887bf2eb406680a70c1a027c189879f0ef2019c71a838d22522bec57b8aab11c2313a066c0a7175a183409083cf019a029c04f8bad061a110424d929f07bd126e1168235184e283a186c60d013e2eb425e84e9061a17442c8849b0f7214145e6449b8a0a17c424d430d813e13a42e8860d0b2212f40538bad06261dbc03383311c6a3bfc1c6921720d2049408a821b138644a48978af7061a170c96a44e9814e01bc306809f175a0c4c3cf877900ce276c5d68331078e12f4053806f0c1a027c189877900ce0e341aa821b225244bc57b8afb11c24d5a25ec0a7175a183409083cf097a03360f880cc897b2eb404f80a700de0f7e30683130f3e1de4033807113b5029e306809f175a005c053836384620d6c092811512d210b4649435b84621bac1ad83630eb649621b1c23106b6207c3ad89f2814f019c5d6860d013e005c1b180a70a0a17c41ef849ba77612568c2883087bf1bac7e983f086c7019c306809f175a029c1898779071a)))) (q (q (ReplayFast.packedGroup 6 0x344a2b1c7890bf2149c0698ac70fc615f40e88562852317344d0817d076a1824148913c964b1d743ab8b248897112c49586351b8129ce31a851d14e52f2e3d0879f196d0aae6898d0105563422401c80322b202e48454bb98fca48d2592c7e7164a507a277cb9b177e2e9c2778bba950334045408cdc973f1b5c3688d48973b1094844404195be010441e4b998ede04b48e84b95801e1cc4488879b261a1cd43bb8cac8737147c2c68129073529ee3cd89111152233c778925b1b1a34f424b8d6a94a327c41d68a650cbe1cdc3bb87751276360a10aca7b042a29424c4d13713110f961f28ec288fb11f444048958046123444a439b87364242419d0611065126669f8d8f093235b25c5c0bd03da47ea560ca7b0b062b0214ecea700462f1436087090539275e61589d6969304645234a85950a1cdc39a8775169224ea542c79b255e24444678a84962b1cdc49d4a85962a33ec35c8b4893b31e3c8ec473d89ca379225cd0ad09711cc60078763119e238c39e87a10f3e27643308c9d04363dcc72c449b93e2003c3b1849b261a1e6c39b87350eee24246c18a851a9e23443308f750e61126e4f8800f0ec6244447187a10e6a126c38fc7631222238c3d0800f190a31fc6438b7519010ace38f84e705652dae797847f0bd2171c1f691a11f052cbe59784b890ef04042158e9f06b21fee3aa917b283d149629289108f472c2c4f88daf004e2daa307c9f100361e8c3d087350f4a21dc6e6860f0937321c3cd8487255e126c10d841920ee25e4856801300821fec425460f8c1e160c2c38ca081a717e43c48f57081e1edc0698ac696db1e344498a650ec62db43d088e31222098c6d7879a96db32246468c81190631fc6438e4d19092dae52387750ef2310a251cc8518fe128c5b94b698b92162c7ab4b5d990a16ec6404b398dba386a585cb0b0da21b5467f4b0b97161b345c24b099e961f6c4054ad9865a1dfc3b287b112524b7c43e85db0a363854a164ad799220efc5314aa7850605bc6c249b7936e2e32547cea7037d0aae68782ab17190c3620e830d10212a066848ccd083a32ba53cc5c1056d28967a18cdc9417404429c8f5a87f30ebc1fc83af03a20ed239cc739178e1b345dd49cf944a2e323fdc75b06b1089611287fa8153242c0548a0a928b166c3e287b9139d110e4a29202825b110c0964a6f8c8a1c1494386c094af32c41428bba9457459c83392d6944f44dc2d84a25877a323a507c44f0ae9282e5a489e51b8115de6ba8577193d146606f8518935f26bc4fe8dba90a3192c4288830815f02b4057871694131e745ae48ef91de36ec7288dca81d3113c074444d9aba35e42768d22881b10342268de493fb1b343698d4893e7282417049db8d9a1b4c66549d78f4232424c2c597025226124eac69f16e9212e4259156938716e48178a648ac7158c7c3454b84021b6c89283028a930d5c3ad87570eba1dbc2a4854b0f82188418148798b8e1e9a2dbc8ef16de294443c8a7a83cb16dc26f81e4936f0f1453049af8d9e1b3469c49a99f22282a4cac617134d26262468416930b26bc1ab49778d821c1414e49698662445c428893292771d9449d4957803e17242468e46928b123434249338eb620c488b48f19b8e4b546dd48c18f3a34923dfc5f50045197e3df865e90674b54831936d24b610746b5467b891a19ea323c79b148e244446786468ccb02f47d7845508ed0b3e1678c1f0cc90dee1bd8398906312148ab46478c8e1ae4512469188a2102c68e8690899f35246dd8dc3099e35e23f8c41d1af11efe6aa8ef109d11eee3d08cb28f1b1e3436886cf0d9a2e523c6c78d17721b5c69b478d8da61b545cc47398da21b546dd46e39ffe099480b4319947a08a411783188d272e7c59c8a4e8cbf197c52344058ef22122133c2670af9062674e826b0311099e0a98572818f163c20240319d763b9c7758ea91db63b2476080c7031600c20c7c18f04cd19fe36386c5167d197e5138ef10c8d18862c784070803445c200454ba532152a260c5d50981096612c89768c0f1f743c94601808e417c3af8e5f0c8208ea2fbc5f704ca09ac77045f79daa09ec7f445f18be20da41b28f7c8be33db47f845ef858244822c7c04900960d722bbc285174d155635a851d0ece1e141968f668a8b170c3d083bf1c5114ce6d0882c89df1a4c267c6351c2112f63c88591028e46aa25ac58f09c5116e3c58e9e884f18e465285550cfd0d6e1ad8cd4870b48fc271435b8b06338a189c47f0b8e0c4c2f48f8309be123c46b801f03090c4e1f38f2e858b109c66842b3919e23ac9848eb9059d06c623f870b0e1a07ec73180bc816b10c405a41aba4e612c48aa41a58eea1dcc63941198eea1ddc67240eb8f564bd4652847b23f9027e6a8937f090605ec01140958e62291a049c7770b0a291a00dc09f188a03ac00d86e7062604642c884330a0a15642f880950bca4eec314860b034a024c86580110086061413c8bac834b1b9c2198559175a0f341ad808f022a25a200dc09f0036069404a8bad035603ac03387630f2a39f45688c0d11f21c845b3831115a5025608c831301d62eb45fa82c480370c4c07581190bde006c37085910a2202543c6889f17f20ab49374095a2a625b200dc313003603ac99183cd04620d8c9e6906906ba0d54092809480370c4c08c93230b22) (q (ReplayFast.packedGroup 6 0x1e843b783cd0dbe20ac1db83a7065a04242798df10b66305c141816f074a21f43d88bff1a01042619687a1076e50ec1d38163135e16d4084829f03be0efc5498a8915363934538429f9b86365c22589b283bf242c48488d311561ae431a8ead10220a7a084c9af0f42367c4fc8a971b6236244fd8dbb1a720efc28e84ed1506186487789c9208648ac20d841f03be07842ee81090c760c3c40745b5935e1e841db83a71ade29fc2268d671af2155631a83bf245609c449d436d8ede00241e686df10560f5c04083b71cfa50ec1d38cb515e230dc6518cb1193e32ec3f88635048a147436684f30b96121c6f885b30b6a305c17f926d1ede39d41b68ff281030f5c004876f079a1b7c41580810ede00241e686df10560f5c01387711126002473e943b0f3624448948555225d16ce24385cb0fae16ca310cc531525185e5218c6a810302041c688268aab37dc3ca454b846225aa059c41d0165110e58f8b2b1c162d121ebc3d70eba0cd41998009079a17242218e470c422702200c6170d010f5e004852112ae0bc61eb83cd06aa08a420042a5854a31ac3c08c7a854b1e0c3c28d9080130bc400482a50a96006c2fa88090c1d152e152800906661d6c243884a854b0bc400482a50036152c37e860f066a1d742e48e47025225ba2a5c699054a006c1788a80854b1a644f882f100121bc4152833308862652251c4db08dd0bc6004854b0436128c613801b05e22c12251c4a30a971a64004854b108a0cd4199875b10ee041c2aa487786ba1f0c82d8676908b04b409489a68a970cd4199875b0eae1d743b782010876152a34cc1010011128e11a8009066a0ccc36d83e2853f1474693400990ee0a7c00484a30c1f0e9c6808b05191e33743d0869889471bc400d4009853e21dc4f888450012041ca1d860f09460edc5fb87a11cd62bc45bd821f1961128e14f8877108a002408384a316190a7e43b88450012041c14f86f10aab006c5e58cf7189234246758c8f19ba15546874b1b845a292a14fc10716362ccc14f8bb718be34245c68d1316db343c34d87109667041c58d83b713e22e7c67b8ceb191e33743b392bb0d69223636d888d04ad2c6e00d829f161b224c4f88a65161a098c0ff8a470f4239646404ab9987a2ae436b8b1090ef04a4004484580121fee2cd842b0ff63a7a3a6c42b10ee45ec486941e8a672dc45df8bb50a662e6a388c3110e4223e447d88eb11ba2b0c6ef8c3680130d5c1ac83b90e22002461183a70c1e1bc43a647a3874e1d3600d8bcb19ba317c680869998d22e32307c21b054a128c1db8ba08947183c81287a2854b2db45e7416396422d445898b37168e2d047268b2c8013128c152871109460d641ab87c30f721bc411a822d0f8a00242da8163245a1d3442289f718c50026004801f1495058e8808f8305b2058c42280dd2051128e1ac821b06ae128c34c8b05189a0bc66898b8d1a12323c1788d0e948716046384699907e006a251c71106b2086c1ab8c230d32128c44ccc5914c1128e34c83b9003641b423d90f711262c343ca8a65204a1e6c52389110f4222642518a42961b1e5444ec6d10d9e2df234ccc67160a0ee400d906d08f61a6420c8e8a8d33224c5328795187a2de434c8b0d16362ccc44e8b2896f31e6c52389110f421cfc454853d15cd1c461ab835918f21f143dc87110bd2385a388c9e10f8a1ee42f48c730b362de431387111f0531ce16387c318e62f1263cc35906ae29f463c87b90f8a17a448685af0b6203ec2cd81670c4e507400f871098f341b4639c48b0e122e2a634cc491a1233ac647832d0f0618d4678939298cf209c59b8b2d0b022c822ffcb41165a2bc45898b210a3a1e8415b45b5a31616d42d985ff285d0b6616c8de298c708d411681c3149745345254c5f80362c1262dc01b189234246898ddf1a1d316666e8b8d191e3334689876706221e849024c558b02349a152c7e505491cbe37087e50b36144439791ff0dfa44040b88e3698a716045444c518622091403c8f1e989f20b46664c4d890e41b228cc46f08ea134c28c45338c7214ca622cdc10d2e2d32514ca291d96293a5cfcb9f17361b3c5e342f186220bc261ec6d10d9e2ab2610c5bf0125307e6ae841d1a610fae1f58ec2983345649dd81d1211506c60d887010625305e53083bf191d303637581971b3a3b0c14684f91cc9280650086c71f992a8655085bf1b5505560aa8474980716ec67b40f38f1603ca5ffc6cd1a252e865fe83a70e7227c448588d317412ff63d08c8e97ef0e9c39c89f1121222ac6758cf717e31ad466e4ba19a262e846804b39927618d468448039672200a155c9bb05552eee2e685f90731214e3f292170b8e17a423e8bbb07d2214a5ddc6ff1e552e2e3dc859b128a2e2a52bc683091e24dc05c92430b6128e621b8d2a81531d94054458b8b1628e22a4c58b1c4a1f148ba85488fe332d46518c95196232ec6548e4d193d1ae66c88d6f1a8235ec6d144d79b12359c35a8d9e88971fc46a443ad979634e454b8bbb14ae0b0a01ac3a717960eb448f890b11ca234c26b844b006a1ae46e38d4912fe35e226bcdb71b7636c452b84d681c7166c0714a5794ae36da4c4c98900452f3e6898d011a1233346758cf71c9a33725e6cd911ade16046d14bc58d821c24943468591722f143424a81940a0aaa2bec3a71502) (ReplayFast.packedGroup 6 0xa1c09782a305b60f3c09083550346114422a881f011606ce38681b286db45f400442db80362f3a151c009024217341e7876f0fce07c4592919705b60d52097c081001245f415283cf0ede08a4117812e850f00245fa808083a338cc004412f8b9a1b7c226925c810315240e8812f050e020437b87a28103006c9d88d01139e2f2c7f380810aa90a1e2a481d1025e00241e785cd221a12dc143876f06d90a1e25b82a3063e006c9d889cf1fce095c14383ab07ae2e34687827d04da0a147f043d780363f9c1eb8d0f1a121c44689436d8a8a201c28741d1801204bc29981d10e0204848be89e101da1354035917883a314cc097876f001217341e78bb90a921c042bf831f02420f3c1b6917d272207448bb436da876058c1b684a08a93002409083cf03e22c948d4919728920d52299c303001113863848707017912de1e7833318dd11363eb839886db1e3425b844d0f424e741b644a195de2b9c5758ae913aa2b921d5ccbb196a2dec34d83aa86070f3c3b786db0c7e2b6c92e848d0a5a1f4c1814491969a1a846e344439642359c3508d78883731146db440591d6238c3b387331aea15dc35643d7978e14cc5e143ab997632d43888cb685e326c459f8b3b15d60bc455a43a5967e110c588436d956a2ab455780cd15610bc63ba80670ec60ef44858a4711ce2b0c58e42a5803e0c62040cd13139e0204687412f825e00220e8c03d1dc5034e44e871481030a945c6400980121e2404087e50bf21bc43f18ac703a2034a0ffc01b19b9034e0ea92970ac5020604082f11a2502060ff80090102149c06985cb0922228a040c00903fe020438082f1182e29845828d0f1a02333435085c513ca106420e8cdd06c7147c340408183fe36d4178836314c22f2c0ff8009199a020467b84ed06da337435386f9100e1d9c00e822d171a3914420436d83fe0db400443a386222e321b6c63d1df20ccc35343638e0207fa178c41b03ff07fc68981ff182e0db41e680090ede0bc44018363074634046478b050f4237341d243a396d20eda178c3ab03fe333453085c51a12323c3d08c17001234042be8bab0a3e106434041ff8f2a006c0048dcd03fe1a94040800907562da417887a10e6a31fc6408c8509c2321a178c09d05e20e3455242f187461a943b1890911a20e346208c39187e310c92d84ed05e10eae73e836c83ff020400d836d079a00240ff8ad315fe2bec5718a0d0ef20cb42df87a1077e0eac57a854b15fa1b345d58ead0942291c20c851b0afe0ad21d5c6cf0942492c94183510b150e8e36786cd19890db61b6801b1a260db400d8bb7160a34245b68b8c86db0db468980091b9a0db40408b0507460c7c4f88a05191e342467b8b8d189233343d0869b048a0c44276922b0eca39b44468d0087471b445c6436d8f2a02044f8800907ae2da46e68a6506da1e841d1436d913a10141b6838d187230ec62183ab187d10163b1890911a20e348978b672726310a1ebc08100122aac5b481ff13e20f5c20244a18ef2296c52344058da22b4c57b840515f50db628f876f0c7e2e648d6820106a21522040cc190013002437b85dd182e0202178c271245502062ee836d05e2002404087011402323c5e583a7076e343c66e8d011892128467542b799ba340467b8ccd19d614742c082b681030204a2b800885e3177460b85dd1a2602042ee861906e602042ee836d05e2002404085dd0e0218642e48521079a343c96a821b25f2391c23d8fb68c33259c897461786e6344a2ffcaf119761a8465845dd883600222dac941071a232a2aac3a717962d345708af1165a2c845a084a18c6e0cb42504545900e0ea2226c777116d020600486f71846002420d80811a26317c22686a11a0209dc6da8898889b2edc62f8bcb13e244a45c683110e42289447c441f98ce17fa20dc70100350f5e3d086b686db29b4004430f8eb2243433b42a58c6e1a840efc21f1275042631e812d037d04065988a1718422c9a040c7010013020400d8c49001202040ef81010fca30bc2dc805d18be13cc00d8c1705de042465a8ca3196e32c46548c9f192a14742c0869715b90406040801b1796305c0ef800902020edc14382a5074e0db2152c01b182e0edc143836300364fcc1db8bcb182e0c3c3b38cdc850f0a945e58b4d168e2b845788b2d16422d4431c832d0a3a1d9c4c3410180120f3408087fb06ad077e00481df0b9230ba0efc08103be00241438967160a44bc60b8bcb074a0bc650285f510120bc21d2c76506db2804187c8e311b6316a143c28700110a7e12b939128b1077e040801a82131e8415283a7065a44bc0848cdd03be0c3c20e86d3179a18d434b829f14310c3e62a8d3083bf1e84152832d021233740ef869715360d846c841df8f42077c66e429f8a3a0e520efcccd083a1b4c15b8a130a3a3642084cb47165a2c846338a7316250206378876f00120f3436f882b07ae39f41d3943b01020a941b68109053e077c30b8c6083bf1dbc1e686df105641d43668c670f420edc19681df09e637c42d98c17050605bc8dd41df865a41d436687a1076e0c3c0ef83bf0c410c3e83a86cd0f420edc6b78a7f089a155214fc9431acd04261b687a101020a943b78009079a1b7c41583d7076e39f4a1d83a7021231dc6308c6b18f6290463e851d0c6a0efc36685451276410c083891c8213))) (q (ReplayFast.packedGroup 6 0xc1c031870703de11d20dfc009006a458c1e687c507720cbc07991f9248604a40b2943b255a1e2c3b7857f02be054c89f822707da4e2428d81bf048e444442384f925ae11cc20c829d076e28fc274903d1aa90a764d88b950555091e8b183cd063e0ee4083943b0f1a516c53282a9048e126c38f81f7261a38a45d1424789de133a0dfcb6b1fb226320b2c03500120cbc3c5876f02ca428c11a913f027e408c8a6852d0ebd05960048163a3f205563fe88c481db09341b6403580121e2c197876f23be0e0c01a812502a60544076943b02c605941148a2b02a90596004878b065e0e0c0a8815302520dfc1f6835f06820c7c9438ee308b6319c1714163a87600243c5832f070605440a9812906fe0fb41af916311161f141e6831f01c6319c7ef90171ffe3bb4065824681db00243c5832f070600d40a88153024a04a41bf83ed23be0d7c3b783411cfa0c7c3a680ed045a4a1c7718c6702c6059403382e282c71b6c14e40ed806a0494004878b23be19a201ac009065e03cc3c591df030a0dfc1f683830ede47e49d28357043606fc16d831b01da058c01a911125ae02f4148c06d052100d6a1d89f10436444c0fb8a65006a098c5284163936250ec18f857f02b23b8c0b28a1515da2a1417840ed80121e2c197837f01e6477c0c291f9274a0d5c0df82db06360c7c1f692871b0a1e3453280ed007a3b8c633816281db0b6c00491f9037e4e944f0878b065e0dfc07991df030a0d5c18d83ed250e36140768a650f1a1f0c0ce831f27aa083427086c100da1464771857f02c7126c0b1431b87da2dac7ec8b8a85b7002419791f90f16477c3b7822d046a0b568a6913c837f00249d291f90f160cbc0df81610cda269a15bc04b24350a965e38c4f17690a4627c847684cf0c447ea4249951e1a120ffc76f21d904be42d8a28813f1b844b64081813244643184009813e1e240048331078e1dbc04085270bf2485c133916707e1020604f878900120cc41e3876f025e0ed4293818301021804834412f813e1e240048331078e1dbc8349217008e08244e993610ebe180431f8acc813f002419883c70ede027c1aa941902fa17344d083b520e62b1489e9137144e3e644aa87db0d7e375c1488a9e813f0024198876f03fe04bc114822f226e09242e584f3013e3d9400f87a70fb6367204fc1ff0492027c004812f072213cc375822f045244dc1f583310ede0a941f487d509f23f4c0e842a59b3a1094606424983fe092400483eb054a0c6c8a242a583fe002412486e50fca0fac37f8c048493002490b8391013e092409784a103fe08bc114913706621dbc16d81151ec9092600481ff025e08bc114913718ba086c04f801b07220cc41e3876f0fce17a441585c709e621e42d782cb05aa008c24483af08723d1c2bf9191054a485c0af8ee283ff027c00d839100120f1c3b789b7127a0adc2e58249229e04bc10d83a5076e44bc1ca9217020e0eac687879f25aa07fc350907513910e962e583eb0fce17a41d283e903f646a432d8626874b46d40cb4249856e0e440048331078e41a4208852102c24d841d787d50fbe513474684ad0252092215bc391013e006c4db8009094236541d28d0f0f3e0ada1d2c3eb078e1dbc41588530dd90a965a68b1316822c8459688bf092d027e1c8800906620f1c3b7809f052a47ac36f83af03062c2413c822f089909e60208278813f0e4400483c70ede027c58482a5032d027e1c884550db2128404f83a50e022f3a1d2c701001204bc62e839108aa1b64250831f0d86086c1f583a51dc601b4270409f88aa1b6418f8009025e444c62e8701013e002422a83910db21c04250812f18ba0c7c361821b242e0e94771815b02be10aa1d2ca11074a44a4897839515ee23842c188828943420c004445580120e4409788430ace11360048331078e1dbca328ea7075e1b042d687010c0d0e460048331078e1dbc0978231046a11348388183204611542e586e7090610b41c887c688ab0024198812f046a0f1c118844d20e2060c58d844d003604bc118823501361dbc0048331045a143c62e831f013d11360978009078e1dbc198890d0c7e1d7c2268081022a12aa226c7dd075d0f5e1d18d1287572d343cf8b21165a319c4e4436d822a04940114303969a2aec98c8b20854b279c00442a38d42112a143d1611e1d07be03680bc836711dc0ad862e813f027c582412fa0d2002204fca61199a34246898c4918a22e32040d217001304bc3588081025e373400d80090bf234b447a84830a4e1e2461a85cd0ede506c1b6905f1d0e027c1178165863e3b8c582412f8012020461a812f02420594152926718ca08a4117812b00450596004812f010217340b281ef02420f3c42c91770346023422a81b283df04bc6da808082cb002404083cf025e0d54090812b222e02340358888825f00240408c35025e0244990812124ce3194114822f0046120c5ce412f80120484097808102ca2e1c3d141658012059404041d1a0be45aa097c08100121dbc1e7880b1be221441818a3d26c2215c2c789788103020400488f5025e252c2c99380825f002404085f91a5a149c3c483cf024239842e6876f06da417c5dd826103de1382040c0090b9a1dbc0408c2f03a20a1c152812f05460b6c3c383ab045208bc89b802309621144a1a43ab801217340408c2f03a2) (q (ReplayFast.packedGroup 6 0x462c11342918ec61dcc78641ed83da0e3c55c42498dd23c1a0f6c1ed16c21b5c5fd41ff8832346a0fbc599228d07b636786d116ad076e3d08af283a3121c2e584651bca139405c8f8281fb14ac07e404595be011441e40fd8f1203f48d641c983da07d437941c582da05a40e4814c8363121c6f280af09b23e5a0c4ca4511c5060e956824d05cd04c673e8131079e458c0c182010035060e098842915b5058e1278e2d238a45240a190ba82bb1fa4554413182c641a400a896b0035005600a80f3000a27c4359879d02ba44bc1c686a3026230ec61c8f51055e2d9c20e8f2882bb0014359912f026228447a893550ee61e744f887631e1904c694187c51cad04b69c6806681e74e3400d401581e604c400a8c23000a03141d38d951ee22ef465e86931e190056079812d1b2a04c45de8005002a1d6c193839519ba14740ae8cdd0ece44a40628cbd0d263d0c82189311b0d05763618672825b00543ad875d025a19dc3e081290a9904c607980051a2d03ce09880f3000a108c3b18015064e27c40ae9129225e0e5471586b3025e1e742c18361185505767a8912e826300543ae840081e7005419a83330036416c1004015a35e001400a8359020e516c098815d0d26365465e83f3018a060c1d38f7101e62ef44718909125224c445585db225e0e541aa87cf0f721f140c481b119ba14742a18389183d06c67b883a7063e00a47e890110896307c32e859b194e48aa0c4ca23080e102472340f39546352c5e480f300f23c620c1c005018a0fcca2d8bf9063e00a47988ccd225201e45c6415d82620d6400a8e2b000a041c00d81590d661e7437789f10ec61e3448488ab072a499409741598db63c1a098c12906b103ce6de8bc9043e2d4a00ac359000a1e4c07980150c1e041c002839514ea38ac35988bd025f2bdc1c68c3a809328bc2af8a11093e07144fa4015800a1e4c1ac876f271a1c3c37093cd05aa0054024830f06aa1f1452b40f38ede04c412440ed9646087c5d440a983da3aac0eb8e00800b0024849800480530f5c582400580121e2c00283c707ce34cc834921717824e7c0c18207024a0904956400580521bdc00480ed000900d655586cb1601001601486f7001200a437f87e5065e1e2c3b78005274a0f340948115024a0d5411892a904520e0c515815302a213cc1524005801200a437f832f01e61e2c37e800525520dfc01a80bd03b601b471b4035801200a401a800510861e2c19786ff25520e0c0ae837f01e606140b089e10ede1bf496b87e502a605640ab81b103a2146c05481db08e502a619783570f8615fc4f0821b13e210640258467088a257418590db269611ec054800f083624f41db8bcb059e0c0c4798189025d02a605483b7160a062454b8a7f11362a720d8c6f1005105763c585e90de23a7c18981571c110016004878b0ede0cbc01486fd25ae1bfc079800502ba4c440d8806d0a2a11c20d8c0090f1605743b780290dfe095401086fd065e03cc98891f9000a00d409492d70522288a0aec0090f160cbc3b7802923f2001437e92d70706054423a800923f21e2c197838302a21dbc0148005006a04a437e840b1446141c71b40a993e21c4c037802716910016004878b005247e419780f30ede1bf496b86ff02a6057c1c193110a2a11cc0048029006a1e2c3b7832f0dfa4b5c8fc8107025203cc92191630f8a05742bf815f02a60e0c37f8255044e146c98885150de200141d387c313e21f9420c895d26924d2c23d80a9001e106c49e83b71796475c16740a993e206c449e83b7179602a47148d66836327c4037802717290016002847282bb1bf42f486f11d3e235c0ae8e08806b002401480350f161bfc95481b083df08d458d41b1846a477c58d41098eee2d6201ac0290dfe00d400491f9022a1ff43c5832f0ede1bc4828914d043244f201ad3cd04a900a600480350052482c22b87e120fd00a601a800903ee00a4080d3a5045208bc031c115048100a60fb802900660404899804b0212018c23a410982020024197878b006a00a438089b103ee278412791331bea1f143e1804b008603cc421818502120e9c12889f10362086c2bf81ff0a3606fc53281ef001e107c5e58443075a0a8c54141ef80121e2c0fb8101006a1c04084857f13e2086c155410183ee00a40048035049e0cbc3b782350a1d00a60fb802900120cbc079878b006a1c041bf83ed02120c7c0d8821b02023b8c38581ee820326c44f88a1515da319c58280670cbe2c54080402980120cbc01a802903ed0aae4d882ab1796101447888f90e420e8c58242ab93621cc4488879b0e6e1cd43bb893b19c507fe3e287c30ede1d7c0ff85b10c1217f44c780bc821304a40b08109134d0a965248474853b19fc59e41f7806a00248fc87fd022a07dc123c24f048344dc22441f78012458c1e691f9022a1ff43c5832f06fe07dc19784b10892086489b41f78e0209020dfc4f90985059686b90cb256900d6004803501db1e2c3b7832f028e149c1134035806a257c01a8009065e03cc3c5876f23f2490c0df81650bea444407692d705224c420b2c009006a06fc22d9163079a0c7c0b291f902520e9c3e283b9065e03cc921943b255a1e2c3b7878d28b62994154829d0c1207dc3af890b0a361fcc12386bd05490a763b78165001247e43c5832f0252292401a81bf01e6) (ReplayFast.packedGroup 6 0x2418683858eda14845e98abc861b1b4c004800f185615fc3b9876300ca1e7448488d1123e173c29886351426496c20c85470a361fb41a18384858f1b4c004800f1c5630ac3e4879d0ec60c0c9a08147016601944518457095213dc9ed82dc855f1e743698763121222ac059874681af0cdc41e91b912fa035c2e390970bce122c2ad40158eda14841638b4a801300242f58bac801300d43b180090d462eb41c690691be630e41578c33002a1e84492890b079a22bc469835d2506041c186812e80132bd45d6906900121acc9aa879d22521b4c2e28290870b4e645f0436f8c6a234446e900b24b50d8631b88db11ba233c47588fb09264c221a8c2231099062620e8188869f166c3324183830608e202fc23100bd0d1e00287b285cf19346ee42e38b120e12158c01315a90aae19783a884931e9472c40578fd2015a0f6c6490555067e325883080f7148c03d40f98efa067a07bc0f701f107ae3be8e40832b18f4725418386a2223a0bac6c71afd05661e483f0825b170c1a7408381063d7c7a5411fa78a333208dc3390329035e06b8e88808b0c449024041808a01044d341138eda147c3c881471d2238bc113844f216d03ce289806d20f1022e245819880af14442e38d64806b00d4124804d806a493401a8bf901e604c4096805703da01347da879f0116470c087926b1e0e10643e092150225022e0798035026201347da879f17f207b402b878f025a49ac0458419102e044a045cbf903e2117a02bc03524d600d45fc804d146604c439d80f3025a1064715934100ae0c0c0c44057828e10a421d82e7006d01360ac8035809a00d402b811b0ce9015e21b804d809a022c07981310ed60c0c3c881471d050136045803501e6346c02b86e907a2131402681790ea6477c8a640578262022c1008d1b05c600d4079812d26823ed43cf8057021e047c16a877500c9047e0798131025a022c68d820105c64d047da803500ae047c12e81f102e9047e0879303185624442e088eb0306332a02bcfb505c60cdc1e58a6704ba1dcc98183471222243c02b88eb205a17048378cc6811700d4045938d08761ba464c914d0ce5022e20c8035026204b49c68f3f0116205c038871302274d044f791bc81174e34045813101e612d4181408b811600d42e9938d030e04b40f8859b02261f9c82081ea82274e34158870e81174e3407980350796299c08f85d30876106409681f10b36044c82d914d0116176ca11836102321e6c48888a912aa37b44ce851b020e0f542a0892d19bd0d862cd81f11e7a4ad42f6824d00da4c42158c43b271a00d49d793cd0eb61d4c15842d58a4a1e6a158c76b19320b520f5c63108d224bc7ef900f1e820ac483d418398fe2df45618cc682eb3cbc8d483ed231d047e1e585d3015607ac0ba90d90359022e0f885d321f618aa026c08b023e01320bcc1830141044e1e5833702f2044c09f903302090d1e487902d122223ac4c1906f112d0c4e2f3848b1d190c3e2c68a38806b12ec01a41b7884e019657f838f17d1015e5238c2b0f3e344201ac0f3026204b401a938d00ae01940db830305c604641878fa51c560c4c1c8430f85c6046471583c917820a0c189839119361d447cf84b285c33ed43cf81f31f4a291a0ffcd9317d907ce3c583c907ce22445e041b782624e3403282e300ae046471580f3025a0c0c0d2c79b1222243c475902d034a1a2a032c13100ae04649c68e2b006a03cc096876b1f6a0c0c3cf806503e63e9452386c9278901960988057025a07fc187405781e6271401a938d026238ac079812d0ec6015c7d28cb900ca0b8c471868b0afe1e5c1b04065802e1ba43b593cd1cf20c6c17081b700c9015e0989341025a04c40798035271a0cdc18d80570f2e15fc1b783468747114c940436f871e3ed45068af517120d821a3c12d026203cc01a938d066e0c6c02b85870afe0d1a1b0c93106c10d1e2718be485c718b436786c51991015e19b8e2b00ae1a2c3b18447261a2444487902d23de0f541718f011a1a42e4665405799361d442598bd91f3e015c47f41898ec60624488879b0e6a498218dd3cd272906264548188861f0c0c18741f38fca0f2469983470b3e07ca0d2c3b903490b8600b80a10f22390c1b781d521a24304170406580ca13120d2c7ad19362f647d284f10ea100d69c681310e7604b418d803514660694532811904c60e46523879b0f3e24445f588a914ba43d454641a5a71a069418980f2806b0c6c0d2938d02621cec096872f14ca046401a83910606291a1c8c79f1f690c6e0d289c501e500d60988b5f071e00d20d2d38d02621cec0798763063629941c88a33074615fc0d288c1123e40b4131813106c10e8e0968131271a0c6c1c88a3314ca1cec3454391863629949c680f3026204b49d78d1b279a10641c88bdd06061cec3cd891111520e8c523873f0a7a35da1d1cb9116be4cbc7018a5487231d6c9ca431b82620c6c18180f3271a12d21b0c25d1e764f9c2ed8ea086374e3418d8a330b3604c439d80f3025a1d8c25a8bdd0f3624440248e9911c50c6e8a9809e861f38ac178430b871e2d52181d3410b064d32178d341269a0974804932e82371d6408d944085cf051c22b8e93272d0b8e22386c50d9e4a446a342db9b7e488c30e840711710b3e508838f14590aae19c8e2c854b2a541c788ca8547))))) (q (q (q (ReplayFast.packedGroup 6 0xa7614e838f140510369bc8a91117a2b5a205c2630dd6086c007934d237a4d043bb81750a3a16ec3cd8fb5122222a420583d10122286a205c00f07ae21340418fa48203003c1c281010813047c8de8b75268110160be91ea88031ebc3d587a505a90ace36682b287ff050c28543f7909a496c3a843f187ee13da1f4c5c119a50b5613182d48493291c426834d04910f5e01386cd07ae2fb20fac02704c61e6c48c88c9122222a446789131f4a291c4d683910f4210641f48bdb0bea413c0fa852f00450fae1f3939e87d30d346418c850d6a32021ebca5f19d2252466d43c38eca24ec48488330c6a22ac24c43ad8ba607c489543ab8bb202344a840878dba41648ab808700b10ea62428022874b0014381428f81220f4436e85d918ca26d44b19267035a0a3c1498c7501ea0c8c967931f09850e8e24386dd22d23a343eb87ea86f70dec11dc3cb04750dee36e85d907960dec4c982e686f705f42d94379a112121418c43638b9a34b41cc4361890a1094325923a868f0e1c2848654864b2424600893a86271144206430d904e0e3c43242e7890e255211dc5d9090e25640be857b1ec1077e01090fe814b1e841dd88e280cf194403380a50d6600145d640ed8daa077a052c0ed0ca2029400d8bad20d2485c4f381250106211c11d42e384ca2732158ca350b86301a052c0ed0036121c0528dbf1d1a15fc2ed88f6814b006c15887730f3a03b48948795025e44b42e186cd148e160c1ca92210a4e029496591e8856303b42fa801b05c62eb489483cd09e61104044812f072a170c45e810705620d741178f2685c7006c07686ef0b961e744f89129022e0b8c1c68d3b24aa2bfc57d82e715550b8e076801b022e44a417185bf187d0b8e5b386d5003627c4377879d0eca242c46982e285cf16fc36a8ad885c7310c5b3939315a50b6e3b286d5044640ea044c4870b961b74293884f23d2074c39484bf01121bca03fc47b00fd0b5e83b89790a1242a214ac6eb0b96121c405874f0b5e46640e986f50de613f416b41f5811e10d44bc4083890e119434687590105045e2438fba81db194413c80ed00cf1a7c0fa806681db045c5d680050012086c00d91290b6a0b6c1dc80ed225a0cc48dc829505bb0c241fc42db800a1acc3b9879d0da6291c8319025083210741b1812e822f045c13cc9d11871045e00d81170d3e07d653a86ef0f29045e00d86d3175a00143b78009043607d408b8229079a08bc89486b31e4e26142e2879d003e04bc20e80cd20c60e54896833100be02542e3837a81db03b489441f5975a017408bcbad23221b4c5d680050012086c09791290d6638ac20e879d20c603b6568838d11c1025600f85288083496c76988cc801300d40048cc5012a00d4004804120d204e204ac0350012010407680951d9e44bc089c0051a06003c6158e6706b503b607680410dae002401a8f631709044623d82830d8103b601a8009225d035e3ce87ba812b010404a8009006a399c8974095806a00247678041000a340c3ce8773012a006c0338cfd0d92035c52383b922c5035e0db8110812b01040048035012a04e413c8b6e812b00d40048041000a340c3ce8cd514b23b3c897916323f2003c1e68107036e2e1408886d70129010601a8009002b3eb45f34009801203b41dc801522c6423a00ac0ed077200248b1800901da3e9419b873b0f5e1eb41dc800f01ae044c3bb80cd1eb2010464d8637002a26e42c28a690f361084488891911d6232408b8bd917820a0c357847b07fe49ec7464117921e40b448888eb0b0a177c3e789bf07fe0f5419290bc802b003c0668f59022e00545ec4117801e03347ac876d0e763e942e78a4d0966165464d87770f5a0d8430e8419070a4c245348751119a40b421340cd8eee0332089cbe30786295206bc0ed0012003c06b89b916ea044c7ac40d781da3e9439d800901ae12d2076c009022e399c7158117001203b473391f9020e001400781f5058f330466788bd197d07d608b82c7001106263c8920b0d12051c2c9830527b63fba08bd3c501db045c04e81170012003c0fa800522c6399c1e682c704c61b4c0c48c2b01da2132163d1630f8a41a4002920b0d120c14105d0c927b649120fac1170da6002400782c703ea4d348de87770b0a305471d41f58da6098c0fa818904150b1e08b8009001e46f45ba93410227206c08941f597ca2dd45f041178012045c0fa85c51c56165c22d8a6283eb002408b81f5002a399c12e40158f1600520fac11700121b4c00781f5000a06dc66f8145031107d6369800f04ba4d0420e818913ca0c0c7da86bb03ea11fc27042af8b36116a08bc009022e399c7158009022e47e415787fd022a06dc0079163079a41a4197829b0f1e41440f68240855f045c0049163079a1f0c83491f9065e1dbc3e487fd022a0abc32281ab02c6008c2098976855f002408b81b7001e458c1e6829b8f3a1b4c3b1890911a20abc5bf8af72726335a0dbd20b068e0c143444127883a150a08bc7730012003c14d82dd0eda148417193f70b2e045c09382db0c3a0cdc20c81ab1f6a4d345349309119a40b446c81b685370024163833705ba148418993f7118e049c5478abd05360b9c126837917160eba16ec009058e0cdc369800f1c5630ac18191ef07aa248435d85db03ea0e8c16e42c7858e171460e42c7858e) (q (ReplayFast.packedGroup 6 0x404560814525aa1e7449d863509f61bbc14d8cc681cf38ac004821b1ea21d940738ac1028a1e74831866b0232160c20e8cc08233294c5bf8cbf25264812080c76f1de221341dc89ab14ed039e004821b0ca216dc426408f806e003c04740cd9d5e13d446684e7205a373c121408fa69a047c066934080f70004007807b2126038c1318f51001229943cd821b109a0854488407b801e1022024c5cf03e2048c0dd8b76806f308c01b80010ca208e2000c07b00020f348b18229274a011c197876f022a472c04780b50091038e00284cc816b17442cd8505084a039c05a40d58dd6067c1648a6a809303540078001274a0f348b18229011e472c08a909301c601ec10d8047020e0cbc3b7859b01ce01740028bdd0ca24dd453d8145009213ea073c78f09621a42024cf0f119a23943ce865126ea001402483c3081a43749428d5e81ab00049d28115079a458c0238ea7239601ec197876f0b36035402e86df00024e9408a83cd22c6011c753800523960c4c03d848d0b36379439e84ff0365038e03d8001079a458c11493a5008e26a206ac78f0d21029e3948c5680f700049d2811521260f348b18229008e00148e5808f00f6172c89b87bf09060f9491785ae811f0454023832f0ede17cc45d407b80f600041e693a5022a458c1148047065e1dbc4ec800f000200141e6916304364e94094808f0ee6041c45d82631de21fd4546408f99be33e45ba8cce80f700041e691cb000a4e9408a909322c608a4023832f0ede3a9c6e2807b0f6e44dc1cc848d06ea40c41d9868280f700049d283cd0ede04a484989c3101600049d28129022a0f348b180471d4e472c197876f1b8a098c00290930436041c007848d08ca103406a884c800301ec90c800080f7029c03d808e814f023c00086f704ba4d340078d9b2379023e053934d0eee0004007859b01c61bac2e88505011e485412e879d01ce0c0c9a0879b0a3a244448781f5119e22cc0808fb5056640ac9844101801e166c74b87770f1e1914146875f1b4e0e042ed81430c160e1a073c43101ce11e4127809c81c74d34000800f023e03341c29340814f003c9a68777237a16143cd890f116624444548001014e038c20593410256319482a86b481c717542cc909d2492146c21f824f1cba478c9eb40a7801e00042048101006f38cc0044001800212f4000803700f71b942cd838903d20572003c2d9000d00de9a68001006e07c42e983d10b3601ec0488505014306b489385ab06e101ee007811f019a38cc9a04037a69a0464000800f0ca2166c05386eb0ba21414047803706064d043cd851d1222233c45482af056601ec7ef80b508320bc42a080a1069a0ac205ac4a3105d01ee11e8209108d00de04786eb0b3610c403d803701c602d412692a902f1029e2cd934d001e194408f800913b6033410d81df2682173c17280e7216e081c053825d0f3a038c20c8065080612cc645906281c7256c1fd8d0709a9029e3c580e307da0dfa050ca690dd64e3c510863303a2341204ec2b51a0e153a01bc5cf01cd0006007809d002e000484391bd08124d0437580910b0e00dc0ce825d2606286c28d8091030e0a9c2c9850720f6513c2308946806f0004007809d210e102432880a10b2600da050c6eb002e0a3c4da80a102f20c0410b4001813a1944053800102e9028600b91ef23120ce4050419d8dd621c437f86fd0fca13f45454001a37a443c9a085870176051c00b800f0b261aec000803703ba187c6c5825d0ee618542ed93e70aa6433c4ba897d102505d604e80a7221e194437580170b261aec01b861f1b16246c0bc82e92312072c82540a7801e194420480090b1a00da04ec00f013a1b9405383d102ea06fc2044175814e02748de934d0b0a003c08c879b121e22cc8168bf304ba1f3c2ef83d51b4e2d6a053c09d237a4d342c2800f02321e6c487902d014e05d43a4825c82eb003c8de934d0b0a046405d81f30de23e940f640a7801e46f49a6858502321e6c48888cf1e66047c15280090da6086c1fb409da37a4d342c28119001e0274375819d07a20244053812324ce319410d817507463ed20cec00f023246f49a68585013a1e6c48888a9119e1d940d2819d268202ec1eb921f0d6a0fdc1a68659134608140418bd6834b003c3cd8911119e194414e8fb50c6e268c2df82e1034906760078119237a4d342c2819d01390a4e8ef8022833b166421884c7213a01ec709849d0eaa1d7426a829300da05440ce9157070212a4237871d07de433204ec79b1222233c2048e330012086c04e42c7812225e204ec09d13b60fda0a2c00502890ace12e879d0f36245c3f993411eee047c48887650ca20a747da863705663bc448184b306860ac4345428d87aa23fa0fac7650eba0c9c3ad90b7120611442128637082e12147da408f811e10d487240d58da60b1a01bc14703be1d2c01b90b72146085a000c593028e005c372800110e21bfc37e86bb017a203406a806d05d205a48c9937a83db3ed43638390837f0244053c30d269a46f49a08777014e1e6a095c78f03da208c05d830d001e4d348de93410eee1e6c48888a9265e1064095825d0bbe23da095c3c90dd62f041f3812b0b960a346ce808f037d07b605d830d001e4d348de93411f4a1ddc3cd891111520f5c9ab81f5072207b419c820f1db102ee50a838f0175) (ReplayFast.packedGroup 6 0x29842df8ec7059200045308ec704ba1e7401791bd033a064c01b82970da6047c02c808913bd016664781bf19b900de000819d005e064c5308ec704ba46f401b86d3023e02243b6852100b100de2df879d056100be0008bef033a039c0178805033a00bc0008b8d181e00dc0f1c6f11f6900de00081e3191d00be8de80e700022e34607925704ba00bc01b80a1066e1e7436a8f45127624c410589df23de0f546c3420b956e1f3a017c25d237a039c0008b8d181e082c7da87a90b7600bc4ef9087014100be78788cd10e640b431b86d50f9e323c142886713160f7401782bc841709740ce800124ae00dc050879d00022e3436a8c0f127618d43778d08806f09748de80e700022e346079257210e048c4ef85df05721df42eb879d0daa1d947a28037011e24a445a84190afe0f546d3944083c70a1414340e780022e346079257237a067453085bf25aa3ed407386f104b9039e8de8a610b7e1b543ce80e7006e08f414b41bf86560a3a02cc05928421bbc3ad8753054506760008bef051a00040ce81e3056602840df8349066e0f440be91eb076a08ec7da41bf866e0e5c0008d130d9a0a941108f4525aa24c47da81bf237209741ea879d04150ace8de876d210e175c09189df056a0acc2de8973023d0ad60008d1307a20d245828f8f237a09743f5877d0bbe39bc2408fb48567000468986cd0eca3e3c15a41e3833a0a3400082bb014245bc68986cd0566078c96a8fb5191e1e8449d86350e0234220f1c22103c61e8457842b3a2de344c65e81e325aa41947da841919ba1074163811e83c745bc68986cd0436088459082b303c6319420e811e857738cc0ce42b98b7a4bdc08f42b38eca2c8457883bb014a1ec40f188f910d6106420e8b130e4a376c933419d851a00048de8d131d8e29842df82b305760ae412e819d05933ed4162c19325a90ae63668ec70f3a0ae215dc0011a261b345fe80011d8e0ae60c98296856746f40008a610b7e344c3668ec7051a1d9415982b5070a07ca15ac3c9237a09743f5879d1b32238c08f88f910590ace0008a611d8e2ff42df86cd054a0884158c075047a418a152c00116090a7614e85bf1546085c54d429d9b5a085c6d1429b966e16fc50e4297876e014403a4295966e16ec590428f8b0204b2146c0010ca208e41338c31159e2d8c188821f063e3f5a133c0010493194411c8c0f063e00a47eb423d820e1a3a111c6d30445039e1e086d501cd08ee1418286844710740f142178d9a1a843bd836f11f61c8413882e2842b1dec3be8b288417361c49d41db8f3a076a020c7ad077201049348286840b15dc6af8d7483eb0cec9f541ed9d1e4212050cc0319b9024628281f1012202820f1c76520c624241a688d111560f7a0efc3c106962ed45d889a51791074e3ce93c88113005c044829483971ca41b841bf991e067468741b38f0206ca0ddc34b0d6a33aa0d9c5df141106ae15c8577083a35147658c94834b306c6fc8c08833f1e2c1f5419d866e0f9c8dc41798baa12e42604059a3d20ff4a10837503a60162084c79d1a2d03ae0758d088203381483140e78f3a01ea047c223006e2d9403a407b844601d63b28324806f1b5414b40098daa0f041a840018ca2000400480370d12304c3e2800524160c141e3820a801300dc25e8651000200dc0049341001e46f42c385bb00ea1cec03d810901b101d63288001006e00249a091bd0b76161c047800f00f6036436a884d021e3e2c03a40d986162aaa047c651000200dc004800f097a1022004d10f210e0e6c3c890af001100de0809093006e0004328808f01ce036415d81171615036601b8101011e039c07190930002003c3b280d9028a2b043ce850502ea067448588d302f2160c5c0946125c2339c20c907682f314145bf946102f233620cec1750a0a15fc162858316fe05e466c9461119e23e48d2909519b505e65bf821f022e41dc66d841906224d920bacaf70b062be206cc0050002003c3cd8911119e06740ba800f0f362444467800101b2170c50f832925c247d452e40d9801e1e6c48888cf000219445bf939306524b8466b8cd9083219144bc907702f2036485491f8833b2bdc59a8a0d160e1e747a1417992f2215c1fe412b835612c40b140e781c6424c19780050002003c131879b1222243c454902d116604ac3d586d516fe2e0c5c08b8f0d6a177c28e80e7020e18542ae835903ba04d48b8412b801e1e6c48888cf000204ac013817582ea3bc4333884d08320ee453b82d7212105d63b2821b043e41a45b98205143d04ae0028b35142a291c4268c2b0f42086c8348af28203023c01b8001001e4d3418193410eee04040958175001e00049a0877702561e6c48888cf0ca208e403d8b55157e3bc4333925b1f6a106403286dd0ab2166c377832104ce2fb2095c79b1222233c1c7857915561b5499b87450a760922080d34d0eee003c04783030f3624444549341000246f42dd86b5025604040bac6d516a904060078001011e0c0c9a091bd0b764d343bb879b122222a435a812b265e1064467803700f63bc4080884d1f6a1e3c39d810f0dba208c1a3412b871e0d341a58aab02131b544264101a4b6225c0f1884c80eb08ec03a40e7801e1f3c2ef83d5140e0422047cf33006d01ee3288868806f0004007803700f6023c8498e2b0012086c7a880e301ce))) (q (ReplayFast.packedGroup 6 0x1ee43fe832f000a010c1bf83830c22053c0a9810d0c61010e75387c3255a48e4360824d09162e2a020c007000a1dbc02193a5079a458c11782290082274c8e5814724161a2445d845912a642fc90640499e06345a020c00700860f348b18229045e4e94031808f000e010c1e6916304364e940838005065e000484991cb02520edc02480591a1e4b5468480411a2d016632591be80930edc10d8cbd182e012436985f51999010e003909300fe010c3b780010ca2028c3c780b90436210c4f080cd00b20f1c90b8e5f182637d472e9073160a05442d187271dc5016600083b7136e001c00287650ca232f43778059171a24f43d88c8f10b6438c76540cd8ca2010c03f80a301721e3c0b040b98002001c84989b7000a1d9432890691cce1bbc65e8059171a0edc49e8b050f62323c13e8277026d028e03f808f80022c1434b8d088107323c7658d0e80ff001c0028651011e278403f920b0d1222ec103803318260db41e3809080ff023c10d8001000e424c4db804300fe0edc96a808300b3000402c4083800e424c000808f00fe0edc10d89b7000a020c90b8107171a1b540848048810726dc1db808280ff086c8498005065e1944841812906ae1f1403f8075856e01d203fc9bb197a26dc03f408f800e00148348189000e424c0008e67076e47e4083800520d232f44db8043160a2e3436a821f00924b5402c4083997a01fe5c686d5167101663778d0e8087016402140758f1e4424047837e8087001c849800700864e941e69163045e08a40318007000a000468b8d13160a085c6844043800e00143f5832f0ede000432889b7005201d410d89e1108601fc3c7804306a6011c0948c1326c20edc1bf91c525aa075472f8083076a168c68786510e7226dc7a288f9205e1c8422588ee81074b5485083871a1d010e328807500fe001c002832f242e010c047803d01060246128837727b1023e8998083a38a075443d4043800e0cbc90b80010ca200a418f807500fe1e3c8a8837f231644cc05180431e6a3d7480290151f520e740c68a4e80ff194403a821b063e00040148739136e001c0028e8116720a6c14e8aa080eb001c002832f0ede41a48fc807500f704543fe812b048101d600391630f8600040028075063e01ec9569389060a084c14440758002001c002906923f20c7c0148c8f00ea028c03dcf4d160901d680a9005073a3ea492180b701721c5a024c765127624243a18635115635bc5e6853e805f1b7c246873d06c5001e01782af00022fbc0178001000e4c8c6898373000200bc00393231a261b3412e879d00924ee466e8075023e170420e8223019a0d241a58d090cce482446a89df115e1474093407587a2166c2e98090809300040179323049100de0d38048800f00bc01b859b000e1fa4372838903d22aa2003c00700b3000430b4007805e166c01b800114c23b1c12e879d00b233742e18223023e174437580751a261fa400390b080eb170c085879d00021b340c9807480b300dc000825d005e016468987e90dca31b416c891480b300bc2e7859b00022984763879d0d9a3ccc08f85c500b201d45b2906480b300040c940378002298401786510472303c5c680590b3600dc8d28d43023e01e4582827d04da0a0478b8f1315323a8a01bcb8d0daa2984763825d0f3a00dc36a825d0f3a173c762808f0b8a047a02cc0011a260dcc133403799ba042c2e1807a805f00bc0008bee805f00bc0008037160a000435086971a261bdc6844037805e000402c807f04ba1e748de8037005e00043b2865113be040446688a7054a0884350869721be34243778fb50d8e24ac20c897b014233740dd891e80ff00bc0008059000245bc12e879d237a00dc01789df0efa01fc0418d13191e0cac71980a119ba14742c08a79023e141c4a384191506194c4834083805e1a84152407f84ba277c3be800122de1e7401b802f0eca303c5c686d50c2e0a9434b827d191e342419586ef1f6a18dc765828510aa0b6c46888e90142048c88f4037805e000402c803704ba1e740008a61237a16fc763802f0eca277c03f82a50d421a5c6898d0901063ed4363890911560e140288bf080ff177c3be85bf0eca2e3436a8a08806f00bc000803700b30a9434b92191a1100de000802f14c246f44ef819300b22c1434b83851a1100be0008bef005e0674000803701ce01fc5f98f09023e4ec48b78c8f19ba1e8411140e78dee07ca03fc19d006e1bc47da91bd000229842df8ec7058900de01791bd033a000412e879d006e0f440738fb501d60cdc0d788e50202277c2e6817d076a01fc42741af8d8e1d944668f0f261208841a48419123e25ec14a4101a05a082a075d1bd000245bc7da86370d8e19445828c8f04424b5433088670b7a02844668107023e1db481688e5035e14844f680eb17a64f52073c037005e039c19b840481cf00dc12e879d005e0674000916f01ce421c044811f2762088c66e40e793be00048b7803704ba00bc0ce8b050442039c369811f0a0e121c1b840e7800246f42ef877d0eca039c0508a0881cf46f4017819d1c92039c2de811f090e072a073c79d020100de0ce802f237a00047638a610b7e00dc1648083866e00045308ec704ba1bbc8dc80e71e7a4e54851801301062b7a073d1b907aa16fc3b289df1d1e177c49486d30106047a01bd1bd0002) (q (ReplayFast.packedGroup 6 0x298439d81dd0086024e0038a7d0145023e00380a30ed6024c3c88591028e375472193af01461dac0038093028e1e4472180b50b22097418f80291a26035404792b502ce00ec84681328127001c051825d0f3a29845c680990f6a1fa418f80290126139c3128a7d1a86047c03c8dfb094e26049024093971a344c36880930139026600380a30132027c05cc6e10ed602961c48aa8813f09743ce8a61171a1cec18f80291a261b4404f84e714fa047c88c80790b8a37ec05c409f971a344c368809d80520c7c12e8e8f14c21cec53e811f00f217142cd862f1a86176c6fd8a088133001c05180930a22028c00380930dc2027c8ff90808127097418f80291a2629f4047cb8d0da207743ce8a610e76010e04c811f00f217146fd8925240a20d40cd834d17dd001e0008007001e46f400a80d9009a4d343bb85850f36244445480430a0202740669341023e100499786d708320b5474588168087001c0008015009a46f404793410b7603640ff86d1237a4d342c2800f0eee1e6c48888a900020054021932f083202940758093021e039c40b40eb800200543d08b0f17ae039e36d820101ce067a052c585001e1ddc3cd891111521d8c1c78949014a28347c78ae2811f001c041c0011a520052021c0d903fe1b448de934d0b0a003c00080150fd609740218c2a809b164c06a8dd50099001e00080071a02164c6ea80831a9a2fe418d4083800e000468080b513222e3406a811f0dae020c2c9814724ae46f40148d1309da103c04780b881cf4bfc4af40d5886636d4373876b0f22051c2c98e431baa19da003c001237a495c5c68d010106001c6a685011322337404e811f0dae03345f78925115e1b844ef8581068a393c3c08bb31a1103363ce879f03c6097204ec76b0a0e36d421993171bce052c8ce87590ea6453474382cc810746f44dd85bb241e3372003cb8d1a260c7c0149257237a02744c88cdd000e047c0418bef09da1b440008d0113be16040e9825d1f1e033473f8e7b1796119c74540cd89da1b4405cc90b0fe61c8a041cd13237a33745c686d124ae29845f789df021614742c08e29160a1d0410e812c800f33744c88b8d1a261b4401480011a0246f41af8db50866001c05c8bef000234045c6925713be16047c780cd17961ec44e4885b069a020a066c6e70c7e08042438bc4817310cc66e8b8d1a261b4418f8029237a2fbc530925713be042c28e85811c521e7c70f82d71f69001e5c68d130da246f4003825c813b2e3418f80290002340421b920f0b3201fc530811f1a8601e46fd8dfd184a481203fc599241e10dc3738f25098e17546da82e5220605e404e91b7165d001e4c8800700fe2d8c6188c11072630a460481a50622177c436869b0366269428e87d1103a070469a407f8f3a01fc48f902d01721d246cb40b98f3a242c3f980b91762364434d909481731e744718e8f0bbe0cf2003cacf00fe2cb45a38007159d010e3b58042816b0c3c2c68dd481470004680408f8ed632f45c983370c7e4c2a03fc3c103be2e9a031c6d10d36018a03dc6d100c74acc84a4043821e1cec40b86db1e9d01062ef861324a23292003c7690365000600380050ca2010400081b70ec222ea000c007008600049d28115024a01268e5802104810006021878f0082001c19780010ca2012403187e900f6424460991c506fe053c0a986fb0a0625c203dc38900c7194403180051086278484989b70f1e0cbc3b78029063e01ec8488c131bea47141bf820902a2050c0a98e5f00fe444c3768aa901e61f64476866480ff47140a98143029e1e3c1bf887b041241cc47685a903f618a203dc651127a00145c9821b21260cbc3b78765078e01ec8c88d95123e242c47288d30352081403f84910bfe25fc7658b9a80ff194449e8765121606a483192d503562f0a03dc7c50f721f0c32888430f1e166c4a2850d0a0a41343138f9720a6169c21a905c80c71bbc328832f0c8a424c18f806306a604946099361238a0ff40a1911301e60e1a031c32f242e0d5c3e18a6f09161c145c54049800e010c19780050ede41a403d91f88087001c020806300ba000400380050082010c031808f17264e940948115045e472c1e6821b21260cbc3b786512876280405a807f182e343c78788cd205a2394024408fa74a04a48e5821b2126001406a8059197a305c02e807f8ca250ec4fe807e80c7010c0039093008200143b780010ca227840318353024a04a41b6820d011e1c3c4148651088a171c288859b0fd2028c8af86268147166c855408f843626ac4db8651287600a418f87391d0201fc2e886dd036101fe6ca9063127618d49b34063800e0014020832f06ae018c1c4870e80c7001c020807f065e0d5c3e2806280ff000400380052126010c90b832f06ae257c35587c30ca2210ca1d8029063e2c147ae8ee321ae00f479a93d526c23a9c0fc8289200a0c2405b9015030a06f47d440438082001c002916320d247e43e280430e1e01fc05b808f2162053c4a6408f849a48e203fc7c50f721c6427284d908f9010e00391f9022a458c3e2906921260104021875500fe19ec723848b06da0a645c5407f800e01fc3fe91f9022a3a9c8b187c3065e1b0410c84db224a262203fc0070ffa47e408a8ea722c61f143e18041000a4ab491c824d0512018e0e490b0808747e408a91630f8a) (ReplayFast.packedGroup 6 0x49d2921701ae04e46aa8d01001e35c45858018802b001c9d2832f06b2485c00883570f8a01d2008c0072126001c0088039046a005404c8115163502660038011000a026436d870e8133001c0088039002a08d4116808f822a0f8a021c313131100e600a800702aa004200ac007000a004400a832f242e0d641ab89f1043608b411a8039008602641c4808f0ec6003c0718e2b0136034c04e81450cd61e7408c8583170229540228cc0813b275c523409b81c6076c55c8175148d023e10d808e8133005453e408f971a32f40148ccd19ba01de3b3920514c100e60038005007201dc1978359242e059c0b4861f0066217a01cc0070022001419783570f860d641169217013e00e43a9807700ff38743384077800e004419780390ea60d6411683570f8604fc82d86708073001c008832f06ae1f0c1ac8235045a023c21492108033038c5234015879a08c48b14011800e00140088039002a4e94083805d00a1005601c8007000a000400c81070146003c00a406f9682003c03b405180023554680800f1a06338c45e8cd4803300040038b8516de00e40088005242e035c00c8d01001e038c1ad8a5919aa170c523806f0dae045c6624039800e001419790831cce04a41ab87b90f8a00642cb895f27ee4f8c8a480a910f500660008d01001e33bc6818d9b19c500460038005000250ec00893a5020e04a4051801594b2340c671805119a90046003943b000a000418f803900320044083812500ee44cc771815f0131004600c821b00022e1418f943b000a485c06b801500fe166c00880998dc6020e1ad8d0080232c9c5a08b190b06035ca1d8a1716862d0458c8b3f042a170c008407f8002001490b80d7002a00644f091330066012c2cd84d4802b0e9c5b780052876355400a80e304c62c2c523401980022e1418f943b000a458c8fc87fd0f72041c00c80771e9a4ab4154809b2196143203bcb27142e2d0c5a08b1900a3170c45e4041a2c61f0c8fc8005065e1dbc0a980770706089c25492ad051100668fc810700022dbc0028d5500322c2c08940399846001a00ccd9f1b6236f426b8d89172e229a00acd9f1b6236f46c48739036500463688646800f00040038011002a166c00c81f100721ba43c792ff1e0e18f41568315169d00e600080150032001c020843b085242dc91b8098803300442cd800700020054028803900310146374878f25fe3c1c31e923708760ab45a7813f01ee05a200cc0110b36116c0038001002a014400c804080a300440038001002a1ba43b587e90149006603f811f0002005421b823f0b82278c28e843b085242dc20c825d0176001c05c80510792006491b905b016a04fc70e837d020e0f5479085428033001c4f180bb00fe047c12e84190002005421b80b900a20f2421d86e910320064115905b067e1c3a00cc01913e50146367823f0b8214744c8879d1f4a426448488ab00a2150a03fc001002a001c219804080ef1d4c7214015802a340201cd2370dd200e433c86710466020a01cc43b085200e482d4011800e01dc374876b00221e3c31e923700fd004600380770dd2004491b804102360266442905a80831ba4480867880330bdc17440118022486400880770082001c6a692372729004603b8041237a001c37489e30a0235343278019047e04fc0ca9331275e00443c786f7055a0e04066825c802301dc0208501003208fc04c89e3000e1ba4327813f032a4cc420c932f114e40b400f8011246e46f4047878b04ba177c0f683d524720df2020c00700ee48dc00380770dd21dac020878f0c7a01fe4588f068083001c03b86e90082046c9ca4041800e01dc03f8019237a02e404c8040803346f4186801919d5010602092390dd219c4320809c819b0f5407c4041817610a421d8433011e047c3c586cf09da097493e804119d501fe03b80070dd201fc21b93e103ed02ee0328d08817307fc68940b5a55a4e241d7409f8c3e055c12a885e811f42dc04740838ed61d643208082813b1ba433886790ea608cc149409981760eda047c023027e477c9c4838081071e4485b88ad004500e60a48039082a095203fc75913323e4203bc001002a028a026c4a907e100e63c881f4806f03fc3af4007800200dc003804d0029001e0038039264600dc03b8007007201fc12e847f0dfe1bf405e85171cc501fe06c93c50dae01fa01cc037269a1ddc0008015001e001c2cd8077278a020c2e9920f03e24d0418185c10a3a4adc3cd8107121e05b40b388b3007204d416993dd0ab9020e01b8077000e166c06c81ff0da201fc22d825c80ff1cec007808306060b3c6154077800e166c01b8001002a003c2828a7d00fe449c1d683030bb61f9c47b825c8087173c2cb824b1f2210bc2a34037800e0abc00384bd0086028c3b58007264607c492b8b8d04ba00a4689879d0da2023c01b811f132233742e088e3121623e40d480990f1e117c10d87f7233a0afc03b809d03e2174c1d682430f720b4c0d685a91cbd026612e879d2646238c47c8d130132176c121809d89ce1c8a04cc79d11c624c43e5408f800e028c282859b1b6a396c21984a28087001c1578007011e482400380a30086024e3f480b88087023c3c78007014609743ce8a61171a0c7c01480430126047c03c859b08be350c10d8dfb2409010e5c68d130da200a418f825d0f3a)))) (q (q (ReplayFast.packedGroup 6 0x26489480331dce00ac87882f900260074010821119260f349a49101210201c479c402b8056401c0fe9013267e08940d04033975e45f4028803105fe01fc0cb90e100664cfc04d8253015a2aac1e682df0516253c1ae409b8026008464983cd155500ce87882f901ba004c010831d079a324a018c2ff00a22ebc03f81970066429487882f90132004c00e8021042209d464983cd2692440418e80e5210201c406e803081332ebc0288fdb01320314098912e813345f47ed80670189025e033912e8067025c04c803304ee09c480b403380663f5413e8fde81333b8413e8eec812f09ec13a8281202e42947ef407f87e6429c83440118c721b2c142832d002101b600086a6802f005c03686750cf21d6c3e18355010501b600b843b085201b43e18c93010501b6235843b08c2005c3398f6b2299005e0368017007a2c6c041406d812e10a403f8017828201b4230846b05e600cc3b586870cda19bc04c80fd272e1d5c00b873d0e1d005e0a0801f003a16ac2ce85e503861fac1b687c7002e467204cc06d08c219bc00f801d007a05049cb80831e4e2b6c1b687b905b23872036c01f003a00f47458593028201b404b93310eb63afc82b809902ce0db4041409988c61b84295801f003a056c6f181050f6e188c2d589f70542450a04bc06f00661a1c745870e8117248c067885c810f408c0994071a2ca41a40c24027804e02641af801b0141009e01380970dba01c437883a50132021c1c580a080e3025c04d82a7004e01c404c809716ba022c56440998002026204dc0970142026c2dd809d800204ba04dd3a90dd6009c1e885b90002028400d8f0b06f2163c1d280b10632008400f80a680e30dec03840998c1a30ea04bd28f07d2330a045c77f0f5e0f643e6893110ea511c5538904810f2f842dd8be480eb0004897400b8662002a025c5df226a1d22012c8251df90066118813080230f644e5400780ea001c00886e11f964c6c26f848f0dde000437a8019175e1b843399331009648b43db890d114a408c2d887930bf615942b580bd00da11da00cc001000e00443708fcb263619cc99885ab1e3a28c4025914b003234b40bf8495175d0066370867320462eba008c025003216ac3708fcb002234b403fd0230105004601280110462020a008c0250032004488086e11f96021c8c5924300fd021e74593a1091d01fe33686e105fa420403f4011810e009400c85a50b561b847e587a70302408c9bd8199011618fc17e817121020044370807e802305b40008010812300045d64087a6365042041c001175d009698d93ae80331b84041867301064cc43b580250f721f1400c85b10eaa1d74486852f04e645245d740838dc23f2c3ac863f126e0792039c26d05023b42012c6e11f96137c24786ef255600945a78231101a04f46e440258e561b847e5944d0ed61c9c2d0925d05fa4cc4025831d2102440406e8025003a46744528c2724ee0db49f24025a04603bc0788001029a164c0b640198b56169c2ce84af0dc2001c8ff8e3f263601d40129331080e012c00c82d1114a0d4c811831d27ca15bc1ba4019800e1b8498d85ab0b4e16742578e3f23fe0064168910080334cc402582d109ba009400380750ed618140b882370032158423b4025800e1b843f4922d23fe4c6c33985c7004a378c89540258dc21dac0ae82d10b8e4204440400780021b844cb863f271a3a2c203804b000e2ebc48688a4800f145437089970c7e5044745846708d211749c6804b09a601cc03a8755010e1bbc041801d045a08ac37980970e521bd4396802501de001c2d2818107a638fa003c755004a0ec40489139000e43847798a0c81071174377846722b61bd4101813d0121001e0038082812315d43c94087840e1bbc12b407380e614543794069819201a2039ce8b039a075c0394083a4be020c13f826f1fc9020e76e82691da101d637884a480df0004028c005175d013653a82791eee04ba024c79d052101067f6826b1dc900e62e586dd03a206c201bc3cb0b9a1b7424382e712b215ec3a787590c36021a00cc56b0ad2417a00ac56d01f500462c980fa801f02dc055832280170fe417d8196800f063c0e34001800248640074001801e001c000869d1176190c3544001801e1e44003876f00021a7445d920b0d12051c107824d213641a4002804d27b6002c83f4001801e1e44003800121261a7445d86890042083c8fc91cb063e0104a1d8b8502ca0aa2007c0110f1e005431e8007065e1dbc0078bf905d6227a00ac0070022003c84980050ede00540838125025201441c485110b3620a430185c702b642c200ac0070022003c002878f065e1dbc90b8359274a210c00a825104e600cc04891510286080c0ec40158f1e0062007c007000a005400780110f1e001c197876f176600e41b69167006e4ca201cc63d065e08b48348162806f1e3c31e832f0ede093c403913c802b001c0028007065e0d5c3e1800f06b208b490b80110c7a1e3c3b792ff08520ab482d89e9012200da007c007000a001c0078115024a00440248007001e04a4083909300220cbc000831f00de01442cd8039238a054400a4039800e04540088125048d003e0038005000e0cbc90b80110f1e003c00cd1c506fe050c43d4015810617da007c00721260054007832f06ae0d64008825100660ffc4a2834e801f) (q (ReplayFast.packedGroup 6 0xc7a026c2cb26c101061e28086806f4bf446d88df11d624d4837402f82f63a9c0bb8021070e00ba004c009001b00140484009812200dc000804f0ee6019c004876f079e47cc8be8859013a0fcc3ae8757066a01342bf80730f32161c0608c85001a017c49890850bb62a1c2b9829f089e031c18c8e8700822aca02fc00100ce2164193917d0436006c46788750cce1eb436186d3073e0e84034828302de3adc0458932809b023402a8037013a009c0278773001a013402f80650d9a5172026c00100ce216400d86510db21bbc026850706c20eac88b408d806e000404e8027009e006c328851d001a14f44578919260629d43778064801b0004033885906660cd400d8419083a01a436e800d0a0e0e92032c6a30d3e2c0a004c009006f0004719806680130004032805f0d3e002403380270daa0a9c328804f0f3a1dcc01b8a47011a0f3c8f9885922fa048418f809d07e603040c1821b26ae2284505408da37a212411f403780be1a7c00d8067054e0f041de808d021e30b441b8b75006e2f7a032c01b00ce0a9c3778065077a0244046d1f31a7628ea032c009009e1e7403380270daa194449f893100ca47cc8be8a7504361e74013884d127603046c340658012013c3ce8027237a08fc03285871c79002604b8095000a00040468067013208fc84389e3013616149e285bd0011026e0008067000a025404b808d01324bdc11f40998b76161c0044097800a000400d80970e02019204bc005011a00040338095012e4f145ba8e33047d025e0008067000a4bdc013823f0eea02340008067003602542c3879b1222468c04b408d800a1a5434f80650dee02e2006c5d90dba0034261808d0751025e002803717ad025600291bc81171edc3dc8ac4810f18d434b80ec80c71e74031407d87a21202039c001204901c6000809680d3000413c405f80021e5202ac001072901460009128806f00dc1bd404f80021aca025c0012465011e3b280b280230ef4008403b8bc624c432b9406806b01cc774826b1fe500ce1618111009d00c621492fe805b1dbc041401d824245f41e781f10ba609848bb401580023122007c96b0069000e090803100a2005400790e1000600cc7734003806200740288015001e43847f88055005a404c17680cb00063ef45698b0712ca28342f8836b0252462c57b8fab0b8606d403487f90ffe2004443883b0fde079c18b85e109d64ff2016c00f0062007401d814f005900ee0308031003a014400a800f21c23fc41a08fbd007644a40b5918b1e7100ee86d8bd11fb60a9c12c8b168007032c176814f22f63df40018faa806700c400e8151005b17c4569400f8062007400785f7005a00cc0a785f102423124033912f05fa0064840402d803a00c4007802d002a014409081dd0bee071c01d8ed504ea3f1486d816b1e46462c0c58fa08077097c1b2826b18663b249448edb073a3aec8c5816a801f00c400e800f1fe209b480f400f82b6003c0238fbe801f00ec02f8121022a00c400e81510be20054619826d04ee3f149448fe3073a3e840c2800f220208a462488950035011e018801d02a217c401d805f024228dc0388047018607840688c3f11fa3d0428289fe808f0054018801d02a217c4619805118960f741ed803b025230ec0908537022a267c4cd81070682011c0258f92808f13240238f9280e3054400e807d01a201c47c9407d80fa4082038c015006200740a885f11866014462583dd07b600ec0948c3b024214dc08a899f1336041c1a0804700e2012a03ec46311f9012e018801d0be230ec29b80511896041c1a0804b0726019c47b88bd225e176c1ca8131141e021a025c86d10de207441c813b0096079a038c4cb11ee312202fc01d00e1011e4308887117a21b41c940339f6609ac760402d9fe209ac77340158062065c8349217270e011c07a80150bde0b04a328b1b063d0056018801d002a404c7f4836515a600c400a9013003a3fa417a8365242e041c1988397068201442fb803302b605447dc8f79189606e41f0887f21062164410886f187614dc09d88bd0725005690b8397068200c400e805100be026400a85f70066099406d815101be3ecc2f88ffb102a312c4cf899b10fe01f443784cb11ee0e4a00ac0bf0156485c834804700624e1c07a81970412008c198801d1ac201444b08ad312ca0d942f88151029e43a484188591daa3ecc2a889d3012a022c00a85ab0ade3fdc7fc8927005a3fd2045cffd013e15c47fb80af09a21c6c045409980a20074018805f017e02ac90b9069008e4e1c07a81970412008c1988d611fe209948a08b071efa0544874908310b23b9c4e9809515fe026c04f85710132406c33e88fe813f459c2b9409b8aa200542d5856f20364074493802d2031017e02f8265242e41a40238031270e03d40cb820900460cc400e8d6100a22c1c56983650be2073c874809515fe2c1400d8f550de61e5202fd21720d2011c018938701ea065c104802304360a0c198801d1ce239cc04c885900363ffc081912900be519413e842d15560b0c13c4099960a31242fb81510be100c600e80511a2a0fcc0419069001600c4038c6e3006709f41368fe88063020c02883f306620f1c16e805107e6020c90b811518be12ac4f3400b878e096c005402b85f64daa00ed0c700a200c417f8baf00fe065c870923322fa) (ReplayFast.packedGroup 5 0xc476b8015071a0004001802382a2485c1f980c51fe5000e00280311dae00541c68001004a3dbc1f983c70662485c83490731816049408a815f0006008c9d680e92002155c67540378b262e9422b8f6b096100c600b8015071a09f413b801100962fbc68980050d421a6c68b80751a121e74070806b1cfa36d41558cdd171a333442c8076802f005c01a806f1dc63af40088015071a012c000831f17de11b406240179dc63af400a838d009600040058bee8023020c002876f002200541c68001002e1fa401b8cdd00620f1c198921720d2171c3e388c3024a02c402689dc806f0e244c24031802a0e340418005002e166c3f48031000203141f993230022171c02e90b103ba469400a838d1a022e3410f80550a3a14c45308001199a020420e89eb00f23c640838f3713c2210c01f81c48063015c00bc011002a0e3468087650106001468b877f0f3a1dbc0008cf71846337400b83cf024245f442c91f31fd6086c1938335018a00c4684829f048a18d434b8f53006e33ac2c98ff10a7214d433140378a3a177c2f140318eae1d7400081a308ae114402a8e8710c5005e0418015071a33dc611802719ba001468b877f002234040008a61002e323c90b906918ba041c0928115006234242588ba500aa14742ef85812306493a018c331078e29840028d170f3a1a5c0208b8d02b2016468786c7006d005e0418015071a33dc611802719ba001468b877f0f3a004468083d9077e005c67585930a4e00c468486970082011c5c68ccd0b96022468786c715b100c63b286ef150e343c2ed8190802f0f6419687650efe14742ef87cf0b0200ec0f5400b800a0fcc68a800a802300541c6804b17de0bbc00a838d171a001468b86e1002e3c1c9c690691a12343c0088c8e802f00541c68005000208b4018805b272201141b6921707e6031400b803480b708b4036403180aa00541c68030808b007c0f74031845a08d45c680051a2e1e740498cf70a02309c0f78cdd10b2007c3b3911b14c23c9c6f4913b1999005603280150062011400080050262086c37080190ec6013c00d8b67184e1e7431f8e8b10b2379c20c8a37006601a2022c031002a00040388c4126460022018c01500ca00c40028001003601c4620812122fa002400e85d30f7a07c418c822f010a00ba018c045002a1d8c032800500020064039804f0036311c0288b6700d21b6c02d91f315b600c404e8a3b188617040314073802a01940228131046a0064000801b00a225a442c4045802a1d8c03280050002061c027801b188e01c43ce800f0d4a006410d8b6715a20114034843d0a6e01ea032c04b000202445ea405f879a))) (q (ReplayFast.packedGroup 4 0x4c00080090036019c00587e707a2024442c812100220d72009c00100ce00240488651003900462e981f1010a1ef411783cf002200bc88b400b805a002a008c02d1185002e2e9807c800f0fcc00392e48007002c008830700050046041800300024d7ca2c82528017000400180830ede002c3ae87572581002e00080032186020c000800305fe01bc03f8197002a0e341038359018a000c103801301060f34037800100fe002c0088015071a00a4565401381060f341e7806f0002000c03f800b05fe00541c690d702a22e340298367138e002c000800305fe400c1388fc88017020c00180110002429487880130042017c649400380220054001826d04ca0d940058017063e405200bc011000609b412f801506ca002c00b836904ca00040118ee31ef60544012919d000a485c1f94025800609b4132801506d2008c7bd801104be0d9400580171dc600f4122838d000205cc01b8d0880470044005831e802f3d344458fdd05f60fd2005c01500060d9412f826d0022002c7a6888b00563f72005c083002a000c1b4826504da000400283cd002e002c7f58ee302a23dea00bc01500060d94132826d002200d480a82fd26d5000e0018061002d000e0418031002a00040028003004624e40124023800a00c476b8015071a00040114003800a) (q (ReplayFast.packedGroup 3 0x16008800b0002002403a8003000a013c59a8051000e024c581811d013a170c009921721c200543688048802b002c0018aaa8027002403a80010036003c11682350db6023a003c0010036002403a800f045a08d4002863f0db6001c6d981150852292c0214007800a002c000801b001201d4007863f242e004c6f380068027001400080110036002403a863f002636d401c40138002002403a801b001e08d4116800b0022485c002800321c2004c00f8f270f8a394c013804f166a2ae40244013845a08d4002863f0db6292c82d804320450046000801b001201d400786db012208d4685400b801201d400c80828013) (ReplayFast.packedGroup 1 0x18b05000200243b1807500361b6c31f800f04360044002883f1d1601a40068419009e1e7400a80331379)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39034 : (runProg 6 (evenMask 217) (s39034,get4 s39034 0) p39034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h96 h100 h109 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39034 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z7630 u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z821 1),Z4710,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1672 1),Z5376,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2444,Z6070,Z2444,Z2444⟩⟩,⟨⟨Z285,Z3610,Z285,Z285⟩,⟨(R u28 Z990 28),Z5020,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u109 Z1899 109),(R (R Z5511 u32 32) u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2635 u55 55),(R Z6527 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u65 Z430 65),Z3833,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2062 100),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u119 Z2862 119),Z6919,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u109 Z641 109),Z4251,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1390 u92 92),(R (R Z5238 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z5799,Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z7268,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3425,(R Z7828 u116 116),(R u65 Z33 65)⟩,⟨Z879,Z4927,Z879,Z879⟩,⟨Z1731,Z5405,Z1731,Z1731⟩,⟨Z2489,Z6134,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z308 7),Z3679,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1073 u69 69),(R Z5054 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1945,Z5552,Z1945,Z1945⟩,⟨Z2679,Z6716,Z2679,Z2679⟩⟩,⟨⟨(R u76 Z478 76),Z3874,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1231 u84 84),(R (R Z5155 u84 84) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5714,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z2900 u55 55) u64 64),Z6965,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4371 u32 32) u96 96),Z683,Z683⟩,⟨Z1470,Z5271,Z1470,Z1470⟩,⟨(R u109 Z2326 109),Z5842,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7328,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z916 u84 84),(R Z4964 u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1757,(R (R Z5437 u32 32) u96 96),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6262,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3755,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R Z5077 u84 84),Z1103,Z1103⟩,⟨Z1975,(R (R Z5599 u32 32) u96 96),Z1975,Z1975⟩,⟨(R Z2770 u125 125),Z6789,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z523 76),Z3947,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1288,(R (R Z5181 u84 84) u124 124),Z1288,Z1288⟩,⟨Z2160,(R Z5745 u124 124),Z2160,Z2160⟩,⟨(R u57 Z2944 57),(R Z7032 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1518 62),Z5307,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2365 62),(R Z5864 u124 124),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3207 126),Z7490,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨Z141,Z3550,Z141,Z141⟩,⟨Z973,(R (R (R Z4989 u32 32) u96 96) u124 124),Z973,Z973⟩,⟨(R u100 Z1848 100),(R Z5471 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2582,Z6379,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z368 71),Z3793,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1124,(R (R Z5100 u84 84) u124 124),Z1124,Z1124⟩,⟨(R u71 Z2021 71),(R (R Z5618 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2809 126),Z6835,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1342 28),Z5205,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2216,Z5774,Z2216,Z2216⟩,⟨Z2965,Z7184,Z2965,Z2965⟩⟩,⟨⟨Z773,Z4586,Z773,Z773⟩,⟨(R Z1574 u32 32),(R (R Z5342 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2409,Z5998,Z2409,Z2409⟩,⟨(R u119 Z3257 119),Z7567,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3376,Z7673,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4722 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5380 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2455,Z6086,Z2455,Z2455⟩⟩,⟨⟨Z289,Z3635,Z289,Z289⟩,⟨Z1046,(R Z5027 u124 124),Z1046,Z1046⟩,⟨(R u109 Z1908 109),(R (R Z5516 u32 32) u96 96),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u119 Z2656 119),(R Z6622 u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z447,Z3840,Z447,Z447⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5138 u84 84),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u100 Z2069 100),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u119 Z2866 119),Z6933,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨Z653,(R (R Z4263 u32 32) u96 96),Z653,Z653⟩,⟨(R u28 Z1396 28),(R (R Z5243 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2269,(R Z5805 u124 124),Z2269,Z2269⟩,⟨(R u121 Z3056 121),Z7275,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3441,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R Z4935 u124 124),Z895,Z895⟩,⟨(R u100 Z1741 100),(R Z5410 u124 124),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2502,Z6150,Z2502,Z2502⟩⟩,⟨⟨(R u71 Z319 71),Z3708,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5059 u84 84),Z1077,Z1077⟩,⟨Z1951,(R Z5570 u124 124),Z1951,Z1951⟩,⟨(R Z2691 u36 36),Z6727,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u76 Z482 76),Z3878,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1239 57),(R Z5160 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5732,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u119 Z2912 119),Z6976,(R u119 Z2912 119),(R u119 Z2912 119)⟩⟩,⟨⟨Z700,(R (R Z4431 u32 32) u96 96),Z700,Z700⟩,⟨Z1485,Z5276,Z1485,Z1485⟩,⟨(R u109 Z2334 109),Z5849,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u62 Z3189 62),(R Z7351 u116 116),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,Z4973,Z940,Z940⟩,⟨(R Z1787 u36 36),(R (R (R Z5441 u32 32) u96 96) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2548 121),Z6318,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3762,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z5083 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R (R Z5604 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),Z6802,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z535,(R (R Z4070 u32 32) u96 96),Z535,Z535⟩,⟨(R u28 Z1299 28),(R Z5186 u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2185,(R Z5750 u124 124),Z2185,Z2185⟩,⟨(R u57 Z2948 57),Z7069,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4539,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1535 126),(R Z5312 u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5871 u124 124),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3211,Z7503,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3569,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z977,Z5006,Z977,Z977⟩,⟨(R u100 Z1857 100),Z5476,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2592,(R Z6394 u116 116),Z2592,Z2592⟩⟩,⟨⟨Z387,Z3801,Z387,Z387⟩,⟨Z1128,(R Z5108 u84 84),Z1128,Z1128⟩,⟨Z2033,(R (R Z5622 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u126 Z2816 126),(R Z6854 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4154 u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1349 28),Z5211,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,Z5778,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7203,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z785 76),Z4650,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1594,(R (R Z5347 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u109 Z2430 109),Z6018,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R u126 Z3304 126),Z7584,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,Z7697,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4911 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R Z5388 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z6102,Z2472,Z2472⟩⟩,⟨⟨Z293,Z3647,Z293,Z293⟩,⟨Z1054,Z5039,Z1054,Z1054⟩,⟨Z1924,(R (R Z5520 u32 32) u96 96),Z1924,Z1924⟩,⟨(R Z2663 u116 116),Z6678,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z464 u12 12),Z3859,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1195,(R Z5145 u84 84),Z1195,Z1195⟩,⟨(R u100 Z2073 100),(R (R Z5649 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u119 Z2873 119),Z6942,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z664,Z4290,Z664,Z664⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5258,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u76 Z2275 76),(R Z5809 u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3060 121),(R Z7281 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z4945,Z908,Z908⟩,⟨(R u100 Z1749 100),(R Z5415 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2506,Z6159,Z2506,Z2506⟩⟩,⟨⟨(R u71 Z327 71),Z3715,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z5064 u84 84),Z1082,Z1082⟩,⟨Z1960,(R Z5575 u124 124),Z1960,Z1960⟩,⟨(R Z2743 u55 55),Z6735,(R Z2743 u55 55),(R Z2743 u55 55)⟩⟩,⟨⟨Z486,Z3882,Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5172 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R Z5736 u124 124),Z2136,Z2136⟩,⟨(R u57 Z2933 57),Z6983,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z704,(R (R Z4443 u32 32) u96 96),Z704,Z704⟩,⟨(R Z1496 u125 125),(R Z5283 u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5855 u124 124),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7417,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3527,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R (R Z4980 u32 32) u96 96),Z961,Z961⟩,⟨(R u100 Z1794 100),Z5457,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2560,Z6338,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z343 7),Z3778,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1113,(R Z5088 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),Z6809,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4094,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1322,(R (R Z5190 u84 84) u124 124),Z1322,Z1322⟩,⟨Z2189,Z5758,Z2189,Z2189⟩,⟨(R u121 Z2953 121),Z7096,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4562,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),Z5321,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z5958,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R Z3235 u55 55) u64 64),Z7513,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3585,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),(R Z5010 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u100 Z1866 100),(R Z5492 u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2607 u116 116),Z6433,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),Z3808,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),(R (R Z5113 u84 84) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2051 u36 36),(R (R Z5633 u32 32) u96 96),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u119 Z2853 119),Z6889,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z620,(R (R Z4203 u32 32) u96 96),Z620,Z620⟩,⟨Z1360,(R Z5220 u124 124),Z1360,Z1360⟩,⟨Z2235,Z5782,Z2235,Z2235⟩,⟨Z3018,Z7227,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z797 76),Z4678,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1600 u96 96),(R (R Z5351 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2434,Z6038,Z2434,Z2434⟩,⟨Z3333,Z7601,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,Z7772,(R u65 Z26 65)⟩,⟨Z859,(R Z4916 u84 84),Z859,Z859⟩,⟨Z1712,Z5400,Z1712,Z1712⟩,⟨(R Z2480 u64 64),Z6118,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z297 u69 69),Z3672,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1062,Z5047,Z1062,Z1062⟩,⟨Z1931,Z5544,Z1931,Z1931⟩,⟨Z2671,(R Z6695 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z472,Z3863,Z472,Z472⟩,⟨Z1212,(R Z5151 u84 84),Z1212,Z1212⟩,⟨Z2080,Z5710,Z2080,Z2080⟩,⟨(R u119 Z2877 119),Z6950,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z677,Z4310,Z677,Z677⟩,⟨Z1449,Z5265,Z1449,Z1449⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5838,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u28 Z3091 28),Z7300,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3471,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z912 u84 84),Z4955,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1753 100),(R (R Z5432 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2518 57),Z6198,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3722,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1098,(R Z5070 u84 84),Z1098,Z1098⟩,⟨Z1971,Z5583,Z1971,Z1971⟩,⟨Z2755,Z6767,Z2755,Z2755⟩⟩,⟨⟨(R Z515 u12 12),Z3899,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5177 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z5741 u124 124),Z2151,Z2151⟩,⟨(R u57 Z2940 57),Z7005,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4454 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1500,Z5300,Z1500,Z1500⟩,⟨Z2348,Z5859,Z2348,Z2348⟩,⟨(R u126 Z3203 126),Z7440,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3533,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z4985 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1805,Z5466,Z1805,Z1805⟩,⟨Z2570,Z6366,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z364 71),Z3784,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1118,(R Z5093 u84 84),Z1118,Z1118⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5613 u32 32) u96 96),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u126 Z2800 126),Z6823,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4107,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1338 u92 92),Z5198,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2207,Z5770,Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z7112,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4575,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,Z5330,Z1566,Z1566⟩,⟨(R u126 Z2394 126),Z5974,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u119 Z3246 119),Z7533,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩⟩,⟨⟨⟨Z267,Z3594,Z267,Z267⟩,⟨Z986,Z5016,Z986,Z986⟩,⟨(R (R u100 Z1870 100) u116 116),Z5498,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2612 u116 116),Z6478,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3827,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2057 100),(R (R Z5637 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u119 Z2857 119),Z6905,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z631,Z4231,Z631,Z631⟩,⟨Z1385,Z5231,Z1385,Z1385⟩,⟨Z2239,(R Z5786 u124 124),Z2239,Z2239⟩,⟨(R u57 Z3022 57),Z7244,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z811,(R Z4685 u124 124),Z811,Z811⟩,⟨(R Z1604 u96 96),Z5369,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2439 109),Z6055,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3351,Z7619,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z7634,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4711,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1677 1),Z5377,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2446,Z6078,Z2446,Z2446⟩⟩,⟨⟨Z286,Z3611,Z286,Z286⟩,⟨Z1023,Z5022,Z1023,Z1023⟩,⟨(R u109 Z1902 109),(R (R Z5512 u32 32) u96 96),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u119 Z2651 119),Z6606,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u65 Z431 65),Z3835,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2064,(R (R Z5642 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u119 Z2863 119),Z6920,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u109 Z644 109),Z4254,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1391 u92 92),(R (R Z5240 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2245,Z5802,Z2245,Z2245⟩,⟨(R u57 Z3033 57),(R Z7270 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3427,(R Z7844 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z4931,Z882,Z882⟩,⟨(R Z1734 u36 36),(R Z5406 u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2490,Z6138,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z310 7),Z3691,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1074 u69 69),(R Z5056 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1948,(R Z5557 u124 124),Z1948,Z1948⟩,⟨Z2681,Z6717,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z479 76),Z3875,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5156 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),(R Z5715 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2902 u55 55) u64 64),Z6967,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨Z689,Z4411,Z689,Z689⟩,⟨Z1471,Z5272,Z1471,Z1471⟩,⟨(R u109 Z2328 109),(R Z5845 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 Z3181 62),Z7332,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,(R (R Z4966 u32 32) u96 96),Z921,Z921⟩,⟨Z1758,(R (R Z5438 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6274,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3756,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,(R Z5078 u84 84),Z1104,Z1104⟩,⟨Z1976,(R (R Z5601 u32 32) u96 96),Z1976,Z1976⟩,⟨Z2772,(R Z6791 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z525 76),Z3951,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1290 28),(R Z5182 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2161,Z5747,Z2161,Z2161⟩,⟨(R u57 Z2945 57),Z7055,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4466 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1519 62),(R Z5308 u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2367 62),(R Z5866 u124 124),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3208 126),Z7495,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3564,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z974,(R (R Z4990 u32 32) u96 96),Z974,Z974⟩,⟨(R u100 Z1851 100),Z5472,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2584,Z6382,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z369 71),Z3795,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1125,(R (R (R Z5102 u32 32) u84 84) u96 96),Z1125,Z1125⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5619 u32 32) u96 96),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u126 Z2812 126),(R Z6837 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z4138 u32 32) u84 84) u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1344 28),(R Z5206 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2220,Z5775,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7185,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4594,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1590,(R (R Z5343 u32 32) u96 96),Z1590,Z1590⟩,⟨(R Z2423 u45 45),Z6002,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R Z3260 u125 125),Z7574,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z7675,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4906 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5381,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6090,Z2459,Z2459⟩⟩,⟨⟨Z290,Z3642,Z290,Z290⟩,⟨Z1049,Z5036,Z1049,Z1049⟩,⟨(R u109 Z1911 109),(R (R Z5517 u32 32) u96 96),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u119 Z2657 119),Z6634,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z459,Z3841,Z459,Z459⟩,⟨Z1182,(R Z5141 u84 84),Z1182,Z1182⟩,⟨Z2070,(R (R Z5646 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u119 Z2868 119),Z6934,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z654,Z4274,Z654,Z654⟩,⟨(R u28 Z1398 28),(R (R Z5244 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2270 100),Z5806,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3057 121),(R Z7276 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R (R Z4939 u32 32) u96 96),Z897,Z897⟩,⟨Z1743,Z5412,Z1743,Z1743⟩,⟨Z2503,Z6151,Z2503,Z2503⟩⟩,⟨⟨(R u71 Z320 71),Z3710,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1078,(R (R (R Z5060 u32 32) u84 84) u96 96),Z1078,Z1078⟩,⟨Z1954,Z5572,Z1954,Z1954⟩,⟨Z2719,(R Z6729 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z483,Z3879,Z483,Z483⟩,⟨(R u57 Z1242 57),(R Z5162 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5733,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u119 Z2913 119),Z6977,(R u119 Z2913 119),(R u119 Z2913 119)⟩⟩,⟨⟨Z701,(R (R Z4434 u32 32) u96 96),Z701,Z701⟩,⟨Z1487,Z5278,Z1487,Z1487⟩,⟨(R u109 Z2336 109),(R Z5850 u124 124),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u62 Z3191 62),Z7366,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,Z4974,Z941,Z941⟩,⟨(R Z1788 u36 36),(R (R Z5442 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2550 121),Z6322,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3763,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1109,(R Z5084 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1986 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),(R Z6804 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z538,(R (R Z4071 u32 32) u96 96),Z538,Z538⟩,⟨(R u28 Z1300 28),(R Z5187 u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2186,(R Z5752 u124 124),Z2186,Z2186⟩,⟨(R u121 Z2949 121),Z7073,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4543,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1536 126),(R (R Z5314 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z5872 u124 124),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7506,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3570,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u28 Z978 28),Z5007,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z1859 100),(R Z5479 u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2593,(R Z6395 u116 116),Z2593,Z2593⟩⟩,⟨⟨(R u1 Z389 1),Z3803,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R Z5109 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,(R (R (R Z5623 u32 32) u96 96) u124 124),Z2038,Z2038⟩,⟨(R u126 Z2818 126),Z6874,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4162 u84 84),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1350 28),Z5212,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2232,Z5779,Z2232,Z2232⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7204,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z788,Z4651,Z788,Z788⟩,⟨Z1595,(R (R Z5348 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u109 Z2431 109),(R Z6022 u116 116),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7586 u116 116),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,Z7701,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4912 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z5397,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2475 u64 64),Z6110,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z294 u69 69),Z3651,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1056,(R Z5040 u124 124),Z1056,Z1056⟩,⟨Z1925,Z5538,Z1925,Z1925⟩,⟨Z2667,(R Z6682 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z467 76),Z3860,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1203 u32 32),(R (R Z5146 u84 84) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u100 Z2074 100),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u119 Z2874 119),Z6946,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z669,Z4298,Z669,Z669⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5261,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5810,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R Z3069 u124 124),(R Z7288 u116 116),(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z4948,Z909,Z909⟩,⟨(R u100 Z1750 100),(R (R Z5418 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2507,Z6170,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z328 71),Z3716,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1087,(R Z5066 u84 84),Z1087,Z1087⟩,⟨Z1963,Z5576,Z1963,Z1963⟩,⟨Z2744,Z6737,Z2744,Z2744⟩⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,⟨(R u121 Z1270 121),(R Z5173 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,Z5738,Z2138,Z2138⟩,⟨(R u57 Z2935 57),Z6986,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z705,(R (R Z4446 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1497 u125 125),Z5294,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5856,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u126 Z3200 126),Z7419,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3528,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z4981 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1796 100),Z5458,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2561,(R Z6342 u116 116),Z2561,Z2561⟩⟩,⟨⟨(R u71 Z361 71),Z3780,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R (R (R Z5089 u32 32) u84 84) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R (R Z5610 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),Z6812,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4098,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1331,(R (R Z5192 u84 84) u124 124),Z1331,Z1331⟩,⟨Z2190,(R Z5759 u124 124),Z2190,Z2190⟩,⟨(R u121 Z2955 121),Z7098,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4563,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1547 u96 96),Z5323,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2390 126),Z5962,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u119 Z3242 119),Z7516,(R u119 Z3242 119),(R u119 Z3242 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3589,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z5011,Z982,Z982⟩,⟨(R (R u100 Z1867 100) u116 116),Z5495,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2608 u116 116),Z6435,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3809,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R Z5114 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),(R (R Z5634 u32 32) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u119 Z2854 119),Z6892,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R Z621 u45 45),Z4211,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1378,(R (R Z5222 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2236,Z5783,Z2236,Z2236⟩,⟨(R u57 Z3019 57),Z7240,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z799,Z4679,Z799,Z799⟩,⟨(R Z1601 u96 96),Z5363,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2435,Z6042,Z2435,Z2435⟩,⟨Z3335,(R Z7603 u116 116),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,Z7778,(R u65 Z27 65)⟩,⟨Z864,(R Z4918 u84 84),Z864,Z864⟩,⟨Z1717,(R Z5401 u124 124),Z1717,Z1717⟩,⟨Z2482,Z6122,Z2482,Z2482⟩⟩,⟨⟨(R Z298 u69 69),Z3674,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1067,(R Z5049 u124 124),Z1067,Z1067⟩,⟨Z1935,Z5545,Z1935,Z1935⟩,⟨Z2673,(R Z6702 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z473,Z3866,Z473,Z473⟩,⟨Z1224,(R Z5152 u84 84),Z1224,Z1224⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨Z2878,Z6953,Z2878,Z2878⟩⟩,⟨⟨Z678,(R (R Z4317 u32 32) u96 96),Z678,Z678⟩,⟨Z1458,(R Z5266 u124 124),Z1458,Z1458⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5839,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R Z3092 u64 64),Z7308,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3472,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),Z4956,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1754 100),(R (R Z5433 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2522 57),Z6214,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3752,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1100,(R (R Z5071 u84 84) u124 124),Z1100,Z1100⟩,⟨Z1972,(R Z5584 u124 124),Z1972,Z1972⟩,⟨(R u119 Z2757 119),Z6775,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R Z518 u12 12),Z3911,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5178 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2154,Z5742,Z2154,Z2154⟩,⟨(R u57 Z2941 57),(R Z7025 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4455 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1507 62),(R Z5301 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2360 62),(R Z5860 u124 124),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3204 126),(R Z7442 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3534,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R Z4986 u32 32) u96 96),Z969,Z969⟩,⟨Z1817,Z5467,Z1817,Z1817⟩,⟨Z2572,Z6370,Z2572,Z2572⟩⟩,⟨⟨(R u71 Z365 71),Z3786,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1119,(R Z5095 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2803 126),Z6825,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4111,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1339,Z5199,Z1339,Z1339⟩,⟨Z2210,Z5771,Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z7119,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z754,Z4578,Z754,Z754⟩,⟨Z1568,Z5333,Z1568,Z1568⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨Z3247,Z7535,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z268,Z3595,Z268,Z268⟩,⟨(R u28 Z987 28),Z5017,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1871,(R Z5501 u124 124),Z1871,Z1871⟩,⟨Z2613,Z6515,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z424 65),Z3828,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,(R (R Z5638 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u119 Z2858 119),Z6906,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u109 Z632 109),Z4239,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1386,(R Z5233 u124 124),Z1386,Z1386⟩,⟨Z2240,Z5796,Z2240,Z2240⟩,⟨(R u57 Z3029 57),(R Z7246 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4687 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5370,Z1659,Z1659⟩,⟨(R u109 Z2440 109),Z6057,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3352,Z7623,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R Z7641 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z828 1),(R Z4715 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1689 65),Z5378,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2452,Z6079,Z2452,Z2452⟩⟩,⟨⟨Z287,Z3613,Z287,Z287⟩,⟨Z1032,Z5024,Z1032,Z1032⟩,⟨Z1903,(R (R Z5514 u32 32) u96 96),Z1903,Z1903⟩,⟨(R u119 Z2652 119),Z6610,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z436,Z3837,Z436,Z436⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2067 100),(R (R Z5643 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u119 Z2864 119),Z6923,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4261 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1392 u92 92),(R (R Z5241 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2248,Z5803,Z2248,Z2248⟩,⟨(R u57 Z3034 57),Z7272,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨Z35,Z3428,Z35,Z35⟩,⟨Z885,Z4932,Z885,Z885⟩,⟨(R u100 Z1739 100),Z5408,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2497,Z6142,Z2497,Z2497⟩⟩,⟨⟨(R u7 Z315 7),Z3696,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1075 u69 69),(R Z5057 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1949,Z5566,Z1949,Z1949⟩,⟨Z2684,Z6718,Z2684,Z2684⟩⟩,⟨⟨(R u76 Z480 76),Z3876,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5158 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z5716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2904 u64 64),(R Z6969 u116 116),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z692,(R (R Z4427 u32 32) u96 96),Z692,Z692⟩,⟨Z1472,Z5273,Z1472,Z1472⟩,⟨(R u109 Z2330 109),Z5846,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u62 Z3182 62),Z7336,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,Z4969,Z926,Z926⟩,⟨Z1763,(R (R Z5439 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u121 Z2544 121),Z6278,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3759,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5079 u84 84),Z1105,Z1105⟩,⟨Z1977,(R (R Z5602 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u62 Z2774 62),Z6793,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z526 76),Z3959,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1291 28),(R Z5184 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2162,(R Z5748 u124 124),Z2162,Z2162⟩,⟨(R u57 Z2946 57),Z7059,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4467 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1520 62),Z5309,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2368 62),(R Z5868 u124 124),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3209 126),Z7497,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3566,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z975 28),Z5002,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1853 100),Z5474,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2585,Z6386,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z370 71),Z3799,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1126,(R Z5104 u84 84),Z1126,Z1126⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z5620 u32 32) u96 96),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u126 Z2813 126),Z6848,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1346 28),Z5207,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2221,Z5776,Z2221,Z2221⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7186 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z780 u12 12),Z4598,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1591,(R (R Z5345 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u109 Z2428 109),Z6010,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u126 Z3292 126),Z7579,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R Z7676 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z5383,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z6094 u116 116),Z2461,Z2461⟩⟩,⟨⟨Z291,Z3644,Z291,Z291⟩,⟨Z1051,Z5037,Z1051,Z1051⟩,⟨(R u109 Z1914 109),(R (R Z5518 u32 32) u96 96),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u119 Z2658 119),Z6654,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R Z461 u12 12),Z3854,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1186,(R Z5143 u84 84),Z1186,Z1186⟩,⟨Z2071,(R (R Z5647 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u119 Z2869 119),Z6937,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z657,Z4278,Z657,Z657⟩,⟨(R u28 Z1403 28),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u76 Z2272 76),Z5807,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3058 121),Z7279,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3445,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z4941,Z899,Z899⟩,⟨Z1744,(R Z5413 u124 124),Z1744,Z1744⟩,⟨Z2504,Z6154,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z321 71),Z3712,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5062 u84 84),Z1079,Z1079⟩,⟨Z1956,Z5573,Z1956,Z1956⟩,⟨(R Z2740 u55 55),Z6732,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨(R u57 Z1248 57),(R (R Z5163 u84 84) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5734,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u119 Z2914 119),Z6979,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z702,(R (R Z4435 u32 32) u96 96),Z702,Z702⟩,⟨Z1490,Z5279,Z1490,Z1490⟩,⟨(R u109 Z2339 109),(R Z5852 u124 124),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u62 Z3192 62),Z7405,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨Z87,Z3522,Z87,Z87⟩,⟨Z954,Z4975,Z954,Z954⟩,⟨(R u100 Z1792 100),Z5454,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2551 121),Z6330,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3775,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1110,(R Z5085 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2783 62),Z6806,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z545,Z4082,Z545,Z545⟩,⟨(R u28 Z1302 28),(R (R Z5188 u84 84) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2187,Z5755,Z2187,Z2187⟩,⟨(R u121 Z2951 121),Z7075,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4547 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1544 126),Z5317,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5879,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7509,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3581,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u28 Z979 28),Z5008,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u100 Z1862 100),Z5480,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2596,Z6405,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z392 1),Z3805,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R Z5111 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R (R Z5624 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2821,(R Z6879 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4167 u84 84),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨Z2233,Z5780,Z2233,Z2233⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7223,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z791 76),Z4658,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1597,(R (R Z5349 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2432,Z6030,Z2432,Z2432⟩,⟨Z3319,Z7597,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R Z7703 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4914 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5398,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2477 u64 64),Z6111,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z295 u69 69),Z3663,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1058,Z5043,Z1058,Z1058⟩,⟨Z1926,(R Z5540 u124 124),Z1926,Z1926⟩,⟨Z2668,Z6690,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z469 76),Z3861,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1205,(R Z5148 u84 84),Z1205,Z1205⟩,⟨(R u100 Z2075 100),(R (R Z5651 u32 32) u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u119 Z2875 119),Z6947,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z675,Z4302,Z675,Z675⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5262,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u100 Z2279 100),(R Z5812 u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u28 Z3080 28),Z7294,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,Z4949,Z910,Z910⟩,⟨(R u100 Z1751 100),Z5425,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2509 57),Z6174,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3718,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R Z5067 u84 84),Z1088,Z1088⟩,⟨Z1966,(R Z5579 u124 124),Z1966,Z1966⟩,⟨(R u119 Z2748 119),(R Z6746 u116 116),(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z5174 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,Z5739,Z2140,Z2140⟩,⟨(R u57 Z2938 57),(R Z6990 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4447 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1498 u125 125),(R Z5296 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5857,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u126 Z3201 126),(R Z7421 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3530,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4982 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1797 100),Z5461,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2563,Z6350,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z362 71),Z3782,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1115,(R Z5091 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R (R Z5611 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2790 62),Z6814,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z577 76),Z4099,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1336 u92 92),(R (R Z5195 u32 32) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2194,Z5768,Z2194,Z2194⟩,⟨(R u121 Z2956 121),Z7101,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4566,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z5325 u124 124),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z5966,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3244,Z7518,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3591,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),Z5014,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5496,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2610 u116 116),(R Z6443 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3823,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u36 36),(R (R Z5635 u32 32) u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u119 Z2855 119),Z6894,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z628,Z4215,Z628,Z628⟩,⟨Z1379,Z5229,Z1379,Z1379⟩,⟨Z2237,(R Z5784 u124 124),Z2237,Z2237⟩,⟨(R u57 Z3020 57),Z7241,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z802 76),Z4682,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1602 u96 96),Z5366,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2437,Z6046,Z2437,Z2437⟩,⟨Z3337,Z7608,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3422,Z7783,(R u65 Z31 65)⟩,⟨Z875,(R (R Z4919 u84 84) u124 124),Z875,Z875⟩,⟨Z1729,Z5403,Z1729,Z1729⟩,⟨Z2487,Z6126,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z302 7),Z3675,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1070 u69 69),(R Z5052 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1936,Z5547,Z1936,Z1936⟩,⟨Z2675,Z6713,Z2675,Z2675⟩⟩,⟨⟨Z476,Z3868,Z476,Z476⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5153 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2086 57),Z5712,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2897,(R Z6957 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z679,(R (R Z4318 u32 32) u96 96),Z679,Z679⟩,⟨Z1461,Z5268,Z1461,Z1461⟩,⟨(R u109 Z2323 109),Z5840,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7314,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),Z4959,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1755,(R (R Z5434 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6234,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3753,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1101,(R Z5074 u84 84),Z1101,Z1101⟩,⟨Z1973,(R Z5586 u124 124),Z1973,Z1973⟩,⟨(R u119 Z2761 119),Z6780,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u76 Z520 76),Z3935,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1279 121),(R Z5179 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,Z5743,Z2157,Z2157⟩,⟨(R u57 Z2942 57),Z7027,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4458 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1509 62),Z5302,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2362 62),(R Z5862 u124 124),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3205 126),Z7457,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R Z4987 u32 32) u96 96),Z971,Z971⟩,⟨(R u100 Z1845 100),Z5469,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2576,Z6374,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z366 71),Z3787,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1121,(R Z5096 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2806 126),Z6830,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4123 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1340 u92 92),Z5202,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2212,(R Z5772 u124 124),Z2212,Z2212⟩,⟨(R u121 Z2963 121),(R Z7126 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z758,Z4579,Z758,Z758⟩,⟨Z1569,Z5336,Z1569,Z1569⟩,⟨Z2406,Z5982,Z2406,Z2406⟩,⟨(R u119 Z3255 119),(R Z7537 u116 116),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z270,Z3596,Z270,Z270⟩,⟨(R u28 Z988 28),Z5018,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1893 u45 45),(R Z5506 u124 124),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2623,Z6518,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z427 65),Z3829,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2059,(R (R Z5639 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u119 Z2859 119),Z6910,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u109 Z635 109),Z4243,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1388 u92 92),(R (R Z5236 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2241,Z5797,Z2241,Z2241⟩,⟨(R u57 Z3030 57),Z7261,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4691,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5373,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2441 109),Z6059,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3353,Z7627,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z7656,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4718,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5379,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6082,Z2454,Z2454⟩⟩,⟨⟨Z288,Z3620,Z288,Z288⟩,⟨Z1044,Z5025,Z1044,Z1044⟩,⟨(R u109 Z1905 109),(R (R Z5515 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2655,Z6618,Z2655,Z2655⟩⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u100 Z2068 100),(R (R Z5644 u32 32) u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u119 Z2865 119),Z6925,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨Z652,(R (R Z4262 u32 32) u96 96),Z652,Z652⟩,⟨Z1393,(R (R Z5242 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2254,Z5804,Z2254,Z2254⟩,⟨(R u121 Z3055 121),Z7274,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3430,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,Z4933,Z887,Z887⟩,⟨(R u100 Z1740 100),Z5409,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2501,Z6146,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z317 7),Z3707,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5058 u84 84),Z1076,Z1076⟩,⟨Z1950,Z5568,Z1950,Z1950⟩,⟨(R Z2689 u36 36),Z6720,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u76 Z481 76),Z3877,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1235,(R Z5159 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5723 u124 124),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u119 Z2908 119),Z6974,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z699,(R (R Z4430 u32 32) u96 96),Z699,Z699⟩,⟨Z1484,(R Z5275 u124 124),Z1484,Z1484⟩,⟨(R u109 Z2332 109),Z5847,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u62 Z3183 62),Z7337,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,Z4972,Z938,Z938⟩,⟨Z1765,(R (R Z5440 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6294,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3760,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1107,(R Z5082 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1981 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),Z6800,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4055,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1293,(R (R Z5185 u84 84) u124 124),Z1293,Z1293⟩,⟨Z2183,Z5749,Z2183,Z2183⟩,⟨(R u57 Z2947 57),Z7061,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4531,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1533 126),(R Z5310 u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5869 u124 124),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7499 u116 116),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3568,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z976,Z5005,Z976,Z976⟩,⟨(R u100 Z1855 100),Z5475,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2586,Z6390,Z2586,Z2586⟩⟩,⟨⟨Z386,Z3800,Z386,Z386⟩,⟨Z1127,(R Z5105 u84 84),Z1127,Z1127⟩,⟨Z2030,(R (R Z5621 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u126 Z2815 126),Z6852,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4150 u84 84),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1347 28),(R (R Z5209 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2222,(R Z5777 u124 124),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7195,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4614 u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1592,(R (R Z5346 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u109 Z2429 109),Z6014,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R u126 Z3293 126),Z7582,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,(R Z7683 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z4910 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5386,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z6095 u116 116),Z2463,Z2463⟩⟩,⟨⟨Z292,Z3645,Z292,Z292⟩,⟨Z1053,Z5038,Z1053,Z1053⟩,⟨(R Z1920 u69 69),(R (R (R Z5519 u32 32) u96 96) u124 124),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2659,Z6674,Z2659,Z2659⟩⟩,⟨⟨(R Z462 u12 12),Z3858,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1189,(R Z5144 u84 84),Z1189,Z1189⟩,⟨Z2072,(R (R (R Z5648 u32 32) u96 96) u124 124),Z2072,Z2072⟩,⟨(R u119 Z2872 119),Z6939,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z663,Z4286,Z663,Z663⟩,⟨(R u28 Z1409 28),(R (R Z5246 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2273 100),Z5808,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3059 121),Z7280,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z4942,Z907,Z907⟩,⟨Z1746,Z5414,Z1746,Z1746⟩,⟨Z2505,Z6158,Z2505,Z2505⟩⟩,⟨⟨(R u71 Z322 71),Z3713,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1081,(R Z5063 u84 84),Z1081,Z1081⟩,⟨Z1957,Z5574,Z1957,Z1957⟩,⟨(R Z2741 u55 55),Z6733,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨Z485,Z3881,Z485,Z485⟩,⟨(R u121 Z1265 121),(R Z5164 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5735,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2930 u116 116),(R Z6980 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z703,(R (R Z4442 u32 32) u96 96),Z703,Z703⟩,⟨(R Z1495 u125 125),Z5281,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5854,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u62 Z3193 62),Z7412,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨Z958,(R Z4977 u124 124),Z958,Z958⟩,⟨(R u100 Z1793 100),Z5455,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2556,Z6334,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z342 7),Z3776,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1112,(R (R Z5086 u84 84) u124 124),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R (R Z5607 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2786 62),Z6807,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4086,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1313,(R Z5189 u84 84),Z1313,Z1313⟩,⟨Z2188,Z5756,Z2188,Z2188⟩,⟨(R u121 Z2952 121),Z7089,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4554,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),Z5318,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),Z5954,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3234 u64 64),(R Z7510 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3583,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,Z5009,Z980,Z980⟩,⟨(R (R u100 Z1865 100) u116 116),Z5488,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2605,Z6430,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z398 1),Z3806,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R Z5112 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2046,(R (R Z5632 u32 32) u96 96),Z2046,Z2046⟩,⟨(R u119 Z2852 119),Z6888,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z599,Z4199,Z599,Z599⟩,⟨Z1358,Z5218,Z1358,Z1358⟩,⟨Z2234,(R Z5781 u124 124),Z2234,Z2234⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7225 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z795 76),Z4659,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1598,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1598,Z1598⟩,⟨Z2433,Z6034,Z2433,Z2433⟩,⟨Z3326,Z7599,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R Z7728 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4915 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z5399,Z1706,Z1706⟩,⟨(R Z2478 u64 64),Z6114,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z296 u69 69),Z3665,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1060,(R Z5045 u124 124),Z1060,Z1060⟩,⟨Z1928,Z5542,Z1928,Z1928⟩,⟨Z2670,(R Z6694 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u76 Z470 76),Z3862,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1207 u32 32),(R Z5150 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,(R (R (R Z5652 u32 32) u96 96) u124 124),Z2076,Z2076⟩,⟨(R u119 Z2876 119),Z6948,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z676,(R Z4306 u124 124),Z676,Z676⟩,⟨Z1447,Z5264,Z1447,Z1447⟩,⟨(R u76 Z2281 76),(R Z5814 u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u28 Z3081 28),Z7298,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z911 u84 84),(R (R Z4953 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1752 100),(R Z5429 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z330 71),Z3719,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1093,(R Z5069 u84 84),Z1093,Z1093⟩,⟨Z1968,(R Z5582 u124 124),Z1968,Z1968⟩,⟨(R u119 Z2749 119),Z6764,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R Z514 u12 12),Z3885,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z5176 u84 84) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2141,Z5740,Z2141,Z2141⟩,⟨(R u57 Z2939 57),Z7001,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4450 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),Z5299,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5858 u124 124),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u126 Z3202 126),Z7428,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3531,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4984 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1799 100),Z5464,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2566,Z6354,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z363 71),Z3783,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1116,(R Z5092 u84 84),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R (R Z5612 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2792 62),(R Z6816 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z579 76),Z4106,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1337 u92 92),Z5197,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2196,Z5769,Z2196,Z2196⟩,⟨(R u121 Z2957 121),(R Z7105 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4574,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1564,(R (R Z5327 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u126 Z2393 126),Z5970,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u119 Z3245 119),(R Z7520 u116 116),(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩⟩,⟨⟨⟨Z247,Z3593,Z247,Z247⟩,⟨(R u28 Z985 28),Z5015,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5497 u124 124),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2611,Z6474,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z421 65),Z3826,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u36 36),(R (R (R Z5636 u32 32) u96 96) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u119 Z2856 119),Z6903,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u109 Z629 109),Z4227,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1384,Z5230,Z1384,Z1384⟩,⟨Z2238,Z5785,Z2238,Z2238⟩,⟨(R u57 Z3021 57),Z7242,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z808 u96 96),Z4683,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1603 u96 96),Z5367,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u109 Z2438 109),Z6050,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3341,Z7614,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R Z7792 u116 116),(R u65 Z32 65)⟩,⟨Z877,(R (R Z4924 u32 32) u96 96),Z877,Z877⟩,⟨Z1730,Z5404,Z1730,Z1730⟩,⟨Z2488,Z6127,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z304 7),Z3677,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1072 u69 69),Z5053,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1937,(R Z5549 u124 124),Z1937,Z1937⟩,⟨Z2677,Z6715,Z2677,Z2677⟩⟩,⟨⟨(R u76 Z477 76),Z3873,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5154 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2112 121),Z5713,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2899 u55 55) u64 64),Z6960,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4319 u32 32) u96 96),Z680,Z680⟩,⟨Z1469,Z5270,Z1469,Z1469⟩,⟨(R u109 Z2325 109),(R Z5841 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7326,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,Z4960,Z915,Z915⟩,⟨Z1756,(R (R Z5436 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z6238,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z334,Z3754,Z334,Z334⟩,⟨Z1102,(R (R (R Z5075 u32 32) u84 84) u96 96),Z1102,Z1102⟩,⟨Z1974,(R (R Z5598 u32 32) u96 96),Z1974,Z1974⟩,⟨Z2764,Z6782,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z522 76),Z3939,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1280 121),(R Z5180 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2159,Z5744,Z2159,Z2159⟩,⟨(R u57 Z2943 57),Z7031,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4459 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1510 62),(R Z5305 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2364 62),Z5863,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3206 126),(R Z7484 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3547,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),(R (R Z4988 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1846 100),Z5470,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2581,Z6378,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z367 71),Z3789,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1123,(R Z5098 u84 84),Z1123,Z1123⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5616 u32 32) u96 96),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u126 Z2807 126),Z6833,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4126 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1341,Z5204,Z1341,Z1341⟩,⟨Z2213,Z5773,Z2213,Z2213⟩,⟨(R (R u121 Z2964 121) u125 125),Z7181,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z762,(R Z4582 u124 124),Z762,Z762⟩,⟨Z1572,(R (R Z5341 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2407,Z5994,Z2407,Z2407⟩,⟨Z3256,(R Z7562 u116 116),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z284,Z3609,Z284,Z284⟩,⟨Z989,(R Z5019 u124 124),Z989,Z989⟩,⟨(R Z1897 u45 45),(R (R Z5510 u32 32) u96 96),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2634 u55 55),Z6519,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u65 Z428 65),Z3830,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2061 100),(R (R Z5640 u32 32) u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u119 Z2860 119),(R Z6915 u116 116),(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4247 u124 124),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1389 u92 92),(R (R Z5237 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z5798,Z2242,Z2242⟩,⟨(R u57 Z3031 57),(R Z7263 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4702 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1666 1),Z5375,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2443 109),Z6066,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3355,(R Z7628 u116 116),Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39034 ok39034)
