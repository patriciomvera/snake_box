import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s27308 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12886007872) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 8265123241897275113548) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245323) (lf 6272586621870053474326) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 106507) (lf 1053942377691824182) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1035951066443415592) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 5903624711100845686792) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 7969741125347505913888) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 8265042165009354391606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 7453313342881852227592) (lf 1777753) (lf 1777753)) (node (lf 3260709) (lf 7969876236634862157862) (lf 3260709) (lf 3260709))) (node (node (lf 121506572230805) (lf 128656283091016) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 8043681241621995257920) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 909804095509135372) (lf 123709890961569) (lf 123709890961569)) (lf 3391835))) (node (node (node (lf 1138823) (lf 16644137080) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 1053936877918584872) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495625) (lf 8486511196778003169364) (lf 13490495625) (lf 13490495625)) (node (lf 1941677) (lf 7969786155846221561878) (lf 1941677) (lf 1941677))) (node (node (lf 112711552868493) (lf 1026930675532202056) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 9150422824656682041388) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 6493929528659879837704) (lf 5839151171) (lf 5839151171)) (node (lf 1949886) (lf 882796790993436708) (lf 1949886) (lf 1949886))) (node (node (lf 1243008891726479364) (lf 15033172008) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 891787499318853640) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178801) (lf 7969903260431649685546) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 123159932829786) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 8486466149786613104704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 792710505600253964) (lf 15504007363) (lf 15504007363)) (lf 3359079))) (node (node (node (lf 1409392645) (lf 100064886702120) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 981890277923356712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 9150639020528540401750) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1958063) (lf 7305631313796454940698) (lf 1958063) (lf 1958063))) (node (node (lf 1187975) (lf 1026937272601968724) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 7896161321232462676012) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 7231844327605877866504) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 882806686598234148) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 112162400469046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 7527172404258653405242) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 7305793459875714990136) (lf 3244351) (lf 3244351))) (node (node (lf 87046201075363972919820304) (lf 900805692213231644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 8486421118188385828936) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219110) (lf 675621313334919188) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359091))) (node (node (node (lf 1122439) (lf 900814492802809900) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 1117004865827602472) (lf 96768634470540) (lf 96768634470540)) (node (lf 1062970472097464516) (lf 9150639029324633423974) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1859795) (lf 7453313352777456877594) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1053965467436007520) (lf 2214731789) (lf 2214731789)) (node (lf 93696104703966975552176150) (lf 9150620983040286703660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232641470535) (lf 7305658325498614562824) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211543) (lf 7969759143044550311974) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 112163071557696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 8043744288718243676218) (lf 1581121) (lf 1581121)) (node (lf 8265136760400524181660) (lf 7010456379322219577356) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195211) (lf 972885277557784644) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 9150422815860589019164) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 8412697192288196706376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 81369229459476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1105931)))) (node (node (node (node (lf 155659) (lf 13691347020) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 9150611967044938924060) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 9150593979034708475980) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 720658409120333846) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 1116994971498381370) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 1053967664244621352) (lf 11745452199) (lf 11745452199)) (node (lf 44535523156041) (lf 7231790284410349322248) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 7969786161343779700768) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 7822338321638029361206) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 8781478916191355863048) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 891803991993270310) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 136353133035596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570617411) (lf 8633977051981774651456) (lf 5570617411) (lf 5570617411)) (node (lf 123709823844512) (lf 7305658327697637818380) (lf 123709823844512) (lf 123709823844512)) (lf 3539291))) (node (node (node (lf 1204363) (lf 918820095219302428) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 981884780365135912) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979623499) (lf 9150611997831264501844) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 882787995705966614) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 1117002668079775816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 8265006130714777223212) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 7453160220494521352200) (lf 14295916691) (lf 14295916691)) (node (lf 794689) (lf 792726996127137828) (lf 794689) (lf 794689))) (node (node (lf 14295408787) (lf 16643981352) (lf 14295408787) (lf 14295408787)) (node (lf 1414164371814629402) (lf 8412724203990356328502) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9150593986187843240136) (lf 74773099577352) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3359031) (lf 7969849220534656024624) (lf 3359031) (lf 3359031))) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 8412724209487914467392) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 7305793435686459179020) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539303))) (node (node (node (lf 4630683653) (lf 112159246352424) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 1116998268757737512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 8486529214475047567450) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 792718200034066458) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302667) (lf 1117009265149542484) (lf 1302667) (lf 1302667)) (node (lf 1458324) (lf 8634031084182186917932) (lf 1458324) (lf 1458324)) (node (lf 121510599237829) (lf 747672307484622856) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 972885277557686308) (lf 3178765) (lf 3178765))) (node (node (lf 7896026205551422750854) (lf 125356540198966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732417495893667069982) (lf 8265042167208377647162) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 990912328639266970) (lf 7969660049559096819724) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 7969885253729721565240) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954589) (lf 1116978477548240924) (lf 123705863954589) (lf 123705863954589)) (node (lf 7822338331541218279556) (lf 8043735289215570313288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007335) (lf 7010456383720266088468) (lf 15504007335) (lf 15504007335)) (lf 3506547))) (node (node (node (lf 40134926016521) (lf 1008900883859898412) (lf 40134926016521) (lf 40134926016521)) (node (lf 129754184654988) (lf 1026937269984591912) (lf 129754184654988) (lf 129754184654988)) (node (lf 8707854107422429315212) (lf 5903588682303826657288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 882790194729222170) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 1035953267949748324) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 7822257256844736544822) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 7010528434717234380808) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326231) (lf 7305703377987562766374) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539877081226) (lf 123158187999296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35737953509409) (lf 8412724206189379584058) (lf 35737953509409) (lf 35737953509409)) (node (lf 12913153249393756454942) (lf 693631313797922828) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178833) (lf 7969903275824812474438) (lf 3178833) (lf 3178833))) (node (node (lf 6644129827) (lf 7822320292945868685340) (lf 6644129827) (lf 6644129827)) (node (lf 127008023060679) (lf 8486511190180933402696) (lf 127008023060679) (lf 127008023060679)) (node (lf 2040037) (lf 7305739396888977145876) (lf 2040037) (lf 2040037)) (lf 117656804573195)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 837764092583575592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 9150621000632472748108) (lf 119310502125765) (lf 119310502125765)) (node (lf 1062978719843958954) (lf 6272640665065582018582) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1155085) (lf 1116998270033264704) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1117021358502264872) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 7969660047360073564168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16711884985) (lf 7305793446681575456800) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403111059) (lf 12214255656) (lf 10403111059) (lf 10403111059)) (node (lf 1405158271937331240) (lf 7896161326730020814902) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 66526963769429) (lf 7453367386077380771848) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408169) (lf 7305703380186586021930) (lf 3408169) (lf 3408169))) (node (node (lf 990879889489035404) (lf 126458065109076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 8265060184905422045248) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 7231889365801174908940) (lf 7181492323) (lf 7181492323)) (lf 3342687))) (node (node (node (lf 1597587) (lf 1008892087766876188) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 900822184887795752) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233317385855918090) (lf 8412697199984778100822) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 7969885235038023893014) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 1026932874555457612) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 8265042159511796252716) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 5903651732698609958920) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 909820588183601188) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 116559775957036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276699) (lf 8486529194683838267446) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570696) (lf 5682263784414951669772) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3277113) (lf 891809488611885104) (lf 3277113) (lf 3277113))) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 9150611986836148224064) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603336999258325028) (lf 891789697402585100) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387))) (node (node (node (lf 10000375941) (lf 119855827861544) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1008916274136809512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 8486529217773582450784) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1941681) (lf 7969741122048971030554) (lf 1941681) (lf 1941681))) (node (node (lf 1433735) (lf 1008926172627337306) (lf 1433735) (lf 1433735)) (node (lf 34638441930775) (lf 8486484153190006341676) (lf 34638441930775) (lf 34638441930775)) (node (lf 990910679573217476) (lf 882780298319003656) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162383) (lf 118753162035236) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 109963645616186) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 9150485882748046737466) (lf 12953575599) (lf 12953575599)) (node (lf 14832853197) (lf 7231799293808627335180) (lf 14832853197) (lf 14832853197)) (node (lf 3342661) (lf 7969876249829001691198) (lf 3342661) (lf 3342661))) (node (node (lf 123708011454621) (lf 8486276978811053899804) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172896167501956) (lf 8634031099575349706824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577781959) (lf 7969687075554907602964) (lf 16577781959) (lf 16577781959)) (lf 3408249))) (node (node (node (lf 9740205152083120300038) (lf 900819990092513334) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228259887) (lf 981902372551442472) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 6789032397843495747592) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 747685501624156192) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 1117019159478976523) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 9150422830154240180278) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 8781415865796572561416) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326235) (lf 7305739406784581795878) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 136352327729216) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 8486529196882861523002) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 7010483400919983849484) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 1071967769371213898) (lf 3342673) (lf 3342673))) (node (node (lf 12013887651) (lf 8633977032190565351452) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 8634103157169387765832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 891794095449096212) (lf 1925227) (lf 1925227)) (lf 10470121500)))) (node (node (node (node (lf 1138821) (lf 15033524320) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 954857684640038952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 9150548947436481200212) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726093) (lf 7969741119849947774998) (lf 15906726093) (lf 15906726093))) (node (node (lf 80999653353768227677749252) (lf 981894679258415176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055115281) (lf 8264961094718503436332) (lf 26941055115281) (lf 26941055115281)) (node (lf 5839167571) (lf 5903633718300100444168) (lf 5839167571) (lf 5839167571)) (node (lf 16577847487) (lf 7969885240535582031904) (lf 16577847487) (lf 16577847487))) (node (node (lf 14161240211) (lf 13690830888) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 8781532959386884407304) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260715) (lf 7453340383171314171946) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 125358687682646) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 8486457142587358347328) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 7969759128750899150860) (lf 15772459235) (lf 15772459235)) (lf 3424613))) (node (node (node (lf 872488965) (lf 1053928084040663068) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 900825483422728232) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410416439491) (lf 9150593984532266614870) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040943791) (lf 6272613645666841002010) (lf 16040943791) (lf 16040943791))) (node (node (lf 385055) (lf 963886877550231636) (lf 385055) (lf 385055)) (node (lf 1466515) (lf 8043699245025388494892) (lf 1466515) (lf 1466515)) (node (lf 1531272257522516036) (lf 720650709586149384) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3547567) (lf 855780690384781348) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044239291965446) (lf 136350985551916) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104466155389082) (lf 9150639002936354357302) (lf 104466155389082) (lf 104466155389082)) (node (lf 1558297154224275530) (lf 6272559594774731063308) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473723) (lf 972874282441506864) (lf 3473723) (lf 3473723))) (node (node (lf 35736342749213) (lf 136354877866086) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747322053) (lf 7896125307828606435400) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757741859012) (lf 972854491232206860) (lf 129757741859012) (lf 129757741859012)) (lf 3285391))) (node (node (node (lf 73735) (lf 125353654517800) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 963882476215304232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871749) (lf 9150621011627589025888) (lf 130305886871749) (lf 130305886871749)) (node (lf 1666396739890462770) (lf 7010528444612839030810) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 1053962168901124186) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 8634085127377715462188) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 6272640657369000624136) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 7010528451209908797478) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 125356808634426) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 8265096210403906191418) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 6125012663782550487052) (lf 15101304989) (lf 15101304989)) (node (lf 3260743) (lf 7969885260326791331908) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880453079196) (lf 7822239228152575868956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630151028807) (lf 8412679177889687191624) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 7305631310497920057364) (lf 127008828350631) (lf 127008828350631)) (lf 3187075))) (node (node (node (lf 109960357789828) (lf 1008906381149601846) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468971) (lf 1008926169741606952) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 630578719991365640) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 972865486348124192) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 9150449851752004452406) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068054) (lf 792708306576998408) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211553) (lf 7305766428382346068006) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397525) (lf 119860189937736) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 9150639005135377612858) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332689952801) (lf 7969714092754625363980) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8412670172889455689804) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 972858889278717972) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 11543863340))))) (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 8412724189696705167388) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 9150566957436944203852) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 693636811356061718) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 900822189384204346) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1053965465221333032) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 6124985639985762959368) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 7305676353091263610912) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8412616117599299239990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 828737103596027912) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326245) (lf 7453376409769309945894) (lf 3326245) (lf 3326245))) (node (node (lf 88521223348365) (lf 136352864600136) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8265042170506912530496) (lf 5033730115) (lf 5033730115)) (node (lf 15101296856) (lf 972854491231846412) (lf 15101296856) (lf 15101296856)) (lf 3440987))) (node (node (node (lf 1204359) (lf 85771235426332) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270217) (lf 9150593983432754987092) (lf 14564270217) (lf 14564270217)) (node (lf 15906676941) (lf 7305739397988488773654) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 1035937874518523976) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 7379562415175108132908) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 6789077433839769534472) (lf 14430150867) (lf 14430150867)) (node (lf 16510730430) (lf 891803990382395428) (lf 16510730430) (lf 16510730430))) (node (node (lf 10182981046450943836164) (lf 15301640232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576115755) (lf 8265123229802647207990) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930389) (lf 8781541966586139164680) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 7305739412282139934768) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 125358956118106) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9150548936441364922432) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 7969786150348663422988) (lf 15504007331) (lf 15504007331)) (lf 3408231))) (node (node (node (lf 2483134469) (lf 109960223064104) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 1008911876090232872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058123378647646346) (lf 8412724223781565628506) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943847) (lf 720660608143589402) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302673) (lf 1035944471588290644) (lf 1302673) (lf 1302673)) (node (lf 12416606357) (lf 8043735273822407524396) (lf 12416606357) (lf 12416606357)) (node (lf 119311307530389) (lf 7305631303900850290696) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260681) (lf 101160438923300) (lf 3260681) (lf 3260681))) (node (node (lf 963857191810515078) (lf 116560447045686) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576148527) (lf 7822320309438543102010) (lf 34638576148527) (lf 34638576148527)) (node (lf 120960977617098) (lf 7305577262904345001996) (lf 120960977617098) (lf 120960977617098)) (node (lf 3277119) (lf 882806687403638840) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516225552) (lf 954848888546983964) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840311429) (lf 8633995070778330677320) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238163494748198) (lf 6125012668180596998164) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391859))) (node (node (node (lf 1237127) (lf 918828891312324652) (lf 1237127) (lf 1237127)) (node (lf 129754184655018) (lf 963886874261880872) (lf 129754184655018) (lf 129754184655018)) (node (lf 990904631520952460) (lf 5460866824533992112136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 828746999200677914) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 9150638997438796218412) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 747672310303211528) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227927) (lf 8781415882289246978086) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 116561118134336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356228145) (lf 9150548933142830039098) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332690034775) (lf 7231817308207136849932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342667) (lf 107758448410692) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 8265006121918684200988) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 8486484168583169130568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 7305658332095684329492) (lf 1892581) (lf 1892581)) (lf 9060024331)))) (node (node (node (node (lf 286731) (lf 14228185172) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 9150620974244193681436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 8486529206778466173004) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071986469458690250) (lf 765694402843934742) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1269899) (lf 1008911878707740736) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1117018059967332392) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 7305577260705321746440) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693419988264353848) (lf 7305739403486046912544) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10403094675) (lf 128653330300956) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 8265060179407863906358) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769431) (lf 7305766411889671651336) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 7969903258232626429990) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084564) (lf 117661971955796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6644359235) (lf 9150485886046581620800) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 7453232280287582666764) (lf 1859683) (lf 1859683)) (lf 3162463))) (node (node (node (lf 1335435) (lf 954848892238331932) (lf 1335435) (lf 1335435)) (node (lf 31339370061861) (lf 1008906378532012072) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829174300739) (lf 9150621005030519259220) (lf 58829174300739) (lf 58829174300739)) (node (lf 13503516619794991923246) (lf 7969876227838769135638) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980976582794) (lf 954875280517398604) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460881) (lf 9150449846254446313516) (lf 12953460881) (lf 12953460881)) (node (lf 14698602707) (lf 675614716265152520) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 828755793682972708) (lf 3162371) (lf 3162371))) (node (node (lf 10537312389) (lf 100067101294636) (lf 10537312389) (lf 10537312389)) (node (lf 1414164371814563866) (lf 8486511180285328752694) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008925627905638600) (lf 1071931485487497224) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3408183) (lf 7305793455477668479024) (lf 3408183) (lf 3408183))) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 8486511185782886891584) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7453367388276404027404) (lf 1876069) (lf 1876069)) (lf 3359083))) (node (node (node (lf 9463472261) (lf 112159514787880) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 918844280247222312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 9150612001129799385178) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 6272640667264605274138) (lf 1958125) (lf 1958125))) (node (node (lf 1433739) (lf 981902375571374166) (lf 1433739) (lf 1433739)) (node (lf 1507476) (lf 9150539918246993887276) (lf 1507476) (lf 1507476)) (node (lf 121510599237781) (lf 765686706262540296) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 108857020432420) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 8412616119798322495546) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410617757850) (lf 666609716973174796) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457347) (lf 909828285167910968) (lf 3457347) (lf 3457347))) (node (node (lf 123708011454623) (lf 6715389547731715719196) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 8265096218100487585864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 7231817312605183361044) (lf 16577847527) (lf 16577847527)) (lf 3539315))) (node (node (node (lf 9740061023700435124228) (lf 1026915282369413164) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 1035944469373550632) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 630578717038575624) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147495) (lf 7969876230037792391194) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 1053967666459263076) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 7896044233139708969014) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 7231889363602151653384) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195163) (lf 7453277330577507614758) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 8486511182484352008250) (lf 4362477601) (lf 4362477601)) (node (lf 12913153249393488019486) (lf 7969687071156861091852) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211601) (lf 972886377069412422) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 7896107269240841109532) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8634085142770878251080) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876169) (lf 7305793440084505690132) (lf 1876169) (lf 1876169)) (lf 123154362793995)))) (node (node (node (node (lf 548899) (lf 15033171975) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 864785690750451752) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 9150639015030982262860) (lf 13490512069) (lf 13490512069)) (node (lf 1071985919098699946) (lf 7231871356900223533078) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 42334217707533) (lf 918844284475113544) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583343) (lf 7379517379178834346028) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 666607517949919240) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 136905708208312) (lf 882793493264105504) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12013723795) (lf 12482723880) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404392) (lf 8043735279319965663286) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 66526426865737) (lf 882780299124572168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162411) (lf 7969786166841337839658) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 128657088397396) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 9150503900445091135552) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 7305676342096147333132) (lf 6913024067) (lf 6913024067)) (lf 3514795))) (node (node (node (lf 1597603) (lf 1026906486276390940) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 963872580610506792) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 99740291233317385788735498) (lf 9150566962934502342742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 909809593470238742) (lf 16040943847) (lf 16040943847))) (node (node (lf 253963) (lf 1035940071326973963) (lf 253963) (lf 253963)) (node (lf 1499315) (lf 8412616112101741101100) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 693629111821877256) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 972870983906312228) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 117659287601196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 8634103147273783115830) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454554312) (lf 5903624713299868942348) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3359035) (lf 7969885249331675054128) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 128658162139236) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 9150620994035402981440) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848296484) (lf 7969885229540465754124) (lf 195719848296484) (lf 195719848296484)) (lf 3506539))) (node (node (node (lf 13221601413) (lf 119856096297000) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1026930672914726952) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 8634103170363527299168) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15973843120) (lf 747682206847385626) (lf 15973843120) (lf 15973843120))) (node (node (lf 1695879) (lf 1026940568519524363) (lf 1695879) (lf 1695879)) (node (lf 31339772698647) (lf 9150566939844758159404) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679573217428) (lf 891787497707962376) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211535) (lf 130849266335780) (lf 3211535) (lf 3211535))) (node (node (lf 102815008792731) (lf 116560715481146) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 8265060181606887161914) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 7305586270103599759372) (lf 14832853149) (lf 14832853149)) (node (lf 3162439) (lf 891817185193279550) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454609) (lf 9150359765465805717532) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 6272613642368306118676) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 79174032212100) (lf 918834388870463542) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 1008923970718318632) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 7231754255613330292744) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 765699900402073632) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 1117021359777448042) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 7379562420672666271798) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 6789194527430081380360) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490077) (lf 7453313359374526644262) (lf 3490077) (lf 3490077))) (node (node (lf 18143888187405) (lf 112163608428616) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 8634103149472806371386) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338137) (lf 7231844329804901122060) (lf 6510338137) (lf 6510338137)) (lf 3375445)) (node (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 9150611991234194735176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076801099) (lf 7969885233938512265236) (lf 61030076801099) (lf 61030076801099)) (lf 1105960)))) (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 963864884028997672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 8412697198885266473044) (lf 13490512009) (lf 13490512009)) (node (lf 15906726061) (lf 7453250300183650320406) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91880723694654925561987088) (lf 9150404810258172526636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107603027) (lf 675614713312362504) (lf 6107603027) (lf 6107603027)) (node (lf 2015470) (lf 765703198936973348) (lf 2015470) (lf 2015470))) (node (node (lf 7748434236364146507923) (lf 14227767336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 8265105215404137693238) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 7453376393276635529224) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309867) (lf 7305793452179133595690) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 126458199326806) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 8634031095177303195712) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 6789194529629104635916) (lf 15369789635) (lf 15369789635)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 918839882200645672) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 8486529212276024311894) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958119) (lf 6789122479731647971354) (lf 1958119) (lf 1958119))) (node (node (lf 647215) (lf 1008922873824018516) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 8265060173910305767468) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 6125039683181291503624) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3383707) (lf 891809487940616228) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 102266795671606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 7379562422871689527354) (lf 102816283967642) (lf 102816283967642)) (node (lf 1558297154224275482) (lf 6493920523659648335884) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506491) (lf 972874282844225584) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293661) (lf 136355146301546) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 8043699260418551283784) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1071933684510752780) (lf 1892455) (lf 1892455)) (lf 3309935))) (node (node (node (lf 188423) (lf 128651921014824) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 1008918473160097832) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 9150639026026098540640) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7453250302382673575962) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 1117012563684425818) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161703) (lf 9150593961442522431532) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775721031) (lf 6494001586253917896712) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 7231889380094826070054) (lf 3326223) (lf 3326223))) (node (node (lf 120409073885339) (lf 126456320278586) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 8412670162993851039802) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 891820484667686980) (lf 3293511) (lf 3293511))) (node (node (lf 8265006124671624773776) (lf 8264961085922410414108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687899719) (lf 8634040106774604464200) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 720657309608706068) (lf 135805726941351) (lf 135805726941351)) (lf 3219847))) (node (node (node (lf 109960827576454) (lf 1008906381418037302) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243495) (lf 1053962166686400552) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 7969624018563054534664) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 6272640670563140157472) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 7527172402059630149686) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 7969786148149640167432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244321) (lf 7305793449980110340134) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 123158724870216) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194036617376) (lf 7527172407557188288576) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510288977) (lf 765688905285795852) (lf 6510288977) (lf 6510288977)) (lf 3490133)) (node (node (lf 10773096719422698307588) (lf 8412670146501176623132) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453701) (lf 9150539935839179931724) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 81370169344020) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 12214919222))))) (node (node (node (node (node (lf 286725) (lf 13422911560) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 8486511165991677591580) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 8412724216084984234060) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 693636812295585814) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 1035930175722176523) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1117015860944044072) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 6493920521460625080328) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 7969759139746015428640) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 8633977046484216512566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 7969822176946659196936) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162407) (lf 891803991053746214) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 123158993305676) (lf 121506840682645) (lf 121506840682645)) (node (lf 6644342851) (lf 8412616123096857378880) (lf 6644342851) (lf 6644342851)) (node (lf 15101296800) (lf 6272640659568023879692) (lf 15101296800) (lf 15101296800)) (lf 3473755))) (node (node (node (lf 1335431) (lf 819740903416971292) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 918834384642424872) (lf 31339370061863) (lf 31339370061863)) (node (lf 972888033719779464) (lf 8486529211176512684116) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676909) (lf 828744800177422358) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 1035937872303685643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 7527136367765052981292) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 7231799291609604079624) (lf 14698586323) (lf 14698586323)) (node (lf 991329) (lf 909818389160312868) (lf 991329) (lf 991329))) (node (node (lf 1243039678052057092) (lf 15435874344) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638576050203) (lf 8412697182392592056374) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 909801896888844296) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 7969822198936891752496) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 128657491050586) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 8265123235300205346880) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 7231952416195958210572) (lf 15772442819) (lf 15772442819)) (lf 3424615))) (node (node (node (lf 4630618117) (lf 109955994943499) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 1026926274868150312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 8486511200076538052698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7969714100451206758426) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433745) (lf 1035944469373550603) (lf 1433745) (lf 1433745)) (node (lf 1507506) (lf 8265096202707324796972) (lf 1507506) (lf 1507506)) (node (lf 121510330785941) (lf 720650712538939400) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293449) (lf 972878680487821348) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 117659958689846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96111964126363120197550110) (lf 7896107285733515526202) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120960977617050) (lf 7453151215494289850380) (lf 120960977617050) (lf 120960977617050)) (node (lf 3309887) (lf 7969876246530466807864) (lf 3309887) (lf 3309887))) (node (node (lf 10625756967207516209168) (lf 963856087935942684) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125908377182341) (lf 9150503904843137646664) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 6272586620770541846548) (lf 16040911075) (lf 16040911075)) (lf 3424627))) (node (node (node (lf 1368199) (lf 954857688062918700) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 981901273039798312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062962225558880396) (lf 5534653800828964536328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 828747000140202010) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1117015862219309152) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 7379535399074901999670) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 7969741112153366380552) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 6789194543922755797030) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539944263818) (lf 117660629778496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356228129) (lf 8265123232001670463546) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332690001951) (lf 7305604284502109274124) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457357) (lf 8781623064364780814404) (lf 3457357) (lf 3457357))) (node (node (lf 2885984291) (lf 9150449837458353291292) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 8634058121173113978952) (lf 118210990497987) (lf 118210990497987)) (node (lf 2040039) (lf 747678907372978196) (lf 2040039) (lf 2040039)) (lf 100064618266635)))) (node (node (node (node (lf 548875) (lf 14362402902) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 9150638988642703196188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 9150611993433217990732) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458690218) (lf 882787994900398102) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1400971) (lf 1008911878976176192) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1053968763756265512) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 7453151213295266594824) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130777) (lf 7453313356075991760928) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 8412634131997808754742) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 7969849198544423469064) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 972868784883367974) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489084556) (lf 123159530176596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97322144410151951708749891) (lf 7822338327135587500096) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913040483) (lf 7969741114352389636108) (lf 6913040483) (lf 6913040483)) (lf 3277151))) (node (node (node (lf 1597579) (lf 981870490002604060) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 1116992771199516712) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 9150639019429028773972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493627121710) (lf 7453376400973216923670) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 7527046286980775231620) (lf 981896878281670732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864788446912544912) (lf 7527172396562072010796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 7969669054559328321544) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 855777391849848868) (lf 3187075) (lf 3187075))) (node (node (lf 14295474325) (lf 105564659515436) (lf 14295474325) (lf 14295474325)) (node (lf 1414162721943142426) (lf 8634085132875273601078) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117015867454570708) (lf 8781623031379431981064) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3424567) (lf 882802289357127728) (lf 3424567) (lf 3424567))) (node (node (lf 12819112095) (lf 128657893703776) (lf 12819112095) (lf 12819112095)) (node (lf 97926681079912863791333380) (lf 8634085138372831739968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542276) (lf 882782498147827724) (lf 195719848542276) (lf 195719848542276)) (lf 3391851))) (node (node (node (lf 10000343173) (lf 116557292929064) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9150621008329054142554) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960177) (lf 7453232287984164061210) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695883) (lf 1008923973335646294) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 9150548925446248644652) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 792708304429416456) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 972886377069330468) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 8486403096093294919738) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 8781316788803793485836) (lf 15101305051) (lf 15101305051)) (node (lf 3178821) (lf 972878680488017976) (lf 3178821) (lf 3178821))) (node (node (lf 106113677893777) (lf 7379472334386467536924) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 8412670170690432434248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 7305604288900155785236) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 1035922481624170540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 1053958868151468072) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 6272523563778688778248) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 891797393983979546) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 1117018061242564708) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 8264979114614571089974) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 7305676339897124077576) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244315) (lf 7969786164642314584102) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 8634085135074296856634) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913148743045081579550) (lf 693631314737446924) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244369) (lf 108857960038470) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 8265042150715703230492) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 9150593976835685220424) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040009) (lf 882786896194338836) (lf 2040009) (lf 2040009)) (lf 126452897726475)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033491552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 900814488306286632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 8265105231896812109908) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 7305658333195195957270) (lf 1941739) (lf 1941739))) (node (node (lf 42334217674757) (lf 954873081494143048) (lf 42334217674757) (lf 42334217674757)) (node (lf 1450033) (lf 7822239236948668891180) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 8781316786604770230280) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941725) (lf 7969876233336327274528) (lf 1941725) (lf 1941725))) (node (node (lf 14161207443) (lf 12885426216) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058732695592) (lf 8265096208204882935862) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 66526963769417) (lf 7969876220142187741192) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 7453313361573549899818) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 136353669906516) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 8043735284817523802176) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 7453250294686092181516) (lf 6913024035) (lf 6913024035)) (lf 3375461))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047514123) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008908577555300392) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8412724221582542372950) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958123) (lf 972859988790345750) (lf 1958123) (lf 1958123))) (node (node (lf 385035) (lf 1053954472319729740) (lf 385035) (lf 385035)) (node (lf 1532083) (lf 8633977040986658373676) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 6272586614173472079880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3350935) (lf 1071950177184858148) (lf 3350935) (lf 3350935))) (node (node (lf 10256777031044682629126) (lf 123156845821996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155454634) (lf 9150611981338590085174) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 666609713080860684) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 891809489551409200) (lf 3391803) (lf 3391803))) (node (node (lf 855771900802187414) (lf 136354743648356) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125907840311491) (lf 9150639008433912496192) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789637) (lf 909804095912099852) (lf 15369789637) (lf 15369789637)) (lf 3539307))) (node (node (node (lf 13221666949) (lf 123154362794024) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1053952271081603112) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 9150612004428334268512) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 6494019610548032061466) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 1026940571136852058) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 8412724198492798189612) (lf 34638307680295) (lf 34638307680295)) (node (lf 972894631594852500) (lf 74772159692808) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 118753564753956) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 117660227125306) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 8633995063081749282874) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 675616915288408076) (lf 15101305045) (lf 15101305045)) (node (lf 3211591) (lf 7453376426261984362564) (lf 3211591) (lf 3211591))) (node (node (lf 864779649745649808) (lf 7379517370382741323804) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 47833655337027) (lf 8043744296414825070664) (lf 47833655337027) (lf 47833655337027)) (node (lf 15503777959) (lf 7010483405318030360596) (lf 15503777959) (lf 15503777959)) (lf 3473785))) (node (node (node (lf 900799099506311300) (lf 954863185621057590) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 1053959967663112232) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 7305541231908302716936) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 792721498568949792) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 10469310492) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 7896071254737473241142) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068102) (lf 7231916385199915925512) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522845) (lf 828753596270444582) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635340) (lf 116561655005256) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115624272048) (lf 9150611983537613340730) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 7305631306099873546252) (lf 53332690018337) (lf 53332690018337)) (lf 3391829)) (node (node (lf 1017911383730471075) (lf 8265060165114212745244) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8486466157489772093574) (lf 8634112164368642523208) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61030076604459) (lf 891794096388620308) (lf 61030076604459) (lf 61030076604459)) (lf 327691)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1008900880973791272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 9150566961834990714964) (lf 14564270277) (lf 14564270277)) (node (lf 1941733) (lf 7305703369191469744150) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017446539126980612) (lf 1008916274136809483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 7822257251347178405932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933443) (lf 6124994647185017716744) (lf 5704933443) (lf 5704933443)) (node (lf 16510730430) (lf 792724797103849508) (lf 16510730430) (lf 16510730430))) (node (node (lf 1220629) (lf 14362001448) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 8412679167994082541622) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509769) (lf 891787498379329544) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326251) (lf 882798990822244394) (lf 3326251) (lf 3326251))) (node (node (lf 2080595991) (lf 128657222615126) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 9150539929242110165056) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7010555458514021908492) (lf 15369789603) (lf 15369789603)) (lf 3506533))) (node (node (node (lf 2483101701) (lf 94567328481320) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 954868679756480552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 9150611998930776129622) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 7010483408616565243930) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590002182) (lf 1008922874092453972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8633995055385167888428) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 6272613635771236352008) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 909823886718533668) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (node (lf 855786745484361882) (lf 8265006138411358617658) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558295504352788506) (lf 6789068428839538032652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 8781623053369664536624) (lf 3522875) (lf 3522875))) (node (node (lf 10625612834976808796176) (lf 774704900767809564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 8265060189303468556360) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 8781623033578455236620) (lf 61029808136231) (lf 61029808136231)) (lf 3342703))) (node (node (node (lf 319495) (lf 128652189450280) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1026932871938015272) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 9150621013826612281444) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 765696604417376282) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1026943869671735392) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 9150611975841031946284) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 6789149491433807593480) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 7453250308979743342630) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 136351925076026) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 8634031091878768312378) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 6493947545257412608012) (lf 14832803997) (lf 14832803997)) (node (lf 3342663) (lf 8781541999571487998020) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453079184) (lf 8412535038512355262492) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98530627489893313900199942) (lf 9150548940839411433544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 7969714097152671875092) (lf 131407143297191) (lf 131407143297191)) (lf 3416479))) (node (node (node (lf 109960827576452) (lf 1026920779659116598) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 1117012562409111592) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 5534689829625983565832) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 6494001599448057430048) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 7896107283534492270646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270018969750) (lf 7231952413996934955016) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3277089) (lf 7453367402570055188518) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682651) (lf 125357748158536) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115221553312) (lf 7822320312737077985344) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287299617) (lf 855760899175383052) (lf 53332287299617) (lf 53332287299617)) (lf 3490135)) (node (node (lf 88255274378863047984037892) (lf 9150539909450900865052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 8043744298613848326220) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545428901930) (lf 5903651740395191353366) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12214951990))))) (node (node (node (node (node (lf 548869) (lf 13691314252) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 9150593952646429409308) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 8486511192379956658252) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 7305631311597431685142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 1053944576715079738) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 1035953265466703912) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 6789068426640514777096) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 7305703374689027883040) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 9150485880549023481910) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 828737104535552008) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211559) (lf 7969885243834116915238) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 128656551526476) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 8486403099391829803072) (lf 5033746499) (lf 5033746499)) (node (lf 15101264032) (lf 6789149493632830849036) (lf 15101264032) (lf 15101264032)) (lf 3490139))) (node (node (node (lf 1597575) (lf 900805696709787676) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 963870381587218472) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 8634103163766457532500) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7305793441184017317910) (lf 15906480301) (lf 15906480301))) (node (node (lf 7526974222789667537028) (lf 1053952273296474184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460909) (lf 7822284272944942678060) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 7305586267904576503816) (lf 14295916739) (lf 14295916739)) (node (lf 991297) (lf 972868784883023908) (lf 991297) (lf 991297))) (node (node (lf 10537312403) (lf 15704342568) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629418) (lf 9150566945342316298294) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930377) (lf 972852292208951304) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309873) (lf 7305766433879904206896) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 136354072559706) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 9150566950839874437184) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 7305766414088694906892) (lf 15772442787) (lf 15772442787)) (lf 3457383))) (node (node (node (lf 2483200005) (lf 109960491499560) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695816810634) (lf 1053947873035026472) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1679437) (lf 9150593986731289870426) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 765696601867190298) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 1695889) (lf 1695889)) (node (lf 12349489300) (lf 8412670155297269645356) (lf 12349489300) (lf 12349489300)) (node (lf 117112149942421) (lf 7969714090555602108424) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 107757508788260) (lf 3326217) (lf 3326217))) (node (node (lf 963870386419851398) (lf 123157516910646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11732417495893935505438) (lf 8043681238323460374586) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120960977551514) (lf 666609716033650700) (lf 120960977551514) (lf 120960977551514)) (node (lf 3350935) (lf 891813886658396216) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910173) (lf 1008892084880736284) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167502018) (lf 7896161336625625464904) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007367) (lf 6789095454835348815892) (lf 15504007367) (lf 15504007367)) (lf 3473779))) (node (node (node (lf 1630343) (lf 954857688331354156) (lf 1630343) (lf 1630343)) (node (lf 129753983303820) (lf 1008922871206674472) (lf 129753983303820) (lf 129753983303820)) (node (lf 1062970472097464460) (lf 5682227753418909384712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 135255098540210) (lf 7305793443383040573466) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214731785) (lf 1035953265466703883) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 7527109351664846848054) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 6494019600652427411464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 7231916401692590342182) (lf 3293463) (lf 3293463))) (node (node (lf 8043618171440365453450) (lf 119859653066816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 9150566947541339553850) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 7453178237092054122508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490125) (lf 909835981749305414) (lf 3490125) (lf 3490125))) (node (node (lf 2886000675) (lf 7527172387765978988572) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 8412724213885960978504) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892553) (lf 792714903646765076) (lf 1892553) (lf 1892553)) (lf 112159246352395)))) (node (node (node (node (lf 286739) (lf 14362435670) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 819749693805658152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101460473106039078920) (lf 8634112166567665778764) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1071986469458493610) (lf 82468741087254) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1663115) (lf 1035933474257109003) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1117019159478976552) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 666607517010395144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130745) (lf 7305766425083811184672) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 11543085096) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 9150503894947532996662) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287332425) (lf 7305793433487435923464) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326247) (lf 972868785286086694) (lf 3326247) (lf 3326247))) (node (node (lf 990878240020267148) (lf 125358553464916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 8043699256020504772672) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 6789167508031340363788) (lf 7181475939) (lf 7181475939)) (lf 3318163))) (node (node (node (lf 1335443) (lf 1008892087498440732) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 864793387331960872) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291179273090748661770) (lf 8265123247394833252438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1648378493358686254) (lf 891795194960723990) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 385041) (lf 1008918476045942860) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 7896107278036934131756) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 675614717204676616) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 882798990016725028) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 109962706092076) (lf 14295408773) (lf 14295408773)) (node (lf 105015911276715) (lf 9150593966940080570422) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117012018962530504) (lf 5534689831825006821388) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522871) (lf 7969876242132420296752) (lf 3522871) (lf 3522871))) (node (node (lf 10671579287) (lf 136354475212896) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943859833552900) (lf 9150593972437638709312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 195719848542244) (lf 7969876222341210996748) (lf 195719848542244) (lf 195719848542244)) (lf 3441003))) (node (node (node (lf 13221568645) (lf 117656804573224) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 981894675969933352) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9150639022727563657306) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 747682205907861530) (lf 1958065) (lf 1958065))) (node (node (lf 1302663) (lf 1035945568885194763) (lf 1302663) (lf 1302663)) (node (lf 34638441930791) (lf 8265123224305089069100) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 828737101985251336) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 1071965570347876388) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 105565599039546) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575607) (lf 8633977048683239768122) (lf 12953575607) (lf 12953575607)) (node (lf 14832853205) (lf 5682272791614206427148) (lf 14832853205) (lf 14832853205)) (node (lf 3293509) (lf 7305793463174249873470) (lf 3293509) (lf 3293509))) (node (node (lf 123705863938193) (lf 8264916049926136627228) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 8486457146985404858440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 693635711844433940) (lf 16040911015) (lf 16040911015)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 1116987274916986924) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1117009263874179112) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 6493884492663606050824) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 1071941381092261914) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 1053968763756265483) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 8412553067204515938358) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 7969759126551875895304) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277083) (lf 7231952430489609371686) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 128655746220096) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 9150593969139103825978) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 6272613637970259607564) (lf 1843297) (lf 1843297)) (node (lf 3293521) (lf 111056983294026) (lf 3293521) (lf 3293521))) (node (node (lf 15235080355) (lf 8412616103305648078876) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 8486529204579442917448) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136354878750920) (lf 7969876226739257507860) (lf 136354878750920) (lf 136354878750920)) (lf 10470088732)))) (node (node (node (node (lf 1106053) (lf 15033171979) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 918828887084204072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 8412679184486756958292) (lf 14564270279) (lf 14564270279)) (node (lf 15906726117) (lf 747680006884605974) (lf 15906726117) (lf 15906726117))) (node (node (lf 42334217805837) (lf 963880280480464968) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605737) (lf 8043600165833586163756) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 5682272789415183171592) (lf 1728595) (lf 1728595)) (node (lf 1933532) (lf 891800692518862880) (lf 1933532) (lf 1933532))) (node (node (lf 12013756563) (lf 13422362664) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 8412670160794827784246) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 882780300064096264) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 828755796233224234) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 123159664394326) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 8265096213702441074752) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 765688907835981836) (lf 7181459523) (lf 7181459523)) (lf 3391845))) (node (node (node (lf 1089541) (lf 1035913685531148316) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 1116994970222805032) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 8486511197877514797142) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 6125039693076896153626) (lf 16040943823) (lf 16040943823))) (node (node (lf 385031) (lf 1117004867103031372) (lf 385031) (lf 385031)) (node (lf 1466531) (lf 9150485875051465343020) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 7305604282303086018568) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 828759092217905188) (lf 3514795) (lf 3514795))) (node (node (lf 10256777044238822162438) (lf 126455380754476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104466155454618) (lf 9150620988537844842550) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440955) (lf 7969903263730184568880) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 128658296356966) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 7822338331533634011208) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676933) (lf 8781559983183671934988) (lf 15906676933) (lf 15906676933)) (lf 3260783))) (node (node (node (lf 1105927) (lf 123154631229480) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 954875276826345512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793849541) (lf 8634112177562782056544) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 6789167515727921758234) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 1035947767908483083) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 8486511174787770613804) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 972852292208590856) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260687) (lf 6494019617145101828134) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 123157785346106) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 9150503897146556252218) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 693631310845132812) (lf 15101305037) (lf 15101305037)) (node (lf 3227975) (lf 891820483728162884) (lf 3227975) (lf 3227975))) (node (node (lf 1008894837821505680) (lf 7527091322972686172188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 47834058006599) (lf 8265105225299742343240) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 7231844334202947633172) (lf 131407143526567) (lf 131407143526567)) (lf 3506553))) (node (node (node (lf 900799099506311300) (lf 981884783653765174) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 1117010363385823272) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 891800691847495712) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 8265006136212335362102) (lf 135802505322663) (lf 135802505322663)) (node (lf 972895731106496662) (lf 7305703361494888349704) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178785) (lf 7969822193439333613606) (lf 3178785) (lf 3178785))) (node (node (lf 1279038238836817932) (lf 117661166649416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272032) (lf 9150620990736868098106) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510338129) (lf 720652911562194956) (lf 6510338129) (lf 6510338129)) (lf 3424597)) (node (node (lf 24741763391493) (lf 9150503880653881835548) (lf 24741763391493) (lf 24741763391493)) (node (lf 8486466157489704943750) (lf 9150639012831959007304) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 58830516477995) (lf 909808493958610964) (lf 58830516477995) (lf 58830516477995)) (lf 1138728)))) (node (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1035922479140667432) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 8412724220483030745172) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941709) (lf 792716003158392854) (lf 1941709) (lf 1941709))) (node (node (lf 95118293082253) (lf 1008916277022687304) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681310224) (lf 8264979109117012951084) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107619411) (lf 6272568599774962565128) (lf 6107619411) (lf 6107619411)) (node (lf 2015422) (lf 828753594659684388) (lf 2015422) (lf 2015422))) (node (node (lf 46731190509587) (lf 14630469672) (lf 46731190509587) (lf 46731190509587)) (node (lf 136352328261814) (lf 8486466144289054965814) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930391) (lf 7969885227341442498568) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522861) (lf 891806190077001770) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 136353804124246) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 8265105220901695832128) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 7305703363693911605260) (lf 15772475619) (lf 15772475619)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 100059182333963) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 963875879145439272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 9150621006130030886998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958095) (lf 7231844337501482516506) (lf 1958095) (lf 1958095))) (node (node (lf 1187979) (lf 1026937272333533268) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 9150503889449974857772) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 6493974564656153624584) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 972874282441244708) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 9150449853951027707962) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 7010429357724455305228) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162431) (lf 7305766438277950718008) (lf 3162431) (lf 3162431))) (node (node (lf 10625756950164884652048) (lf 819740897712603164) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377247941) (lf 8412634141893413404744) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219142) (lf 5682272796012252938260) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3482023))) (node (node (node (lf 581639) (lf 136348770959400) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1053954470104891432) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 9150639028225121796196) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 7969786158045244817434) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1035951066443415563) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 8634112148975479734316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 7231871349203642138632) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 765703201487142950) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 9150539925943575281722) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832738461) (lf 6789095450437302304780) (lf 14832738461) (lf 14832738461)) (node (lf 3457353) (lf 909834882237677636) (lf 3457353) (lf 3457353))) (node (node (lf 1008911880453062800) (lf 9150404801462079504412) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217785703672605851654) (lf 8265123239698251857992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 891794094777729044) (lf 135805189808295) (lf 135805189808295)) (lf 3383707))) (node (node (node (lf 1138699) (lf 1026920779927552054) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1026943867054456872) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 5682263782215928414216) (lf 7449731143) (lf 7449731143)) (node (lf 2023639) (lf 7305658338692754096160) (lf 2023639) (lf 2023639))) (node (node (lf 792721505079361672) (lf 112160655638556) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653869361651925158) (lf 8043681236124437119030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 7305739390291907379208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195173) (lf 882796791798988838) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 126457259802696) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 7896107289032050409536) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 882782497342259212) (lf 6510223393) (lf 6510223393)) (lf 3359067)) (node (node (lf 10773348921001831055364) (lf 9150548916650155622428) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 40136939708425) (lf 9150548943038434689100) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 693636808403271702) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12483387450))))))
set_option maxRecDepth 524288 in
private def p27308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x912123c08d048d0926046824887e3019c1f8414180c605020a3c063028d0526031814880f7018403d40a78112029a052c089014902ae04480aa828b018c0a2414380c6050a03bc06100ed058e045816282c3022c0b041678116059a1f9c06707e50fd603383f487df019c1f74f9b872e3e6a03ac04f00e93dce0328f728e47060c39141bd837a01aa83ec1ab1ff3018c7fc45a58b4a00d2360c6c10f9a1c9414f502b81d240aa391c0f50112029c0528f7f03ad1c6e03181ab02811c5613880ed06ce0a6a367c23f0e2a1c6c3ed878f0e461b3c14d809906c241f27f0c06303563f82249c76909251bbe04186eea11b160434b43f780ce0fda845c6e30e811bbe0a886ef0481422634885308e3318d435046ef8e321bba3a2c78f0e89421e169870c8e131c243e68740a10b197434f47638e8e1d8a840c065210140de0d580da9f0740dc12046d7811a3e0a05ec6d701793fee02580611ff51c1622580e50e092ff62728bfc80e7009400e80728d6b1ad404e4fe19fc20502841c06302863f8600d8fe080fb013c03e50818b9e085a83fc7530d791ace02c80870d66417283ec16b03a941ee3e187a2a0f31da42bb8494a0ef0e1c82b5015a02a02f27f3c2751fcd1d863ed8760a0eb023414080da8883023c22046d180b202f436887d90d7a01bc0028fa8a0e70aa406d50718aee15a2837c14d0fe1405e05e9017026911160478444a0db019414180daa0d710242475067833e020c833506985b21c32833c10705b240b2832c03901391b6605e86d920c71e3c3dd862ea0c340bc38b505d88de01641c3905ca0bf016482ec40307bd1b5605e86d5205e01ba36dc6db0179416e2668532a0b3016409a50578bea10ca36ec5790db9415636880bc9fd7093414e4fa99fd608323eecfa9053d1f0e3ee87c30cb1414e02c8223007a01aa828c2a706f1413e8178724a09b3f94038504b81ce089c137870ca03f0d9c14f4ff78af21252386c059203e1e3c386820b001e00147fb501f80b21b14373901ea02b405410747438f721d0a7ffc0bd1ffe070a824c24d0559401600a80bd200a1aba823c78f0e353e1e2bc8f86a06304247f6475d8e8e1d7235ac6b501791b4e36980bc9f0f11cc36ec0bd092a3e1c36841218dba04820ded0310379411681786cca087127c2b1853a847b021411e47358fba1cd2820c05901ce065c0de81330dc61bea38cc7b90e3140fe030804d1fc1406e030901aa07b0a0c10a46b78d6e1dea3c0c7dd0f0140ee36c80bc8eeb1f743ba501b81f6406a81cc1d106f13f8e07a8fe28dbb1b743ed86be9fdb018c0d98feca06f02f480287148e271f64389503583ce16f410850338f9a1c22818c6fb205f1f34360502b80ba089c815502d80b602f480b813a8e671f7c399502b807601aa365c7db0d951c86390829c9f8b19647e28794a0531f6c38a5015a02a1c22811c1d106f9404602e90228e0b06540b780bd01361ad636887d90d911ace3ae80bd0d6a1b6a356c7050e1a1ab435986bd0eb64042813c6d501794046808806e8eaf1f343ab50258e1a1e3c3ad502383ce0832810c1072025407e03580030265407604c829b0d961f6c391501b809a01ca80cd0170179404e80980bc8dc71f3437150178dc640563e686d4a0271b5c7d181328e4f1acc3935011800e0f7a7f1c08903063f8a36fc7d90dbd403e02d803d01ce40360358fe5817a3f9435e500b8f721bba7f9cff30e0940260ce8132a00f1f6438246eb8fb61baa3a9c7d90ea540163ed86d2a00706f4800c0bd1fff3f9437b4165811605927fec0c305593fee07980729ff304240a046e58dca1ee43854ff7826601ac7fac6df1fe71f6435e46f982421be47f8c7db0db93f163ef87c09eef3ddc7e287ae9fd302347f44fef8d661c323d6c7dd0f593fb617481409fd71c3405e86b30db13fa61458246883f107c03c4fe783ce082a390c0bd0e423f963ec86d09fc70144052407980c201e27f0c0f900e505a604581688e5f18ec34e43b98772156c26846b98d721cba28dc51b0d251f5e0f681ef0ccd1ade35b87d689cf19c41ed84e69fbf0acc1634fdd8cf60c6c3494fdb8946146c09684d28e531f7c3944fd9893612ea7ebc5510d2d1f163e286588eef1f4c3bb4fd58cee1a727e9c6770c7e1a723bfc64f06e91aee35d877f0a713f4629d83291f9f1e1c3c9873a9f9b1dcc7e5c7df0efd3f260e885889f8f14ec32c87831f8b1f4c3e24fc3866e0ce415f82449f833eec3334fbf85560a8c06d4fbd8c961a5a7ddc02f006216a27dcc28b04853ede14482449f6b126425c4fb3803600c41e44fb19b5e09547974faf869a0cda7d6c55703b2075c0d6837489fb0e5c27e4fab811e120c1cb84449f531c143ec87208e7f1f6439f4fa7818e035c0eb4fa58eb23e8e3dc86e49f430fc47cfc5c70ba2199a7cec2b505893e6e033848307dd3e6634885329f2f043c25a4f958aae119a7c9c65b0cc213e27c8c0f91f1f0184039407581f2018420f80748f171f643c541df8aae11aa0ecc1df018607627c6c6270d2d3e2e33b86929f13018421080769f0f1f643b444fd811e120c21e44f789fa197427b4f858abe1a5a7c1c28d048d3e0621485fc8f2f1f743cb4f7f8c4e3df62ab86969ef710a429e4f798bba3dca7bbc58f0cb112a625384a900693dd61588341064d3dce0f582890439) (q (ReplayFast.packedGroup 6 0x35b46b284e50286353a195c4b30cba1a6c31f86410d3e15040d881cf02c20ccc2c291131b2905d622988df11661fb403f8083010e44744628175106a445c46b832b039e1a82195c33f02ea20d422988df1166020c042854502b62214473832a839f190431f81cea23f190406d417588a6237c459817508a6237c4598696a23b114c46f88b3223a114c46f911f0d3618fc32088b30fda01fc0e7c5850393073c0e480daa23f197c22988df116623bc88ec83502ea1a5a447c6a7111d05d60418081223a1ed437a8175036e1612477c12d0591239e22988df1166447c39c48b38106021c2a6855511ae445c462488f911e020c042833f06560d3444248a58eca1e123c3c2a70ca5114e890845311de15fe31a869a88a7229434b88e70f661e1c04180870afe231488b88d70aa6154441a84531165239e35288f1224617a4473457fa242156c2ae88b3106a114c2fe869a88a7020c04380810f6a1ecc37a876702ea15fc22948a5810e020488e861f0f6622cc3b38453091a229435285ed11e1448e04380852235448633b86a511e117f604380850c5218d42fe511f8f621a5c88ec087010a187430a88e711de446e2c785fea233188434b45fd8bfa23ba88bc49b0a79445602e875b0eae3fbc813800b0419444e04480f501b544462a88548a21f0e3c20883eea0f741ec2e0510d80a6029a6d0c0eb01be03a46d0510b87be41fe83f806ea21309c41b38344a20f167c30551058ab20642881d07f00d944062a6855702c6006c05350ff82221c6a87ec4ab0a8543ee0d7811102c143e633f869ca1ef045c15a8160a02303ec7c4c04f1f113f9e0d78140893b068c16c8132824b089c13a81e700b2021401d902b02061af435f86ab200e1c4c7f88fe72022090433982d705b2164c19481250e6e12743d245a782c2059408c85428b4b169c2d250f58c9a1a5a879c55d0d2d43c6340869a85df0b94177839b87360e6433350ef8eba0f727c1c08504ee0c947c144618aae11827f9cff3041943b631f869aa1d7078c0fd50e9856a0cea873c1e320a63fcc10550e58c9e183a871c2b30589438620983f09b6f11d46db50df8052050286ec4cf0d2d436e03181b301b5436633f869ea1af103403690d58d8e1dc424a50d38ca21a5a868c6150d2d3d9e30a8f66a19f3fb4866c01b1f1d432e00c8f8e85d306cc142836d05d20d7a864c615218f18d4307503780c640da862c53502a1430e15690c18c42099a85fc61f1f0942f6098810d05890ee628c84a3077142ee26c8142a173187c34b50b78e1e42d63a3862aa12f415c1e642f985f20bcc333438d871a1d2a7b3c5990c213d7e7af90971ecd41ae8358fe6a16700e403550b1889e026a857c55b09a542b6348831e9f2b0f343118f94a15700cc1e550a58e921b6c35e875d214942a62068070a14f1a4429750a580de001c1ee50a389ca04ea850c73d0cb141de83b835ea13f093405446cf81d209b4042825100721b3a84ec4d90b760fda84dc55b0d2d4266817806ea12f0e3c1f850958ab21a5a090d02b0076048283bc2930d35419e8338140a06b0ba481a44938e92124a835c70b0e620c42833c113058d41960c386968efb1df43e0505f8d72196282cc6cd205e01aa0edc55703b5415e1ca83930ccd41560358ff52011412e22f8696a06b3fb40a38113067640961af8293203f19fc34d501d809a3e3a7fbc26f043e038c02182551fed1c8e3a183488607014439142fd85fa197c1815015a04a0f7a807c4810c5d3fde040901c8d6b020435a4fa980ba3ea27d6c05d20293e860338fa08d6711dc35946ad80be1ab23efc197201d1f6e075906a8fb311cc7fb47d384e2407a3e6c08720ad1f2e04390768f9309ec83347c780be40d23e2c55f1f591efe0cb90588f7b065c82547bb88e2417a3dcc08120c901be02c806e80d70164035406d80b201b2038c05900e1082e02e820a813b020404e423f810a08fa0a8c08302a10f7e02f83de8133020404c442f810e10ba1eec05f07b90f8e02f83e287c3017c1f0421180ba0842106c05d0419083e02e820e8277016c09d413580b604d209bc05b026d04e602d81388267016c099442d810e10b2218c0870861026e040809a848302141204433810e10ca3d2c7d30f891e663e987a48e5b1f4c39647938fa61e6200ac7cd00291d263ec90548d571f64355473d8e921cf238fc7490e3d1bd63a486f48f0f1e4c3c3477d8f261df23bdc7930ef51d9e3c987668de71e4c379438d8f7e0e323d8c7bf0f611e9e3df87a68ecb1efc3b2475f8f7e1d7a3cdc7bf0f351ac63ef86b08f571f7c3d547a18fbe1e823a3c7470f791e463a387908ee31d1c3b847518e8e1d423c7c78f0f751e363dc878c8e631ee439846fd8f721bf2357c7db0d5d1bfe3ed86fe8cb31f2c32c47c18f9219623a5c7c70cb11ac63e08658871b1d2c1c640158d620052357c6af00291aae3558014837b039c02c81bca1270c940cf82770689424602c819501d2089c01d816d0379423e1458635069a092a7f3c05d1fcd4026083805b201140f6032903c9fb715747ed451b8cf2146a7dbc08d1f6d3ee60468fb8887b023c21e40ad811202b2054c08901513de60328f78842b019410a443f811e10fa221c08f08850876032821c8433019410c421780ca085a10dc0650435092e046824a848702341214245811a) (ReplayFast.packedGroup 6 0x17ce2f987f68c1f02340458e470e760dbc70545f3811a023c34a860f011607e47238eb11d6a39242f985af0f3e1c7c12b82950ca51cb66ae86f31c6e0c74410919f0c52210442b802b01960854183808d01161cb40fc8e471d5a3a6c1b7873b104a18ec10388368e5b21fc33782b1064e1cdc39682df040e18ec4744857805600640658215017e0234045833f10ae07e4419887f1f1e35c446a814d1bfe392a6b8c0c9017e153c2a6919d03ae355a42bc0cb0056085400c808d0116391c70588250c9e1cec7c88dd2908300ac0658215011a210442c82b110ae0c9c19f8d7b1c15215e34a87390f621a9442b854d0aae3754429884b1f0221726aec6f30d2a38dc18e8821233e032c0158215049a023c046823b1aba0db48b790e5110220e47248e55233a15546b84e558112022c86f8d609bfb05cc6fe4d5d8de60c744108d5d233e08ec34a8dd51c9346142a68d7091d715340eb46f39c6e0064379837306de3e444758d9d1abb35747244d9d819600ac10a808d011638047258e551cb232d416c8d9c91d700647c8836f06e6032c0158215011a23ac6e987f71ce633641168ed69ce7088c10f8ce69ba7032c0158215011a3a6c7548e0b19963676113884091d70dbc1b98089064a23ac129824f1b3935f6705873b104935ee0fc87f6915b20a40a688ac9abb02240458253049e3572475cd7d04a23ae246cc08f0112119a379ce37063a20848cf86970de6236429a8d7b1aae08ec30a861d0c3e23ac8cb88b49af7032c0158215104a35ec30a88389af70ac4411823b1af60cfc19387370f2618744198dc583f2461a6bdc08f011a3c6430f882891b338dc18e8821233e1a5c37990d11ade20b446c823b1aad35be047808b0a8d355e0468dc51aae05bc0b88dd29aaf3714044808d1a7205b46b7473b811202346bd816f1ce51bce8ce9195017e407401580cb042a022404586f3104a210443b814d0c3e21cc04b873b1aad1bce8ce9195017e407430f86f30ca21854047808d0116468c4118853109621748c9c14d2325465e044808b107221748c2809703f2355a379c0bf203a46748ca861f023a023c04686f306da187430a88b111aa3c6447546f38c3e0de419f86150112022c379823b1072217445a9185012e392439dcd590446319a379c2b1064e1cec379861d10662354046808b029a05dc8cb8e48a34702340fc8e49230a08ec7548ccb044e3a6a8c2d1851071467e044808b233e46862ac81d10319467e35288189c173ab470582d91d354656047808b0a9e46528cec029003204c278cc23b08523c6470d82d91db9466e30e861f0c2a23b445b88f32333163c11d84290bfd465e12a8e549c930224046808b1aae391c1288e48a32b12942a45193847646462148e5aa31f32d41118e4aa31b127c7bd4dff85b2325c1118dfea1bf370c16c8dbf1bfa05cc6a74e378192437a2e2c5c50ccd370e044808b1c6e370c0b98d5884cb1884132518b8f621ce28c4c79b0b5938e60fc912a9b8b0224046808b1ab638e40b98dc4a30f163c2d75185829a23628bec08f0116431e255854a9bab023c04690c69ae31a944704d618112022c6b0917d1baa05c46b84e3d8e6a1caa6b0cd611c79371e044808b1c76357c0b98dc6a3070c3442b5181861a208a446c6a51119224644886a911c945fe33c86929ad305cc0b68d689b9318d43294d619b9205cc6b0517d82da05bc69f4d7982e235e28bdc28903d6085a8bccff5026529a602980a8949b29a452b83a7149945de0f881f30ccd45d633381f3067545ce042826d207545c602e81e30d5543861c790e0a2df03f41b982aca2db16f41f0516b820e405a8b4c43f088a459e2a89120a2cb021c23c87488aeb15d42be8d28a1d7088c87542f383660bcc0a051638ae215aa8b0c1b1066605828afc0fd035a036a7a2cf4508123d328aec48707e9454e03191528bfb12ac2fe515b8b1e16c28acc44b089235028aad155063d455e2c685911665440e88183dca2ab06b40ee851f03aa15642c1515380ce13da83fc4870d3536ee07a8d469b6f11c4201907f07c136d66db8dbb08f636d28a5c6792295454620183e0a29f10342048e2a9b6f11bc6db4d678852359a8a6c5dd0439452e28f84f8a2930a141af51478bea18b28a2c08d0516036a8a1c103020e34c28a0c11702d1405e02d9016a0c3418411e513f84a244f60f3823ca2770a9431380a104c944e613681e5049e08fa89bc0d9018e085c00e8076a26b06bc08881489adb120c6b65019832e406409c513383620ccc145835ea2630ccc7dc512f8cf60c64349512d84be03dc054434b86960aec19a40a38abe028c0c8512b8b1a16ba894c4990a0612ea893c7a10f2944962aa8696a247155426851218956151288ec10b02c141ce25284d09adb0e5c1f848f18b5a0f463c987ae878f0f1c00f83d091cf198c2dc48df8a9e129426948d78eea1e5c2d686570971233e25284d6918b0ad416448b38d0e13fa447c3bb110b128c26a48358946134a3f6c3bf0b711e262cc860a8bfb056c2a245418b3a166c01a4453894a150a195c2a120e505d619581750f121cf434d86a10cee223c478432b82ea1e143d885fc82eb020c0438175092e0cac29e88d68657114c46f81750cba1a6c31f86410d3e22cc3f6807f0106021c0408085096212ac25983f7119e0cac2c281ad2226))) (q (q (ReplayFast.packedGroup 6 0x198433281f4916b0e041fe83dc9163078c457c27d041903ce24790990ed9012e02580f2883f013c20f48ad803e009c016803309521352455c48707e122a606b80c703b9227e0cc83652005224e340869c91031f5c10a487b8a6e054243bc05b034a40ea439c36f066921b6256871d873e199a2f9c275042103ce07980768533017c2de80870bea079c14c90b704190a6614c823f216a1c7214cc2990be618aa435c1d30b0921a62428603073e10fa433c5170b0507260e4882290c71ec43c2486180ca085c01580da90bf0ac40a68fc690bb163c2c88c0a9097192c7ea48478c7620e633e869a906f128c419c6870ccd20c6026807890570ea4413c58f0b59208e2ac858490331a04408c34f0d3d203e2558543101335b427f47f9874e16b239cc58d0b5a11443b3879c8e0b163c47885f88a4f0ae409482c887af014c05643d581120234312826685a31cb403f40959fe601ba03fc7ff0ffa01fc16887f90e0a1fc40fb80950e0a38dc1ea814d1f16022c044885d012e00a400c85230a4e04c41eb85811012023c044802d00323e5423143d587aa153440843d59ade2042168c07f0e0a1ff441181f710de20ec4198e370196023c044808d0056022c45b809705a208ec47986f311b6053442e821d0b3e190c30942d1811202340458d5b029a1bcc46d407f8ffa0ac441181f71c6e023c044808d00fe21bc1ea919511b6119c45b8cb511e608ec2148e1b1b2a3c541688097064e20ec39c855d0d2e1ec48cd44678ab642e21eac82300fe23241ea880f11ca21bc3fe81f71c6e023c044861f08ce15442af88db1076053440c8cb511e52066158808d011608ec72e8e571c0215dc1688fd08e5f19f4397480f811e022c24b849b2222236a1eace3703ee208c3fe807f101e02542f5885f116e2324437802d003223b41e783ab03f20f52407c8b711922394065802d003200ac45483c9042a12341d28eff1c520b4c7a143d59d8238341698ea0847307e42d9407f80fe07dc11c802900320f5409882ca87af022c044885d1b86371c1698dfd1b7d0f5628d880e847308e40fb86770d36193c1be8185059508e633b823790a61a5a03fc07f03ee19dc349869b046e15747de423789b220e203fc07f0ffa07dc71b8095046e20442b18818846f022c11b906f102108de7328e0505a6394a04ac0cb012700ac10a407f811e022c2a381f70cee1a4c28091950ffa19d41588089005a006404686950aa217b41e4807f113e21a441888bd115e0e9404b849911d2364411d88e080ff15448ca802d003217b41e486950ffa38dc044886100fe20ac4558895012e17a424688c1074e36b203fc02d00320f24046807f112617a441b88b1109608ec439407f89b20334044807f005a0064046808b07de0f240498827012e17a44508847075607e46bf4093874a12347348e291e3a3d5c6d6819d020e016c11b823907aa0f5c04a80932009218626c80cd019600b400c802b10ce218c2f485e50bda21ac1e78215107a21b41fb88610756081c1ed8efa90e70ea40fc8eae90a7192c34d48398bda14aa414c5231f15209628f917e90471fe43528c9f1046209443d88290de621da414c14d011202340458cb5110208ec6ad8097106621ca411ce3703ee1fe43528823193e20e44188555105120e68ca8c9f10721a5c2ad88ac9073465430a861f10a520de6ea88b490471fe43528c9f106e20e40fb8e371ade208c456ccb510a722b446891850476214a456c08d011622b446e88b50476395a468c0cb011200ac0458097042a217241cc1f7105120b631486a09053208c6b78829105a234441c8cb58c2a3752468c08f011a08ec65e483783ee1fe43528c9f011e0234468854d0aae20dc11d8cb5105a20a465ec42923023c5265ac23b011a022c42988ad1cae2376186884a90a7023c044808d012e36546c78429061a214a41bc7f90d4a327c46885570a9a1a5441b485d9abe353c1698d58906f20dc6ea9184906f07dc6ea88b5106e0c3442e48d18d2a07dc41888dd0aa223440a68cb51baa238265ac08d011608ec8c18e5691bb07dc8c18831115e025c45e808f011200b400c808d0116363c6af823b1c923d9c46e83cf0756369264fc705103123a6047808d1ece184446e858b11b30eac46ac7c110ff1dec25c48598ef61f0242bc61d0d2d2106044808b0aba04b40c74837811e02240458d5f1cc2112c73148338aae208a0fbc1f70e5a1fe2411c61f11b11fde6ab8d61064a395239dc52109a11cb6044808d054e09920fbc1f70ffd1c16044808b23411bce2a68d6e8c1f155428b88348be71e3c81d41f7863a208471b8089011a022c8cf86f31aba17cc0fb88230c1e355c8ce91950ab6214c425814d012e356a307c82300320dcc1b78f911b3a05346b8885283ef07dc065802b042a093405f8019011a3a6c3828ea9044e183c66547058116023472380cb005608541b6916f1af907de065802b042a0934047808900fe02340fb872d0e761fdc7088cd91dba361402d822d1dae193c1b6916f1dc63b6473d8edf08f609fc38247f78196022404682231ce6327c636836d22de33a465e82d902de209239dc0bf21951cb605f8019011a022c7258223196a183e2f580768be735743798e37063a20848cf80cb0056085405f8019011a022c39685f310b220cc43f860f1f1e35c446a814d231d) (ReplayFast.packedGroup 6 0xfe401380170aea13241e485511b8e115c642806700c6100c7128f4b1cc6139429b82c51196199432f84fe8d6f1adc25c45758fd632148a98067192221dc466884f0aea226c44b8f6b1d3215e4649489787f2019c0318897081610347ab8e2f099e137445c484f90ee23348a983f900c2213c44b84050802136c1fe88b9099e344a427d15300ca018c66384031e1a38d42728ed10446213a466c0cf018206140eb48778046005c2ac855502611fae642915300ca018c03090d307b232443f588cd08fa37c467d8d27195a3394078826f09ca1fa443b8cd71fde078c10f820b05b234342c180cf018237f46634df1a2a60fe42c18d4e919b019c030915300c6347468f8ca70ae213742c188cc8fd7454c03380631bf2226c3f5840d1c5e3cc426e8df08fd7019c44d80631ed63ccc7188473044e09bc6fa85831cc23a642bc87eb0fbd37e68a9806500c610142018f0d1c6a3ce423e8057034a13943f48df381d2089c1378749202e1af4001806a9be3089c4274d2987f2353a648c067192234a46f9840d1be134a620284031bf1324603380611922322a1ecc06707b2346668c840508063d3268ccf49081a3d1a663d15300c601846638d27195a15e427288cc8aeb454c033806300c2330c68f8575194e13744664c8587f232146f18d191cca392c20183ff080a3abc6948f609d5f39947258d191d5d3ad60f38fa89d5f10141ff840307f236947b04e4b990a378c68c8e6500ce226c725840d1c9339247654e4b80ce0fe47b584091c963d62751c22321cd1ee675480e900ce01947518d89007a095482c87b89d530a541138d5e9ccb34646f18c8507f2019c0308e651a3e34742038e4b1a1d399603083f91cca349c1fd8e4b1a29399603083f908020ff46898e4b9b4a34a60138017099e1ad62ab83c887b3019c0308cff1a0a1004681409d84de078c12a86b5013a0f643668d25a066083245ec21f117933ae2668cea9a333aa464283f900c2009c00b8eaf1a520fec7328d1699d73494725429988e2018475a8ceb04ea192c6bd86511a32344414c8cf49d6b034401286210c2a0912692c4cd1ae11136692844d18f13abe754806100ce3482754cea907fe10240338f6c9d533aa46424ead8d4e2002749ce9108063a4a754c3f9004e005c75484031cca3d8a754c067004e005c7ad8e65899a3992750c027002e399273dc6231f0939ce31d85e09ccb0f341e486231c9523b634388ec9cc3033c060806703ae07740b5818306c23fdc6d94dfb85b23d4a649cc931be9226e03380651e0e226c7824df59d9a10347654de39caa2052642cc8500ce37d26efc06700c2322c0328de31c92377a64ac22710a9324e1118854990b32142018dfa990b01846494c8380c20194641827d04de32543278c849cbb1a2c35887ce992332442008c8e9cb31d643ab8fa3204e002409a4e558ade3802729c6610cb613ea725c023002e3e140984e4984461fca723c55b106939060678e378182077270dc3ff1e8535966b28e4102e235d26b2c17302da3592708c6df026538367a787c91ccd382e2db86969c0b10dc3054e018a4a37fe352881e9bfb0dbc0ee4dd58aba04b426b4d7b81a6009c6bd4dd3833a45aa6e3c0cf00463e140b14ce98cfe33a2640c54f0d2d31fe6e18c8118c605bc63f4dc39b8631a40b88cb09b8705cc0b68c669b7f13246d2c6971b3b009c00b861f0b6e0f2a6bdc61f0c2a10fa3f3c0610102021c3f38c7108b63402684c27d04de34243278cf299b3132434b481d9afe33fa3bec013000a442a292ccd90d2233643be881d0a4a2054401848d1af6426c4034d858b1a16b26bec2a706f920766be881c9aff100c2048f409afb1df42f687f300ce019401380171006100c20485e9079a3bec1148f40903b17b4401806700ca01840138017101617942f487f3103a0f3440d83a919fa343c66f82250b7a33d43278d189af72054246861f100d32260338c89080610246f54c8980ce018464583fb191135c601380170b6e0f326acc7710921336666c85ed100533666ac877d1f160c6403280611ae233646724d7180ce01942018cd91e0d35be18e8f8a90eb19ec18c88749ab319dc2f68d589ac3434c67b4d5f80ce01940308ce11abb3a8c1168ee89137019c03280610802103467048979136140c28788969137226c28288cc9147087c1118cfa8efb1df44514d59902a353c4018ce90a1e202a3bec31d0ef9355e3398fc49a9f20544018509101933a60338063094613ea66cc5e5197b1fcc65e87fa8dcb0844372813a9147228c40a4cbd840e207264fc55d0abe0f22605c34d06f123c62a9869691db0aec18248a38d5220023bec5ed0efa19dc43a851b0fe61fec2f2806700ca207442182071e09210e40e880307b620323bec77d108521c611382231d6d210e33b8027002e21d42f285e9079a019c03280611e8e3bd46818f4307fe210c4388207114523a611387f28efb17a43be48e58c4a21f647382c490eb019403188748efb19dc03280630efa21d615983008efb009c00b83cd00ca1df43f9881b1006202c11483a91dfd1df60138017079a019403180611956338c68982d310e221d41d4887c89cf19c43be84e691c30194031834f05f92376211807a91a33e3c00e821491931b0c3ac840307ba001c03648c18332442245ec26f1f511ab6356820c83eb)) (q (ReplayFast.packedGroup 6 0x1a5c7ab80a30aba0f220bdc7ef024b010404e80e7019e0304033806500c6008c00b816b02e605b40928f051c5e36c47368197014a0584126832102f609747658f1f20a6078c13a906082f7008c06781610642018c0338e2f00ca3c14798884f2056089c83486bd1ea61c4c8b0913d1e3d049604e817302d601040738067018201940318057002e102441781251c2a354c71380a7014a117422d824d21a638b470e884f010e11bc81582270d7a1b143a4872703720a6a092c02302d6033c04e8041081220bc0b1817300ce0fe40608065002e049444d8d891df6029c22f88cd0d2d04960cb809d0206033c0b58023008210244178163081a05b40b980e70076019c1fc8057117636a46d988cd21a6367c427902b044e1ef483486bd0d7e0b7416b8da70dbe45843df8d93010a04940bd8749094210ac2cb838c919b009c00b8551118f13241e448bb8182005c05380a50c4e033c0118fd702c5213e033802304de09ec13a8f2722c23c42417c16d02d6019c06080171aca399c64180a68fd3380441747e5a08a40aa245cea900ce357c181c2231d7501060338061013a33fc18180411986122c68e856f00c2019c0318ca7032e040c09a86e30df6033c060801701de06fc0b5817302da31d465b80a7014a44047c6448b80c2019c0318ca7013a33fc18180411986065c08181350dc61bec68e80ef1c0206fc0b5817318ea01840338063194e065c08181350dce1c9c0608017014a093424587e519d9122e077806100ce018c6538197020604d437186fb0dc240a40328ce1019e008c042827503ce405c11e848b064206fc0b0816d196d1f960608017014a0934032806700c2338412e8cd319ee087c13780ed0539026e0b9809a82f702140f386ae8137038404d404180ce01840318ca702060104720836100c2019c0318ca706de342c0d1806519c20dcc67b826f05b204ec373874506910106030806700c6329c08187e50ade156468e8d2100821fa46b0806100ce018c65381a508e60194670805704de03c442786da8083019c03088bb1a3e018c6538d21034a347423981030fca07442ac806519c2030428b8041196e020c0bd90d319ee03c43e4902d1a160b348aa417b80c2019c0328ce104de09f467b864f1a45010603080671a3a05ac0328ce107f2015c0bd8c750d2e020402080e51ae2343c85886510d9233dc13787488fcb0194033806119c2018c65380cf0182008c0ea8d2106e60dbc0d28cf71a16347413780f105b211cc3e4902d196e1f943f488ed02c122ee03380630a0222e627b880c906b157441a46cf91761454463430380c2019c0318ca70606347c26e8d208d6b009c00b85550d690c0e03080670606136467f86cf0aaa01840338d1d07f21a5c30f88071b3a35ec68784491a351b3e1fc90a686070184033830319fd15d633084d686071364030806707f2353c8448d1e81c7128c26b409d8d9e0274033806101c633fc67e83fb1a05038e04e86cf190e038c2ba83f900ce018c34888b88533330466283fb1985038e367809d190a033c033806300c2015c2b788cd18fa32340718d0f1986329c6458697034a3474181847318ea0204072844f0ca233dc137849281c73234031806101c632940d286970532344a071c38107f611f464680cf00c2015c6438c89198a06942728697060631e43288cf901c61d741f185bd0c9634aa071c08104de038c36d4c7d836e02743678c8d18fa1a5a646c023002e15542ac8131190d32260318061194a0fec6554c8780c232246474c7d8d2a1612466c6cf013a019c032806110ef338466f83fb19c51b3e033806510ee1b3c2048f050d9e102443b80671c9122e629988b90a611b3e43b809d0aea32141fc80671e8237ac4668c7d1d22160434b806700ca3bec3288f2b044e019c0328efb01a2033c0608017004a194430a861f0c42192c6bd8f2b048a02a47ae8f551e3636a40f385f50d9d31f60338f410d2237ac0db8c7d09b214bc265858498fb008c00b880d0a2e208c09848cd80ce3d5c348847301d60fe429884d9119a3a4c2bc8814919b019c0328efb00c6389c06780c103ba075c1b781791c19232e2b387910dd121de20183ff013a32140318877101a1394714487788060ffc04e8ded08060ffc04e857507f2019c0318f430d2221dc29988b9898619fc27f4877990a100c1ff809d00c638a40d280651dfe11f42ba80570046005c28b81311d8e088c2ac85850d2e05e40c186511cd236b46d08f2d010609541378720813b15d41fc8017004e02743f5c3cb0b6e33641e4409d87f215d467588b900c2323c642887711721fac46584e5034a155c23e806521a602746a3845b1bca379c6fb808718f90276223855711960694869809d1bcd232e0318dc08fd722e464288770fd615d403188cb1b8206944668d47190711748254c7d80ae37ca466c3f9088e02746f386510d2e13247cc409d81be00e40328de500ae089c04e8de09197018464748b9990a21dc23e87eb0aea0fe420188b9077e232c2b78f98919701844658c8300c631f40d2844700ae124c0728c6308ba215a465c081010e318c22d8c8c917315d41fc8027002e36fc1e648779bbe15d41fc8876912f08ec7ba4877899a3a823f5c3f90fd63692427c7910ad51fae1fc857500ce132442787eb1d4237a2427c06109923a8464347eb8d2a) (ReplayFast.packedGroup 6 0x1a470b83c9079613242d590d31c1e387c11181e320a61afc36586ff013207f484f8d54837306dc09180570082027408e83f900c601840138017037231940b981db00d20f243f484c90321076e04e805700c601840dc8c6502e606dc091811d0fd2157c0c841b980c2015c031812300820fe403481251caa434c650806100c6019464e8c9b043e215204cc1730131048e02b804107f201a46ce804100ae0b74034c06319120ffc2018e2880af010403481b907fe100c1ec8f63034a015a081c55b09ad015e2b7809d037201041ff80570a02040c08e847d09ca048c406825d0dd2147c4058791103e159c0ed842a837301a402b8047013a0fe420781b91f32047406780c100c2008c00b84a309ae15742ad854f03ae1fbc0b180a71b85103e02b8047081e1a4440f440f80d2015c020809d023a0fe403380650d12103c421852f0aaa135c32e86611ce5103e03480570a0202740818041023a183c405842b0fa21dd420783fb08e20e3426c856f00c2345c0d288cb0245103e02b850108561f543af809d023a183c4058047081e0e9440385570d4e200486c836f0b0910ae345866f0d4e43643fd834f100101a602b80470d2201a41b543d9808e015c348836a871b126c25c436b9bfe205217ec1e311790b761fc80a285af1b241c39170847b08f4823917284bf0b3489941db89361ada0e2c4b50ccd015e1fc8de30082015c201840507fe3d8435a81c521a63ce20e2c06511d23c320dfc17302da35aa071cd2907f2009c00b80e319d20f2202bc04100ae137c03380631171038e72385250d9e143c28988e280af015c030804107f2349c1fd8e551a2a205435a858880af0184693804100ae0fe41fd8d150d6a160a02bc0cf00c2027402381030082349c2388e3700ca0184672805706e60dbc67d8d0d04de03c416c81a30fc2404a034c3f90d6a3692023c09d00c201a40718047199d038e0ed80e300c201a404e80631946040c681804108e20fec67e81c5034a13940df86e100ca337402b8ccf03c61abc1c38d0108b631c40728d09202d0976307880c83b7018403483f907b2340c02083fb19fa009c00b87ea81c706fc3708ff100d201840208d0307f633f404e80631946040c1fc808100021f9c638844701c5071603480611a0d06fe0348061008202740318ca30206048c68341b98a4a14c2051c6b50d2d01a605180690fe50496013801708ba231a051c041080601940518ef520a63b0a051c0a3024a0f641fc8027002e1fac22c817b88ae1a5a092c09d0082100c0318e250206019477a86bd00763d2c043838722e23b0a091c1a501a3139409a40a380820ffc2018f428083019c02080d1014635fc7a340a387f2028c09181250b023692092c0d100ce028c0318e2300ca3bc42928e0111c604940bd833f05b20bf443c417b80ce3c8c79f83710d4e222a092c04100ce03447008065192a3bc2091c04100ce034468c40e38182009c00b80a7079205ac09140d388be0f2a04cc25501310346020809d0146034c03380e3091600ec08e8063024a03ac03586bd0dbe05ec4748e1d0206127479380d1059a3cd40d2813282f7019c069803b023a01940318e151dd2040c031806700ca385407587e100ae122c03586bd0dbe05ec77c827103461d24244846f100e1ee422d8f0282f7018c03380651c2a03441668133034a3c22068c0d1019e0dbc462835e824b027402080a300ce034c0328f0511d23cc2071c0a30082027408e83f9019e030403381250d2205ec7cc81d70a621574071417b8082019c04e80a3024a1604348811d07f205ec1b781b921b214ba0dcd08509ad05ee0208067024a1a44090cead103d034e328811d02420dcc32780d31c82160486940d387f2034c0338027002e226c09283a307920f2c46f85e30b6a10f46fa860b0446216c424885108523d7c2068f68824b0494206840b1ead04967ac84091ed504861b98697019e03042af81da8147010404e806700ca028c7458e7f02423a1c092817b04be06e473b82230182005c05380670d2e21242ac8855091a3a5a0dcc17b04be019c34b845d037105ee0608017014a02a42af90d2824b019c01d8d7501be05ec09286cd0132093403380631c0e019473f80d101820ab418b836d0ff60b64747412580ce35d406f8065024a39fa0dcce9108123a5a0bdc0671aea037c0318e0700ca39fc0b58d6502f63a3c0d1827b20d2088c73b417b8046033c0b0832101a20304033836d22c23a0c824806500ce39fc0f3827501be08f438b8125a05e414c73b4121813a019c03180a31c0e040c0328e7f0082033c011902b04de1af438986df093a3a3c090816b024a35d46b2916102c23a0c190913e824b027402080a300ce04840b580651cfe40ac362872704de089c07480c1002e3fac052412180ce018c703810300ca048473f40a3813a0104033806500c6039c09280a302f6065c70a8e1d1caa40ac36186fd06d607120bdc041013a039c01d8e55037e1bec817848b00d5048e25b81228147028c72a8041081205ec092809d01ce00ec1fc81b90206065c37c81be8373019c0318027002e389c64f90d2814705ec0928041013a019c03280631e8e3c14717810301460d841b68dfb2081028e08e80a307f2034406082ad0c421a4434b85590aba14ca051c06707f203440608027002e3dac328840b055a)))) (q (q (q (ReplayFast.packedGroup 6 0x143c43f4e238b1a2b7a707c39b07ed195e7e587ab0cad16ce1d5838d11d616ca6aac2b51aaa383c6d24d558bd20ad473d8d9310ae35540c08c9f1c3f0c7c1634e17996e1a9c5c84e1589322352707c2c90302215a706cdfd12e937fe6ff897a991f125c24c8c8f185d38261a686f91c0609126aac61d0bd63552701c28d0d4138062568c8e9bff14144cb4dfd8a12262a6f4cfcb1bd137b66f68053031d195e2148f7b0cae37ee2fc8df98c5233b26d2c34d1b4937de2a988569aab0cec19b828b1aa91d36314869a8d571aac3a683ac9beb197c34e4df18cfe36726f6c18b031e03d40544deb8852232a6f4c49b1ef535566aa82451bcf007401983c89bcb0ed42dc4de38a22144c4bd47098e120d126f0cc470936308a6e3c4bd184530564d789830a1e265201dc03b1005212660a88491b6e265260acc151bc2371a60acc15184614345e54de18a0e144c5eb4ddf811600ac37a4dc797da141461c4dc3888237062428cec9b7f369c19b81ad03150ce6045808d067136de285851512ed05f66b8815702f936a64bd850d132d05f66b8817d02a6050a160cad320862b3215fc2bf058200d26d2c339066e023432f8da4990f3eac2208c8709fd328e6518d9c9b4f062c0c780f503b936961a68fc306720a3434e4d9f8cda19bc58d417d85760d54340817d060936761a6869e9b27157442b4d8980b640826bdc1cd06f135e624383ee9ae30aec1aa83369ad70aec1aa833484bb19f412e4d619492357e3548a848f6b311c3d9c6a9174d168e2d186668ecf014407b80a482fb05f419a46f586760cdc145824482ef1ed43d986f50ece05da2f9c055079511563548a0682ef025c22a81770746047426b42338be608ca6aecc1f158a38e45334d559a9e0912560c49f15811e1e31087869aa71aa4611487f875220ac43f879c99ff126c619c49918652ea662a86a917611d9635286a7175110ae3b287b1085633fc22a4d4f8b3a16e2695c49b1a4534a60a582350675235e1d588d69a470eac675cceb0ef212e2690c0c701b20ab268dc5570b0534660a084fe9a2f08d488d4d0d89321ac2642cc850f39342e1d588269a130eac2d64d078ce61ac2680c3d30b7d33fe129911a99db19dc34d4ceb8f36209a38ec39d0e3933a628385111869331e04b8258998716e42f583c8990b1dec25f487b990a1a9443d4cc1940e1aa44f24cb797261aa46044ca78a9a1a5a39cc48d0e71328e32f8fae993f0d5464ec6810d3d32561d58fb499270e5c241843e9923126c24c8c30991f19fc3334c8d837626a2485c1bb1215322e7e7832c9913216c4454c8781ae0502642cbb50d52316a641c39f088931f61aa889298e30cac32948ed8a3e19e427a48eb8ef61e72474c1af0222058a436c86d0889238e7cb8666919b12bc33348bd8b1e22f441548cb8936445c7e684b891933d1468248c7890a194a45ec3d10bfd22ee2c890a091731e943d785fe915f0f0c2dc489b8352036a445cc230d4e2e5a43dc6a7175921e602d90188e7b1cf419648718bfe0f442d7485b8d521a945ce48558a1e140c5bf485183d60a24125484f8cee1a7a424c50f0a22140c5ee482f8a1e140c4bb48238a16262a079c0eb01e51fbe0cf8f828fd703ac46447e981f201ea3f3c229210d1ce61d387388fcb03c414f47e188e6458a3ecc0eb1b6d1ace07586b2818306a406047d3845221c23e6c1a110f51f2e01e90ea8f8f11fc8b647bd850a457a3dcc0ef0fb11e2607687d28efb11ec3e6475f88ee1f2a39dc2790f8d1c5e2aa873a8b5707b42d541db88de076a38ac1ab02851c4e148914c8bfb154c2fe471182223f9a37dc0fb219d1be615a83348dc3185c3c440998b920262367c441087e12941c884d68d9b16442ff46cb8b7a116a364c0c5018e0914019843e8d7f14842c146b78a42162235ac1d110451abe29186928d5b0d3c449460f8506086a2f9c7970e2116ae17182188b2f199418044a19fea01b2245c3730145122615a833688bf093c38a445b8efa1ab222cc1e70be510b633f84ab09e910ae1d5915a837f06fc6bc8e44881f155426943d981fa161a181c3ab0752292a16ecc2b0756304216bc4a50a890976333905703fb168c01a41db8706112421641b98b9a22aa0bec1eb1f6d04966ae82270605048e07c88dc820b039c03540e3a1e20d7a069c1111fd9033e31082ac818305f44758162814703f40ea81dd055a02762ac91188137026c5cb8507175d026e281850b1739026632d86610fae0a0c10b40698106041c0ce900480af03ec46e404780f601e4063801f07dd01062de88ae8077018c01d8057008202740238405080638d2023c06300c204741fc8cad07fa32946ce80a301c500ee031806100ae011c02083f9019e03040328027002e048c01d8099193a326472081d700d20d841b9816b19423e642648c9b0d2e3fdc2db80d318c902661fc8027002e02643f580688133100c04d81db0131026e06780c100c6157c0eb8e088133100c03180cf0182019470b8e091aaa39040eb90d31c1e0d840b58ff71c3d00ee03180570082027403281b90076100c04c8447024a041470b8d5521a6026c3f28e1e820b1a542a88dc7088e019403180691c2e355470184570102026c0828e3305ae383a092c09907f2076c092806883b7412c034409987f2039c201803b00c603040328027002e) (ReplayFast.packedGroup 6 0x3b062a7907290cf15544334ebd84fe403a75dc05b202539660d9903488cb016c72c446388ca1a542314eb98b7a40540204eb7881200fc036470b8e161b0c758c06b000a08323dfc7eb08063e8c3df80110006440a6e9c0831ba53abe2a685849d5b01547d981309d5319dc34d8293109d0f2602a83c89d430ae41634e9f83a63a5a31fc63f223d3a6634f8e9786a60d4406d4e958112023c2344e938116023c2a44e91827a394a2edc5db0ccd3a3e0e891049d0f06a40b44d998b3a3662724c26704d20a84125418d832206340938e4884af08ec12b4e838c3a4252731c3b7094e135a725c6330c19392604580349b03360475e82511d61366630e8e48998718742dc80551985360e0478e62998718747258cc2991f323c7898da304a63afa647cc8f049e09546cc4c8f9b06094475942ad817e032c156415982b2323a73dc281048d20ce25588329cef0a041214e6d809e01e2735c1af028539a606a8ffc9ccf0ad41634e65836205a2731c391006939861c888c708793956221859b1c970e442dc4e49803a00cc6614e47826a00243a44e41854e09a26f7ce951e0234547978def212239aa71bc2a704c60de4719c28b049538c62fa823e86030e7421e42ff86020bfc0d981429c5b19842dc4e299a0a3c941138ef69c4f13946e94e25856620ca70bc23b04b13836192891299f333e479683ff1e6130ce2d08c33183936de0aa85449b530e3c6f94cdd8c3a092431c86e0999f337466787d31d3d23366db8da88d0f1a1c46646398c2218e41214e09824e00d26fec31f058937ce15b82b9006933ce06b83f0984712ac6114cdd99ba33ca6f8c291042d37a64ba851112f5378602e8df29bbf0b2c16482b3063d371e29382c9056e00d266ec22d043e33726d2c12d059535563278262980330044b8482f905e3832679cee50fa633ca694c05507920acc82b4d0d92e232964a6830912512d86185830f1221043e24c8b60821b043408786669847154c2a147ef83ce1fba246c48d1845323e259854498470e942878f60983318d43064c0192c6141c4b24bad802e009c0308067079e10925ccc4b1087d26764c985071339262e5cc89948a27144c4c54b9b9262141c4994b99930614144cf4b959c5232942018e268ff3163c3fc4b8da07e1092560c38f07e5232e2c785f8917b0d3419a48a5893229c2445c67f0ee5218e3e8868a8eef0eac3bb485b8ab21a5c325901e8f373ec4764425b9c4a096a3c9c4991a45054e1ac8153066d1dde1d48bc486af0d5c320869c8ee715640e7869a8caf126c56045a18936127c60c457390c63dea29cc50b133111462858c1688573efc1be409b856a026a1d9c6830cce07f62d081fc82fb0ecc26b409b91de026a0abcd0d0f29026e04d88a50d4a026c6aa86571369026e04d8df1085605f404d85fd02ae0ad432b887b0d4e42fc5d28e1709360eac71984bc8857026c33f8d9d02ae195c445417d813617f40ab867f0cae308c623817d1b3a195c62d858f0912052c34e90bf0c5234a470b417d869a055c32b8c5b0b1e308c04d85fd188e2b6c85f8e1708520eac0be814b222e1e0c3c28793085505f615a8de118b60cec11a82c90bfe04743d787771b8d055e04d81570cfe3674352817c858337a43ca423d8d522aaa0bec2b50bfa195c43d86a90f6a42fc24d8b93119610a41d585730af6114429c415b84da08f20abc09b0cfe195c6ce885a8137026c0be81570f36367c1608da502b60d3415a86f91c1207cc4cb8f9d05920c1c08e868b0fa21dd43b9479b82ae195c4d747738976126c64742c1931a055e32b86a502ae1a944ca4157813636940ab815b02960d3432b82b50df2382401984b5059245dc08e867d133e44a43bc87730f363f2c160904314fa38e4626409b8cae0ad445e8b8d217e222c04d86a7135d026e5d68b9f013638da4cbc507132d2e3e3ba8e3309752e3645e82b50cae216c35286a9217e2e9c5d18bb51726026c46548bd8cae056c6b8887f863e3e7232bc6571b4a0d3404581531faa3f4c29286411f7e35ec06d46578cae21fc452cd55135121fe32b8d550d5225aa415c3ab1719195e4528fdb0bfa42fc43f89ad056a17b44d0898d130a25ec214882b117a195c3ca48a5856a23bc43f89ad10fe0ad485f8b8f126a263472088a50936232c2f68b8d19d522966178c0114f212641d588a4971f0ad46ef90bf10fe056c2a985ed1c620cec37a8677023a45dc24b898d1bfe12f46918b8d87522ef2452c1f9097223ac8ad4451914a114243fc87f056a23ba35dc6bb0f2921fe5c78b8d217e1aa44b786a90bda37f44b3849b10fd2e3e85f86770bfa056c5c686a9056a38b424b85ed105e25bc43fc6a910fe348c5bd4b8d8d5242fc5c68b9b171e2e5421485ed0bca2e625c7d0bf0d5214d42f68b8e9c8b0e8c6754d29885234a2720c5ed1bfd38de5d288cb172138ce08e82c89c63062c6d380d5035a3f0a717c58f0bf538b68ba86f49c4b1c7c3cf4dfd8a1e257a6dfc0f90321170610385c087cf0f9c27b4d29a22e218c2fc4d17806612d225ec4bd11d6209a5c7c2b51a522e3468b8b8e9a5334a415a83a7091a259c0ad85530bfa1bd46df801d006604b41e48dfd0a563d82694c2b516fa2e0468bc54f025a056c6df46579a52195a465c42907560e34465877902961ec468b833a97332df439c8b9890ff)) (q (ReplayFast.packedGroup 6 0x1a43aa875b1a621bfc7f7820b059a0b6469f81fb06de44cc69c413784de08941698d471e221d643ad8fa31fde04dc007820aa16307746a680f90522173c75cc073042d077631481dd1a5e3ae48588d3a9d7340446a0847f2106048c6a488b50eb63fbc07c807b1f1e34d400e8eb90506179c10b4eb987a634dc75c827d0b7a078c11082111a7a0b641b98d3f050a06b405150b181f23e246a0908308fe048c03d8d4907f222d46a3875701e21db424a85711a9507766a38d4d01f23e246a083810356420c23f83d300ea0f743ac878d03ba34ec02b8f911a9234d400c90b101b2028c1b88d3f1a96069c3f050b180c241b483a8d371d721bec69c41dd9a9a11fc84180f91f1235041c0807507ba1d5c3b681ab01e23f8424a856f0d5a0772855c477210713648538d2f0356420a853c4e51a95428e075806e80eb100c20083fb18c6352403a8d409ec30a342428607087e1104019853f223209122b2c24f043e0a721f0c40308fe1eec1f08f610aca352a20ad0091a6101f61c383831a86350420a807c9d6b021475a509f9a7242668998d30a123087c69a508989b6352a843c3f900f14216078827d044e41ce20186caa0df11c46a34fa984de01747d4903b0e4207840f3878f049a34e431591311f7217c419786f4a0d318ac22385f1087d0256000800b012941868348d2ea0b33d3469c4f61801a09cc078847100be1b6c3b88f61092940568bd8d389ec315dc6a5473b8e7634cc38d8f55822237a66988ce78342352a39dc1950e2234c237dcd5b07f240446a0841b1a863d542de8381202a40446a080fb010a09f402e85bd0e7611fc1c082cd1fc234cc6f48d3d0df634fc03d83f907be339c6a34de9844234d23dbc19b1a9518be13f847507de0fc426c84ef0b76352c6a481a70c5e1f843c687b68b9716f41c0847f07c507ee0f2824f03f517162e585c49bc7104c0dc409f813e064260acc151a2a100c7b04c1587f60ffc6934515982a37a46f185151319413e48089050a222432825c9af208b1aa44b84f718d4a3dc2821c765175108f611e8adaa08313b42748666a06b16342e14b9b973624e2815c4f30ccd36de2a98db6a0432414352890ca03b09c436a4df1890e37c42ee803307ed40662f085ee85bb0b7462e5013832e137c09c500f88e215f42008494a00b007c1f850038756126425e476b8d4a29fa248c383089212442fa842f8ed61d842174491889212427fec0eb21ad3fde5c286a717e53fce8bd82669fe309e48a34e95a02e119400883dc9ba30cec0d883349b9b248448a81bb11e9359608b81609ab703ec03d44bb8932141c25d43bf8c460efa446c6a7111931be11d808f0112023404580971b2a356c214814d110d06fe0df8dd0877f156c1df8e9498d7022404690c0831b14842074021a32a0084044802d0052006401581310aa60632132c089011a099212acd651b99094612a825118d6093c637425184a2094c6664dd98196032403f835e99cf1d746ec4c6d811a022c874425598da332c12a8ce68aeb156c1df85750fd9168e33e85a29fd712c42a14f67811a023c7b34fe784ce3f7e07b80a695ef1a9457b4fdb8d522cba7e9c5790336070a7e8c6a512411ea635c87a89f9f3f142d64fcd8a2226aa7e5c141005e08727e3c6a918b13f0e59787098d522be2107c27b05b21c2410745c18ce617027dbc34d109d3ec604f82689f5717847cb82f10ccd3e66147821503da0b127cbc28f11013e568bb82449f0700748554f8180a202b27bac28f05ce22027b8c6a712d13b4e15b82c4860312ac1804ecf840e0ac416f419d833a065464c4ecb9da63b3c23a8eca9da711c423f8ed29ebf3d741168f5e9edb15342ac81628d77126c2c783ab0b5a10a435d4ee380aa1342725c59f1c9538fe2ae84d69bbb0a3c10a46cb88fe1b2a6ecc19901de1b6a6b9c28d0495358e33982071dc505ce0b9817102da35ca0b9cd6302e638fa6e6cdcd1a85375e00f80769ba335246e8816f1bb9372e6e5816f1bad37366ec816f1b993ae66a08d371a8611fc0f1838107fa3ae2453c5f5114d024e04980da9ebb00f47ae4e1d807a01b26c0c4291b0132867108ca1080a38727b4d17704853d8e0f590809ebf413c14d45c98b92199a7aec22d00d53d6e337866d15f93d4e00d8f5286530ac41944f5588ea11fc6d84f5380620f2a7a7c9db138e081c5024f4d83d60a2410a4e6b822239aa7a5c483072e0fda7a4c00d00263ea2781c6171e053d1624086309e87016c02e82e09e8318841314f3f8a9a151279ac10902893cc6148821a9e5b06cc0a3449188de124235fc5550d7d3cae33085449e4f199432f84f8973724d42888930918f2e6c49c4637918e18dc3054ed9862e3f7a3d8c7b11db114ee7e7853a9e4711e423984811ee13c7e7be81d69e3b06a40b04f1b81e2124236ac0590da93c663eb8218907b0234044826110793c4e2ea90e08b5716ac1fb8e0f00660bb410c4f1188e2137c45a447788ee0e1c1ee41f3848e090c0f9860a9e1306948514f038b32183216bc54f05ad3be6074806e9deb1b0c0364ef1829a410a774d1270b853b9627287be9dc70ac41a082de9dbf1eb476cce2f046a098a76bc6350dc13b1e33384c3059137c62ee8df08fd711c43f547e584e61f92725c6151c9522be31388ae8fdb188c3f64ec38a9a44820acc55302b1) (ReplayFast.packedGroup 6 0x34cc0348c6281a3064c0d981b11a5e450c0688d4a882b06cc0d884151a5d01ce2d58073036606ac69f8d330fd6318c22f87228fd7234403981ab1a66039c02c8d4b036634fc2d5819300d640bc3f58f4d1a721b742398d468fd701cc0d58d33036634fc2d5845f85d634f41b28819122901ce22f8723059a3ae46a68d2f018603540398d431e2216ec10b801d00661fac03b407381aa01cc3efc5d5042d117e697845f0fbd3ae68a680c3003a3e3c75c845f1a5d3ae60f58d3903da16ac69981a9035a34c419e8d3f064a193c706cd391a6a34ec130824f14211f7e69981ad1a7e352c0d48d3101aa1f7c10b8215229a16ec1668d4d20121b9c3c78ebc8fbf34cc0d68d3f035234c42d581ed03d6383469c445f98c616ac07387df1a9a45340f58d351a7200f403586bd0d8a1b7c3938eb908be34fa75cc193036244248a181348fbf318c86b87df11a300f469a47df8b561f7c073819311a201ac004917891a301642d5819301ce1f7c82a900d1a6209fc0d88d3e8e47030c06a88d08b57030c06a85ab11a216ac75c8d2f05d634f469a822b0e4634ea75ccf891d7216aa7c4c0d5042a00740618f8f0b553ae675c85bb0b9e17546a68d431e23030c7c48d41059a01a46998d4708fe0e0407783fb226e0f7c69f875903623e8c8a18f091a953ae606180d51d711fae0348d3308463e248608d491a82350c6a390131f4a3c422d5c19301aa318c3f5917b043634d489f8d39059a123c1178d4d010a09e46978d3d05ce16ac6a38d3321d603ac0d491431d751fae6318059032616ec2e785d51a9a350c23f87eb1a5e06cc0d781ab1a7e34c4699827f0106039c36c47eb8baa318c86187eb1a95430e63180c301aa3d3469a822d1a76430c631822f1a7a08b469d837306da16ac69947eb9a8613940c982cd02723e8c3f58d46a29b03548404e0d867a383222fc45f220944fe69a822d22091f7e1668f4d1a7209e404280d5042a34d400e821b01863e3c63187df08fe17546a145ab98c6039c69f819301aa01642d582cd1e9a086c69a8d390baa173c6a18d4d08fe1b748178e1d10f3100c6a345ab98c6039c69f80d71a6a08b41178d3b1a7a193c6a6827f226e350c2ea917b0b5634e426c80851a96120443c5137832609fc23f90a7226d44f60418ebaa26f119443c8085226b003469c83e30b7645ea88fcf4d010a34e288bc2cd042944468538d2ea2173e3c63151098b9e136401990b1214e350a858c48707ed422613c8d4d04da34ec2e781ee8e47351c8088d4105d634f40348d3305ea34fc1b29103059a42242ea872307f6350a844c0fb05063ae2391c5bb0baa173c6a18d4d08e20e0413f83df0e461d6281bc0fd206d3f4e0758fd2a10701a469980ef084610846a48d41201e22d6238876d0eae422445a4fe1803a085a0eed0111a820e04166906f00d234cc0cb83fb07be1d647d190a7027101a68858d4303ba353488281231a9241bc07c8f891a8242c469b81dd1a9a3d8c84188b500d21d6c6978fef1fc20b34884510b88361fa2884cd3503c6082c10f91058c9e34ea317c5bb051234e41418d3b0522353402d826b220903c66a6847501e216ec13580d909b20fa43178d2f00b6068c0078d37051234e4882d06322e5003e0d1805b05b21b94813902d2066003c10846e58012002c372462f87d618ba881c1970332440669790ff85ea34fa0f2c1e504ea088c10650f1a1d6351a0f7cd4721d603ec6318d4701fa34cc8788d37018a43fc6a181ef042d43fe07e8d3301f6318c6a380dd214e1efa0f7c0dd01f6318c6a380fd1a6643c469b81ed03de00cc0cb80c707e20fdc82083f909b2352470e8d4b0afa1af43c5856aa1e3021413a82230fbe43ae2398d4aa1d3050469750e789b2139409b50e5834a06840cd8d2f1a6243fc69950df851e00bc08b90df0cce1a1c341821ca1bf00bc14785d7042d3dce36f8f73059a0bd409c8d2e9ee7173c7b950d788ea351a867c5f10495391e69a821f1ab634ea3b4c76d0ed21b8c72350cb883601ea860c41b0baa44dc1f850b780c203ec06d50b582d60582855c3650332021413b80bd113e1d0c0b59093068a421e698832102c11b760428277204d123e11782231a7a0bac69b44779eba34d2237c04f08de1b7469d446f9a9640448ac80ef08de15e4247876d0eae11dc26d80571a911b7623780ef00be021c7b18d4b03361b7280ec4211cd93d8e135826d04de09cc69c8d371ec63532027c3fb1a82013c8434fcb843e078c137847100be03c406384851a9635140438fcb1a66066c2bc87490ed240741fd8f891a814076238848f1f1245627e5c08708e2017c03a90ab0eb61d5c7f79027041606940d082cd1a5e43fc69843e180ea017c69d80f1045a00f403786bd0ea6401c1f08d3704de078c842820b1a9a0b342428d4b1a8a459423b81a50342136469791351a610f8603a8d3b01e208b401e806f0d8e1dc436287270d7a1d4c23683e10b763e446a684851a963514043847709b213946978fcb1cd60bd46988d3f033e40727c8cd3b045a03c4139917b053a093c69c43e188da03c482e8d45090a35340fdc3e10929052607c8dbb18c601d4116803d214504de0a48d2e80e701cc063841b006617541f84069a16234dc13780f900be048c7c48d491a820e0409b8d3d1f2234d401b81e3043e351c23880f11e22))) (q (q (ReplayFast.packedGroup 6 0x67c0518d3700ba435c36d876320761e3c7f780311a9609ec2de8d431e960fcc6a284131a8e14dc0ed8d4084f70cfc0518d370226044400a802f001e3d142f880af1a7211641668146816b003c05a86830d0a051a05ac33f0d4502be19b824a814704446988083022a044c00a800f0bae0b3417d82f505d6199c69f8d3d033e0af46a1805f015e02d42cf8d4d04f6214423f8d390ace40ec3a2909306c20d8c1b28d3b014634ca2b3c45f1a8d0af62eb8113022a0bec333802f0bb2085a13bc5d90bbe199a0eec43302370c8486740b7801e051c34185c8802b005405b8d4c815f00bc10b4015802a09ac017821504e634ec13f8d3f0236350c00a80b9015e09ac080802f059a0bd469782170b7609dc63181dd1a8d09de0998fa30d86351c69a84031c39046e2b380150236351415e8d4d04fe09dc69f42bd806200bc38985dd0c060af4378427784d6005401782151a8e046c6a284830ace09e469c8609002a02ec05c80af020200c416682bd05ea0bdc34386671a5e0fbc259813307f213f437484471ab1046e2b3801504d600bc21385db057a09dc69f82f50dda046c6a682791a723ee430d9107042d046e01885dd216212bc86f811a84ef0af42b38015006209fc13b8d4d1a72177430286f18d0e42c2376c5db002a0b9c73345db802a09ac2ebc02f0429159e00a826b005e085400a80b71a9a09e469c885104fe0d5469f404f8806013c631427b857a044417a8336816f0054135802f210102d62eb85da802b09ac0118029005e003c69b826f04ea34ec69c8015016a0cac12240b59a9634dc13a8d3904fa35343038d450be209ec69f80b5066634c4190826f1a76003c014826b002a42dc63180230f7a34cc6a380bb0172040401885790a6e1f3437686f1205e1d8c3c884330ace001c1c384d91a8635e41fc8414816b34dc1378d3b001e00a41358015216e318c13d8d3f00461ef469980db1a8e09d469c827d1a9a02ec0578031005e092c7dc8605054a0d7c15e86871fca190c6a58115216234bc7728d42802b34dc13e8d4d090a35142438d43070e352c6a382751a7209ec69f80bb017202dc05a826b020200bc322824b06420ccc69a8d3103c614dc3e686ed0de200543c8803d0ad2318c2bc87ea9fcb1a6430286669fa71a6c32d860a8adb1e342b64f8999da0c7a7c3c4850c0645a2788cd6d18c6104c6a08e31807e15c42398ffc8fb7003c0a1442f80b211cc22f842e81e7407c079442f9fca3ada079c03307ee3d2c85883f308da35146a68d4b01e634dc0f58d390bea105c20d84131a92318c6a091590ae20e0c21787da81e7352c23683f9082e106c2098d4918c635048ac8571007e3e9407941bd832e04040019143216a06f26f8c1a3205e016c22f86dd1a721af4004874904f604e669b85cf22f500460d1805b08be234477c86bd205e1d4c36f81390266136400480111c6235346f88d4308e21eec36e85bb20293be622f8eb71a82415c03683f9080610346a18d490132175482083f29c6311d413f90269ba734fc0d38d4a916b089c77c47c9845e34d2391cd4307f2108c6a488b50f7112861fc87b91a95127626c85350acd119622f805d00d234cc211841f1a820fec6a588451f0d1056073806c83270d8422f83711a66066c8008fd281a309e4718407388ca0f72007c00f18c6064c1fc8f88801f064c1fc8d4708be03446a180731a6e035c20684091a923504870910f0b76173426c84ef1a9635346978f1104fa003c6e98d3f036234c20c9cd4721d6064a0d7ceb71a81064e6a381930f9234cc0d78d3f036606c469791431a9610546a484dd026a1ba43b887b8882b127439141af9a8e117c20a849d18c606bc3e48d3300e634dc02e819304f63e1c6a541af9a8e117c0688d4300e634dc06b8087010602d46a28d31072e06bc0d88d2f1a7e352c00784d909ba0fbc20c8d48893b351c22f80731a6e404c0418001001234c40d781b11a5e34fc250849ca02701cc69b90131a9a41841379104a0c3404c6a68d4708be10540398d3703261b441139104a027351c22f841500e634dc0c9827d0da23e961118d348f93351c22f80731a6e064c0d581a9035a1f246974ebd9a76375e3278d4c88bf03ac077845e8fd701a469944158b7603446a1841518c6106c0688d4301ae030c6eb83f0882b1fac0398d3704f608241028d3f1d7a10523f5c5bb01a2350c06b87eb11bb43846a047eb9a8e01cc69b805d032600fc75b87eb0d7a081c36f8749010600246988133035e34ba068cd4700e634dc02e819301a234bc0d981af035634fc6988d4b1a6609ec04180ef11ba318c2018f8691bb3e246a380d11a5e06bc6988083032601cc69b805d035634cc07781b31a7e09ec6a583f91f0d034685380d08f9334fc698914304f60b6489e47238f92318a068cd470e4634cc23880ef0f7e318c0688d490f93030c46e47239a8e11c40398d3700d206a40d68c631a62352c69f80eb09ca1f22068cd4708e201cc69b84df01a234cc03481a9035a318c6988d3f01d61f22068cd4701de03443748771201d03460398d37202603443914f1188fa3c446a14f89818601ea788c48108f235346a2839703713af67fa80708fd701cc69b805d032640340418d31035e06c43f54eb9a2ee092a3f5d0611a7d1c8e16c8d3e8b57092c2228321218903b607680e908bf) (ReplayFast.packedGroup 6 0x351c0768eb71e263502036c02f00da0a0c05740b18226318c03b8fa30d861b9c7f783f9002a028c0888d3b016201b2089c0770dd21dc40348d330942351a088c413035e351a051c227116a00141054077822201046978101026501b60208d2f00b60054080803100da0a0c14282811a6e34fc69c81a3010a01dc2b3902680db01046978015020200c40118029001e036c85b80dd01fa318c699819702663aec7d1808300021b0c698806d022e04640514111808202de69780b5834a352a057d0d71a9a177410b407d850600bc88b40778dc640cc09d909d08b1010603b80411a9a0a1c149811302220a3419e8d311a7e34e4192801b018a34ec1488d371c1a089c885404180ee010469d82831a6e01747aa81111a62020c00a807d21ae159c369407d822234c403b80411a760a1469f82811a720c941418d3703ce3d5406c8015020200c481486eb048205442f885f50a6a11146a2404180ee036408a8113006200bc0208d3700fa350c13b83f7027a086203ec1111a6201dc0208d37051e34fc1448d39064a3d540768083002a01f4631805908fe02f43a180af1a7a0d8c1a340af8226045401782eb016e086203ec077018a4332020d09101da3d5403b80d9022234c404180311a9612040208c63015e350c03e85bb08360fc203ec0ed00f902be07685bd00fb0bf469a40419eaa01740888d3101060054813875720763fbc007807d1a8616f40208fad00260b341f184d9028d01f67aa81111a62020c00a807701b20454089803100fa028e1fc8fa080fb1b4436a85bb007e237203bc1111a62339c0148023001e01dc06d811b1a6636ec03e8d4d206e34ec23a80b501ba02bc69f80a31a6e0444698808302f63ea208dc07d1a9a435c0888d31032a05ec08d8d4500fa353405a80290046003c03b80db01ba028c69b805d010600540808031005e02f481d900b0f1e3ad43188d390be216aa0bdc17b1a8601dc0888d310106005401885bb07e2438420d8d4b1a82351c2178c6282f7046c6a2807d1a9a02d40148023001e01dc06d80dd014634dc02e81111a62020c08a8015006216f423f819f1a66065481d878f03ba0b3a08dc07d1a9a02d40148023001e01dc06d80dd014634dc02e81111a62020c00a8101005e11ec0bd8d430b7a067c6998195017a40ec75a900b0f1e352c69c87cd023618c20cfc0dd00d236ec03a86cb18c505ee03b8115022600c40bd8f9f07ed05ee03e8d4d08f600a4011800f00ee036c06e80a31a6e01740888d310106005426c8d4b034214dc2b680bc816b00a40118077015e34fc0518d37022234c404181150226005401880b51a863e84209841b1a82351c63182271a761ef46998195085e352a05ac0290046003c03b80db01ba02bc69f80a31a6e01740888d3101060054080803100fa35342de909108fe34ec85b87bd18c634cc6a38229032a34f405e903b0d660ba4805878f1a8a0c840a885350c6217c4222407d80620444089811500ee00a4011800f01b6028c69b85c504f603740578d3f00ba34c404180150d32199c6a581a1017a1e3403e8d450c060b3a03ec1a10a6e15a42bb8d4680ef02bc69f80a31a6e01740888d3102260054236856700ee02d403e8d4302f635342428d471a9635140d0804f22ca41e20bdcd39212234ec37d8c63045234f419d82e880fb02d40518d370ace01dc69c81e708da031c0578d3f00ba04446988083002a040424184871a9635146a681a10a6e17d436d86ef0ec60c843be807d18c608a41138d3d05d234ea05ac0a31a6e159c03b8d39022234c408a80b51a86120c2438d4b0a9635146a681a10a6e17d40cf8a7a816b351c0518d370ace01dc69c846d00ba04446988083002a02d46a684851a9635140d08537017a1e3483840b588da044469880150b7a339c75a4077822234c4673846d014634dc02e81111a62020c00a801b017a40ec81386db20161e3c3ab8763016a35340ed84831a86351c2de8077070235040bd81dd8be218aa0bdc101006200bc12582450642054429a84430c4e05ea03bc46d018e0f7c3dd807683b704446988083002a11b40518d3700ba02f480586db0ec602d4080802f1a8a067c12583210f9a352a03bcc6307f201da0cfcd4508da020c00a805d0db61d8c2f886e1033e14dc6a5419f88da00c400d843308620e1c1c184471a86350420983ca816b11b4080802f090e12146a18d4b1a8a14dc3e6838703b902be0518d3700ba0444698808302260054080802f067e067c05a85670422402c057846d090e121436d8d431a9635143b185370f9a0e1c19281db086502be05a81150226171405a8567022234c40418015033e028c69b805d0062044c08a827b0db61d8c108900b067e04040178d4b057a351429b87cd064a34e405786050be2199c21983871a8613cc85842bd9a620af4167c445087e15442a242bd80ba17c430387ef1a7109ee6a5847d08f2350c6a290b11f0e40aa108c567022234c40cf80a31a6e0174041801521e202f205ac5670169076e2f880af1a7102d66a681111a62067c0518d3700ba020c00a80b521ae40ec05e90271fde1e343ab81db09b209ec6a185bd0b961f1c1f18d4107f2004c1c5838904220b3c16d82d51cda34f43588c630f9e10143458d490d2226e213dc4d9022234c40cf84ef1a9635243f08d4683b704446988083002a)) (q (ReplayFast.packedGroup 6 0x15c6a4900f09be1da202bcd431a8e015c69b909102a101ce200807282f718a420d817b010e351441c8d6c82f7352c6a3845f08ea017c697805b02d634ec7b180691a66065c36d8791083615e4249844702f635147cd849d09f905ee6a38e6d22b105ae07d807b202235046a380691a66106c3918d4a80bf351c0348d330f6e05ac02f8d4a82d701a46998d4508de05ec6a1405f80be34ec8088d4100d205ac0ca819f083613bc1cb8d490b0e43042038a511c8e34da0cfc05f1a7640446a080fb00d234cc391807a832b00543ed417b80be34ec07d90ca80bf05ac7b180691a660054007805f1a8605ec69e83691a66117c00a800f028613bc6a5858708e6205c4098ffe82f7106c03d8047028201e406384f105ca007c7d0405f80be40746a0416b80d234cc2bc8d4a80bf11c402f8f6300d234cc22f8015001e0fec1c0817b0846050c69a8d4b09b215e41ee816b0eae34f4813822b108905ee1c083fb00d234cc2388f6308be35242be816b02f634f20b5c05f00d234cc00a800f028605047f684d9059a34fc1ee83670eb21d5c37e8743204e0704460808302d6421a0bdc3fb210605ea039c19709be01ca0bdc0691a660da4183829502f608ac69a417b86fa28e202bc42300d234cc2378d4508e2015c03d841f00f2056c69d80c5018e350400e801f0eb61d5c13983fb042e1e3c3b68f1b0b7641a20a8cd4304e601a4699847108be054469b85bd1a6a22c438790330e8e1c94315829d0f1215942f8824d1a7e34e47f4832f0591054621181510e4a1d5c0adc47100f6107c03c80c51a8200741fd8381042e16ec1ef415180d234cc3f2878906c20da469f8d3d05ce42b2027cd43018e34dc69a804f1a9a4214631908300f5013e1378295090a35146a5804f010e117c23680d9001e3f2c631803d07c21b540cd8d32828f35342428d451a96013c1c3808703c2017c22f846d002a003c10081eb1a6a34e4136824f028e40ec813815b208e1d5c89c83dd07be17dc87384e309c2139483d8d2f064643fa0a3d0e5027b06940d39100826b04d424380f381e61f7a09ac11b001e2182073c0e7059a016400a800f026a34f487890aa826b04d469d81151a8d04d614a8135027708b469a4135a2060b3469d80ed001e04f469f8367027604d41758d2f08ee06f48bc41359a7604f409a8d3e827b440c07682f505ce34bc69e836908ee0b3400786bd0dbe04cc1aa81bc82770b34076832111821d048178476826b34ec69e8369046206dc19f837b1229046e3078d35007a03f46998d4700b2037488181151a7a08bc035902f22f643ac69c86dd03de440208ac2cd05d60b9c17682e31a5e004469f4113807a037420a806f1a6608b407e8d3a8223089c076902f00e104061668140816303b424a40af8b3216e203ec38f1bc501de14885cf10c101b600a800f217501060cd9164802b01b46a1906f1a9600bc0578d3700fa0a3c88b80af1a6e01f414780411a5e06940368d4309ca01dc6988119022e0054080802f1e121ba43ae8567205a0214043800d1a7235141f183330b76214410e860905ee199a03ecd3f00da350c08080411a5e01f478486e90eba1b8c0578d37034a139402d80150ace40b436e913480fb02bc69b807d1a7603b416680411a5e069401782190c5e0852057c0411a5e02c416c80af1a7d02c60368d43016235342de80411a5e069427280150202159c372902c815f02bc69d80b1008234bc16682d31a7a0db47c440b1815e34ec14380b100ee34c4018802f010a021c69c81111a8902c62b380b0815f010469781a500da350c2728015020203b40898c6300d234cc0578d4d202e00bc04280871a72351408a86071ae502be07680411a5e06940368d4309ca00542de9091015d045603b8d3100da350c0208d2f02020c841998d3f05b23c2484588c0822703b40208d2f034a01b46a184e500ee34c400a8031005e089c05785bd1a9a02c404280871a7235141468111890a181c125815f088902c60208d2f002a06940368d4309ca040480b40afa22a3d241f14077808234bc041806d1a8600542b38d4708e2389c6a5406d808234bc05a80411a5e01b40888d3705a634f416c8d3f0162318c05780770b760b3402d80150062006c0118029001e044c08a8d3b06da351c1af845f0cfa0afc2e385cd0cce353408c8d3101061b6208ac0411a5e02c463180af00ee16ec00a8101006203b41138115090e1c2c7d1813509b20fbc1fc80950da1045600a80ed015e01dc2dd80b118c6089c75a8d39008234bc03682d91a7e0b346a68fa9022a020c1b09098822b03b47d4829f001634943924113850a0a2c69d8d3901da089c75a41118baa01da058c41b003601e2057c0771a8e11d42e68d4c80ef351c6a5845f006201dc1f880411a5e069423980af0836318a057c03100ee0fc41fc83f709b201046978015020204d480b8fa300023bd203bc0411a5e0054080846d0906352c6a28d47034a021c22f90171a8e117c0208d2f00b611b46a581a5002a120c6a280870e921af401884d909ba0fcc6a484110832350475b8c6280db01b46a580411a5e11b40d28d4708be040400a84831a8a021c75d406d9a8e352c22f803100da0fc42dd83ef095e13640208d2f002a04040d28473205a020c3728d311a6e045c13b406d80ee3e8c361811318c602c469b806d1a76) (ReplayFast.packedGroup 6 0x34dc00580dd02221db46a384730ae21252003c19509b2001c35e875300ae34ec0278d3704de00346318227200e00540078d4708e20f7400981010415015e006887918c5001e00a800f028234ec0278d37032a13641668d4b04de00346318227001611f402b819b1a6636ec03a805f0146001c877870e80af002c06e800d18c601646a3840300ad013e69d800b01ba0034631804f0d7a11da02bd0a50002017a027cd3b0e7e003c00a814105d634f417a8d3f06c609c41668d4b027a0d22005c015001e002c6a581a51a5e050c00580b71a8e43c40278d4300ae34dc02d800d18c613bc6a48d4b081a15c4088876d0161002e6a390f1009e350c033805b00ae34dc137800d18c6089c0768015001e01cc69c80691a8200fc204806d0daa1af4043800b200e35141058483059a451403b406980e634e40468d4721e2013c6a1806700b6015c69b826f001a318c11380ed00b2003c1c78069204e021c6a28483228a036c69f828d00de16ec078809507f23e6a037c04f1a86021c6a2848321c101a60398d39011a351c0278d4300ce016c007806f00d20fc48a280db07de34fc14680f080d301bc878804f1a860034631805b00ae34dc11380ed090e120c6a68d45010e023c1f985bb00d23ea469f408f89b2016c02b8d3704de03b40068c6300b243c40278d430906351404386db0e8e1e441138d47090e3534390824d1a9603640398d390fc218b46a485f109d213b47ca40739a8e43c40278d4300b6015c69b826f001a318c11380ed00b2021475a9173204e16ec3c7902f00da35041c7806f1ada22ac6a291471a9901be0068c6300b6015c69b83f9022101b601f8409214501a6878805b00ae34dc137800d18c6089c0768015001e3eb4166806c80c717348ae404f9a8e0f4c02d80571a6e09bc0068c63044e03b40079085009e100c2388d4d00d234e4046828d01b6018c69780b50fc601ba034c0571a6e0034631805b044e42146a683d3009e01a469f829300e602d469790db011637a2039c0571a6e0214238800d18c6100c02d826f044e03b4037c059209901a602b8d3703ce0214238800d18c6100c02d826f044e03b402c8015001e01a481390a520661364067820a80d311c40068c630806016c02b8d3704de089c00a800f034634bc034820b0e1e401c35e88b5000e050c26c90ee80d3068c049405780b603b40068c6300d20a2469c8d4700de350c201805680df01bc6a38069051234e41488d4d01b2016c076800d18c63c4c2ea8d411ada01cc6a2406f80d2016c1448d3901da003463183f900af34d401e822d00de1b14393805680d3351c02d800d18c601a46a1808f0b76173c6a680990276003463188d100bd0266238800d18c6100c07686bd0d8e1d4c3b881fa811f01a46a1805b052a0034631800f1a6a00f4116805f0d8a1c9c7c88217028e218202bc26d00ad01a62ea80f30baa003c243886080b700346318d3b00d2351c02d8d370506175409a40779a7e01b616c90e880b700346318fa51a6a351c69d806900ce016c0068c63001e01b435e900703ca22c469c8d4d090e41d2036c00d18c6117c829406980d2350c0068c63001e351c03b8d39011a41b40368d3680ef350c02d800d18c6351c0478d4520ba1d6c7f780d100ee34dc13a8459017a1acc049c2cd0e7634ba03bc0d1046a350c02d800d18c6351c0478d4520ba1d543b08069001e019404c8283012601dc83686130696353404582790bea1d7c69886b3029e221a068c235011e35146a1800d18c6351c2018069001e034469b80990506218403b906d0c26179c4538d4c81a3016c0068c6320ba1d5481481e704ea1acc3278d4d1ba603441429048819f0b3416c8136817b11c40068c630806117c02c827508b608a469e836d1a7e374c16c86dd20661162047c069001e023c8368d371a8e350c0068c6300db193c0368d4c80d3350c869869500d2193c6a68d47017a34dc41c8ff2817b0034631806d84fa3e940068c6308be41ca034c05b001a318c3278d4d1a8e01b469a803d0fb201a46a5406d801a318c6a3840308be3484236805900da34dc69a822f1a7a0dcc1b68d331a7e04540cc8f4d1a72387481786dc80db0034631840308da09f41148d3d06e634cc6a587b920c61dba034c4e500da34ba02fc4032145016e6a380690c9e353402d8d370b7a350c2dd805f1ada351423d808700ce09f40068c6300b2003c22f80bd050241d40678d4b1a6a1a5c111803d02723524806819b1a6616044544139881a15c486a90a2817b117c3278d4d00b634dc2de8d430b76017c6b68d45001a318c69c80731a820e3c80f83f280e711ec204849080bf017c6a3406980b634dc2dd864f054e35346a3827d0b7a350c034805f80be352a034c45f21ae0d840068c6300b235b46a28d4b010e064c69f81a7017a1b6c3a18747068e18b47f883210be239ec69c405f8826350420b8d49001a38c4631405b8b76003c14188610ca2016c7f98d2080b720643074057849e0a72006c0571a9a00346a1841b0372007c03c400d80ae35340b58d3b1ec6351c22f80691a66017c697819700b611c40068d49084639b46a08d3507f601cc813875702b634dc10f846480e702144228d39043e04e2006c471032e100426f8073001a3a5202bc16b1a763d8c6a3845f00d234cc02f8d2f032e016c23a817b1a86))))) (q (q (q (ReplayFast.packedGroup 6 0x4de4ba850712ed04d64178dff131904ce073821b051e3f52079c6b901e5046e1e5868f20ad045655186a91561044e21485730bf1044631a860a815f185c057410385621f0a080c503192903f60778eba81e71634338865881e303f478f40ed9d2e4362073c5cf1e61037633e86470d3502f60338da8816f150c0b340459a26112c6884043816e02f452e40398072010c0228cd081a30e6c1f740cf803a00bc09840bd949a02dc1d28a52817704ac09381fc8173015484b40b78606293205ac0f5015502ce2358551088a118a058d0770d3d028e27e8424813f3b3c3d485c0813317ec8c58326812b188464040938a820022047c10b02c501de08581a902c501d607a8051014d01ce1cd83f280171a5400588e7059101c630c8e0480df10dc864406d8c3e18d421b8fd280d301a40368cbf044639f2036c22d043e32ea034ce751972089c738405f84b616ba02dcf6d0d2d016630f8f7c80af18d434e404f9be60b22020c665059100f61e08102802b1a9c5d240139f9a2642008c011135e2654281899e802300444cb898c80231444411400f854e0dd2006cc150812347a005c3b7078a133c6e340098c4a16e2003c12f0591001629b8bfc80071544235400180060b340048d37000e34bc000800b1a6a422482c4003801234dc00080071a5e002c0018d39211234d2001c0131a7e002469b8005000e34bc0068c630006002c06e8015001e07ac0088d3111a24152009c00b1a8e00140038d2f001a318c00080bb0172037413f88d11a9a01ac35e8df11c2100461999161226205a42a9809e8013002400040058002001469b800984de09f475e4005800202ec0068c63000a34fc1388d3b1a8e00f408a8010800b000405d800d000a318a001c00b001a318c07e8d3b0276000400580fd1a7609c469f826d1a7209cc6a6826f1a6e02e40038d2f0006350c00486bd214e3dca004c00b1b76003463180fd1a76000c6a1840301ba01c2001c00104e234fc1368d3904e635341378d370172002c06e80c7001a318c2ee8f7905e20bdc70784d908ee3dcc35e40018016000400190eb1b75000e006800301fe002a001c00121ae375a000c00d18c600240008d370006001600282e700231f2469e4005800e34bc00580dd018a0034631821b1a6a08b469d80fd0baa351c6998d4322221efa001c0410012000469b8003001603740068c6300b223448064003802a003c0428087010634e46a28d3103d60ccc898885102d2186c29f86968003004400580dd000634ec00983610d82004400580dd001a318c035804100020012009c0110012001c6978013016a0012020c007016d00160018d3b0022001c697800b01ba031c0068c6300b21d24813900d1bc21af4819800509b201c410683f907b616ec1fa8d428027001c697800b01ba00346318085010602cc69c8d3104be1c32001c0110012001c697800b01ba003463180fd1a66065c3f3870d1a7a0b341b68003010a020c84f4003800e34bc00580fd1a66065c6a380dd018e003463180590e92403435e8003007e01c485490171a82100c6a484d9221e350a008c00d1f4a318a004c0071a5e002c06e800d18c634fc0048d3705b2004a004c0111a76002469f803d801a318c69a803d0016046c0038d2f1a8e068c06e8059207a3d340f68d390ba61b748178ef880230034631813b001a318c46880071a5e34fc0d1800d18c6016400580dd201a34d400480071a5e34fc0068c63045a004469b82d9107d004688f80099a7e010469b80111a8e002c69a8009059a001c69781a301ba0034631804f1a7604cc7fa8f5c809f003463181151a7a08bc3fa4011800e34bc0d1800b01ba003463180590e921af46a38011009e34ec6a0813b00d9013e0038d2f034600346318059001603743a486bd018e004469d80ff1a6a05247898d428023002c06e800d18c601640038d2f0346409c37182cd002a003c07e811b1a661a1408a9009002234f469882bb216a227a020c2cd001603740068c6300273a8c69a4007809e34dc0098041059a1e2c005800701fa34cc6a3819509b203740068c631a6a3a8c87880b91a9615e42b5404f80820b34009873f0016001c07e8d33001a318c08d82f505d6440c69f8d3d06ca013c190834504fe173c6a6404f801a318c005800701fa34cc02082f51a7e039c69c82eb1a7a0d9408d82131cee0a9469a848f1229010600381950016003463180411a6e046c341804e8083002c00380fd1a66065402b8d431a96066c6a3847309de35242be800d18c610341ec801301ba0164020805f07d22944580889d00b5017e5408b2b02ea016e10187488083002c00380fd1a66351c0ca80571a8613bc6a4857d07b2352c00980dd001a318c02c85bb1e2235140208205041228aa02bc0130ea6001c6a3819509b2003463184030f8e375a027c0130ea6002c0038d47032a1364062800d18c6046c2dd888109e2350c87891508027002c0038195001a318c0098d3702361a0c0278d4909d61f5c81e800b000e351c07e8d331a9615e40098d370dee037417a82eb220634fc69e83650385013e005800d18c61af46a3840d022634d2009c6bd001a318c7d2800b1a8e065406e800d18c642a46a484ef1a86100c0384007832a001c6a184ef1a9200346318013081a351a009c195000e350c6a584ef1a9200346318d3b009e) (q (ReplayFast.packedGroup 6 0x19dc1e3840b1022005c1fb840717ca163c33b8a4f11320eac57f85e517c60e2c1038d85092e12643ca8f1917aa1e8477e81bd01da170406285f51d723b6a203c3ab06d629542038b0506363f741a78501001e16cc0fc8ab4880f126c1c5840688172f845a58bf1093610a4423881917de2c0c1f4c59107d1044e0898972871b38e40fc829704af095c3cf41af8bca2f02089c3a7071a2f245e6828717a206bc5a18b7d0226127c5e38655092e10a42c78ced0c52232c35487af17961e6468088ec835f17945e74113802e163c44a8ced0c52044c0a686a913d206bc5e543e9856219cc3d287af1bf50f8e3548bca871b0e9c1f1828707ee0e341f485e517c50fa614383f7071a2e045f283e9092e12645ea840b0d522f7c28f912e88172e0433b884f016206cc8a5827a87d30eac1c58aff07d2348a1c6c3ab06d60e34203c5e517e90e3624d838b071a2c121fbcb4706d62d3a1c6cd850f3a1dec1c683e98a0244ba1f1c5e516962e145f0849b17de0a1c5f8859119da005c4508629022605344f786a9035e2f9a1f0c6a917cd0f7e2c787a50e6e08d42fa832687bb0ac440c8afa846b1e943d78e2f046a08ec0ee8aac874f211c2f7439f856219bc3d243978d4a2f2a1c5c58d056219cc7e7438988521c121c3cbd30d4e2df21c1c65b00ad0e0633f836886f71a9c59d436b875610a46fc870486d310a41d5874d0e090d9e71c8aac805f00bc68b436597e60d8e3528be686a31a945a4434b9a120ac46ab434797a61ddc5f9415f8a9a198432d85430c061a6a0aec0170b4904ee21d813a80b7367432e834d0d421be4651815f02ba15342a1805b0c3e3d821a1c52f0cfe4484388880e867719dc6db80b085bf190c41c42cd9d0e06420efc61f03bd080e00b812b1c11050e0848142808b0114639420187fe3bfa090c6231ef9019e1a382c880cb04b447786651c7d018609688ef0cca134a01dd0d10135009e158820306860b7a011c34b0591005e3f980170bda207c0908023060e238418687fa802f005c292836b002f200c011803b002e207c18687f2802f0b34183806700ca009c00b882500b217a41e5881b100e0e9c2f28843197a3bea01dc023060e048447087fa8047008c01d402586da1cba011c36306a2207c35288150bce008c1928061101a19b42f5868b0fa21e5c3ba8201117e213446180251c722192012c121004a07743c3908f20a108060a78061103632544034061901a141c405402386a2207c3528365102a008c09081d1002e04c40338061067610942c086970c960804164433b8bd6205400b8027083a0f3c19d8f7c86cb0d4440f86a50d7e20521b1c351103e1a9440a803b0a3a454a1a8c5ed00750cee30f833a8697199420743498a9e233a1a3c66509ad0cee2f58bac82430cec09043458ef216348c4433d825a38fc33282c6867721d42f688010ff61fcc184803a866f0894666433387560522198c5550b0505ee2c9817a845b08b467243258aaa1ada191c67517b90a363058611051a3da2187c28b04110c2e0a088088607053456c82070852393213cc67f04f213ea180c35d21b105c6629823b16d105b60b6817102de376a0b6c00102da35da045c08b1135095e38f8256810f11d4240847b1edd00160028e208107020c6c440059e663cbc79d8f371e72397c2248004810b1e842e14081810a02040438d9485fb0bf41808ba3061a28fa180c30b061229da17eca2716420c3c57a42fb8a0e144453942f7810a021c79042f58a9a160a178c51f0b050bb65c6858885d71174886419d87b609520cbc19d1962065c64b42e983620cc46b242e5943a1a9451142e392862534283894485b715342a342d5836606ac1bb8e68859f06240c885531cc90afe466898280bf0a5c0fc805e857b0eac6428d088577127c152c14d02250a7606380d703a90a4e06885e08523142424f856309cd0a260a6825a850f18d4676428384b60a0671e81ea8233059c0b288e9023200c406b83f109fd09fe3548b6e84f71aa45ef42798cfe0e3c83f83f084ef1a9c59e4091812211a2139c5910b8109c60d680b084db0d040a6849b0a760ca206fc0df2165097e251912284b70d0419442138cf212ac761851f042509066b28fc102c1087625591210cfe084e87d84f8832b06544d64211901e43ec890420b8c6a407a104c65f0cca3ae2102c0b70a91045e08b81668403197c34d41fb873e3e1a0f7c4351fd507b6335903483d70c246b141e78c2a18da0f2c6271fad05f62ad817c83c3187c23041dd854e3d020edc6151831073e28c888e8387188472041c18aae21aa0c1c54f08a501d60c1807480ef05e403b41bd8cfe43b20dbc6211c6d06be2ac81ce8353185431c41a78c423922069c0d31cb1069634a858283430d447014137826e262a0cfcb611949066e32e8596801b003460a840508020ff4689400d801a066c20584071a39066e7ab840d1a1d00360068f58833320747a341498b1a141c0a44195921625ba0c9c62121e505ee2c685950d5505d63398ece829305247da416b855e1f0a0b1c5591f91056e2c685c082a30eac0a48c94829f155c2c24149a3121de20a3c58d0b7d00360068f6a827b04f42a3854303621974351413b81b6191409d813d8d2a3f4a09dc5470a86169c32e86611b3a31f435191330c2504e633c83010ccd04de09b850d0a25) (ReplayFast.packedGroup 6 0x5c12e41a5802e0caa0cdc0171f7d036e00b80da806b005c01a413d802e12a2089c629067e43e2038c01712fa01b404c867721da0d5c636807100b2036c1e381130a3e407c4238c9f07b2069417a86290c6a04f45258bc115f62f0c2c685c10f461e5c76f8366827b0eac09e858d1b0a1e543d0893f0b82245a09ecbe306d62fd2089c9770cee43b415a80d10bca0164676884f193e18d47988f2d022625ca09cc7a30b81044e1d58499127e245c4bf8981040e384c77d84df1a45026604c895e81b30d5486c40998d4e260a038c359109d01b6089809901b201b403880170cee43b4255917d041603b442788471032030c17c82110a961544048cc93087e13fc018814080e302440384115863a0df2038c0d90226026403683430de633b431a8070812315341a140718cee43b40e0869f108e0be413d406d81b20264089806d16fa01c410983e280e301b45be811300e215341f1407180da2df406c8099022601c40cd83e280e32df40af83e280db036408980990cee43b4038855100da12ac105901f109e211c17c854b03f6324c21f813909fe00c4179406d822601c42a6897d00da0264143813d035e044c036809912fa01c42a68551050e0c8c09e407181b2044c038897d00da03640898099022a066c09e82570bca06bc28184990c3e1aa45c48a39170e163c67583a303ca2a8c11d81f91c721e543cf87ab0e3e17fc12c84270121095e089806d013203644be81150336095c09e43238a061264354832916f504f65c18beb027a17945f48a51071a0c8a09ec5e50279066e00b867721da160c34f8ea9108e0be479f827b096212cc30f814f08461c540d691130d2211ac0cd8fe107990be60d881610966090213dcf3f1732151a08ac97d00da0364089809902be01bc2f2813d022a06be3548b7e822b446408a86a916f628e45c3810111d638e209ecbd7177a20ac5f484991b0a0e2c3ce8b010ef644bc2808c9481b3044c04c813d035e2df406c83e283e712642818d22827b044c04c813d035f42fc1a886b5068504f604c811300da03640d781f3217e036409e85530cee095c255901f1846213c423833b10d20be440742578d522dec5bf8b8910aa1e4a0f9c413022504f62a9911917062ac42098beb14a20e342f28be881b3005c33b86f30ee5026604c861f1fae044a038c847042101be00b861f0c6a32d421b80d900de04f4638406f8c3e18d421b806f00e207cc32d828b00ad0266089809917a60e1c13d83968133044c04c841704ae0d1c1b284ab0cfe1a7c42383530482152c649853308590d961a38257013201b4424840706c90d1e04c827b0225095e20b8099078e044c31a86150416095c424852906ca10d421d84530d4a2f141a38ab7089627ca229cbbd105627b4558844b812e36ba21dc0ab01ee194a21ac6350f0d10ce7cd85e084af18d42a6883904ad105e04c81130aa6105c255867f108e20640ac8db70282203a20bc1130132104c35a806d1092105c203c81908662f745fb8407160e12642c7877b056219d43e044338d4a20ac5eb8beb1602367c24c858f05622352217c5532231105e35a83648827154c868413b9926152a04cc09906f5036600b80d9018e035c09d4407978a2f740808bec81330264089854d108e101c108c67f0421101e2a6852f0b0502661bd840700da044c37988471fee02742098099082b005c34087728827005c379888a8133104c04c8b7b17162dfc1998b8681331a9c5ee8b0717ee12641a0809888272a8c3538ab6880f044c1bd815f8c6a1a6c0af87190cba1a040ed91331e7d0d46255884f06a6206467686770aa6056461186970282180464984fe868714ac6b743299a462e2204cc58f04760262191c1e515610bc646b886280db044c03682db8aa242e2036c3230cee01b48768b4316960f1c5a083ab002e19dc5188883063a3e2c40c869f1d321794572835305562d34103842b1f323b9c0918eef0462337a036cb4b0646044c16d8b4116762d0c20a80170aa219dc87685831d52213c036814f05e214045a781ad168a444c24c8e4503bd0b6e59d8b43082a153467685830c6a140428f8b4f0f262d120e0c0170aa219dc42781c106a63a646e082db0d6a169a191c11306462d441a8827b8a9a211c12bc8190686160a089c97512a2044c209825704f50c6e18d834f0efe1ab212bc97d103219dc34f833f12f217944bf849b0b1a0ca40a68257127d0ca630f8f8511f9095e158867304ad09ee4ba84070652104c20b827b08330c64871427b8bca09ec24d81af08322e1c5798a390b1a0ac433982071bf241ea20cc4190d522fa220cc49b0b1a10bc0a68419056219cc218d0a104b510be4e089d5056219cc82f81ea884719dc4278271029d107e0a6828284f709ec5c044198d522c0220bcb3b082b1aa45a443df87be194a209c32908230fa44c1440b8cbe198c15b80571f72076a203d0bf02250fde153861f1b910fa6352897a87c3164442c43df8c7617ba1eec24b1ae60a2c34e437b86f62e2c3548bec86f71a9c3528b8286530164089432386f62d4212bc7a50e6e0ca211ac257230d06be1f08b8481330ac419380990e6e18a43d2901f0645044e1d3867702260a1c1fb8bc317762d045db8bbf035e204457d41af893606bc1ee858f07d219cc11a86291faa0cfc1ef43f792ea0e9c08982871b86))) (q (q (ReplayFast.packedGroup 6 0x87c6828d5b1e49097e1038ef281e303c4353896a83bf153488c40f18d4e14d4289866f0a4a1a2c3e887970f5a461c41383a30d4a14e40ef85290c3e078421388cb0c52194c73480f1029d077e33785250d161f443cb91870d120c7c3528539104e0e8c12f86bf00da14340ef81e11ff63e6c0cc83fb07fe340a286c06d0a1a1fe40fc8aa48a732aa40fc8a428a6b144c344831f1bbe0b147ce82b7034e014485e820908e6029a104c621018a0aa410482628a271a9c3378689063e149434585130fa21e5c8c38da5217e14a629481f9154e0bc45524529947a0bc451d4525861a2452289c6891bfa377c43f82b7034e061c88c450d94761fe451c44fd952a3f6454b445988b204c2215cb7305e22d521f2c65f09090efe32f848507ca084a049c7ed077e10ac2ba40078a4e024c0048663000d11c64838c8d12d500f6332803c81bb1bcc06e41cb8a9a072a1b3c61f06cd0bce1a682f2865f197c23841ef8aa207ba187c32f061d027e339809e88a311444dc420f81d23d7a0d1c1a3041d13ee1ea800a81270f5404944f380aa42f2278cf351d420512277c12d106910fe4a9850712a905f633282c302f90b5e224843f01ae447416b44718cca11c479f43cf80aa0f3a0dac67d03690ef61de83b10a4e12440fd84c7035d13b632382f4831b063438b44eb8a1a25920fec499056239720dac1fd036913a605e832282fb05f401e44e7893e040a01ec2b7071600f4109427184e21a7a0c6c3bd07620e2c09e818c89c73f6461844e18a7226a2038c52102c601c206ec0dd107219240e444d98a3a136226fc031087d136686c836f0b0d12ce4a38511128512a60d9869e872f05c41cb41c786a6071c2548378896306f407680c3039a0702254c64d0d41128604b814d1acd112e22580b0885b33a4216449d8d3e43b424ac35304ba070223ec66b08f90d6624d835889270ba40d8911d058d12461de83b10425123e0778492890f112c25581591a31121633284f489070b14165812b0425080e10182c88397072c2c24481829a37aa1a3c2b7068d11fe3538af6880f0ac4203447d8cda19bc58f447b8d4a315a23bc2a7065511d61e283b7006911ce313909a88e30ba434f446f876e0adc1c542cd8d4a2ca20aac2cd02aa02c2236c5550a6111ae14e858688d31a9c3528aa8881f1a041aa8d6b22f6103a086c10d0261119687e8869203d0d6e1ad86411125118609e84d088bf1894134442b8b3616741c542fb85f610aa22dc591057511667dd810c88a71a041ae869e86370c6c4cc44519322141c4cd444d987631448948c24889712ac6db4449894a153c21dc2050216152221bc0c71f1d06d609e8666827f04fc0da418b839a062a219c6a5146910b62288c1e8857298c2858a66884700741648051034d105e25884b3087e3c742a3440f85660c147358488871704bc1c543e99dc6134a1cfc10b02cd0e2e09480348637141c4c7425f8a2e097a0a5c1f9046901c60968071081d022e219910680db052c045831b0296022c7db806c870f0ac4091c23b072d01b61c5808b05a20e1c0a5867700da0c747c5869f08ce0d4c7cc839f1fd243b40cd81c1024602d4497825112fa245c66781f90fa608c474e43e38ac6217a1d9c64b19d90e7e20590d109960b1a1c5c08b029601b488c831d1f16132c165438780da022c0a58191a17e0c74096833d1f1613040c8408b8116052c0368467070e148c2f2806111fa24bc4af897d12fe25cc02f8916870f01b488c85550117022c4af43718aaa44621b3c2ab0ca50ce62b1849f10bd052e4c180990672052a1b1c7ab2331052e0a583e882ef08ec72d414b86c60ecc4a8806d0132155488c8867103201648688371125e05dc1588555223224bc1b3823b029625e21b3c55521a226020a5c4a51e7e060c0a58427065a462c88d41778aaa0d9c57d8b0515fe08ec2528f3f0306052c213817722350dc688c88191eb60e7c1f1837113d62ee45ed814d23320e2c214849702ed0dc6158849f06e205344c0858f04760e1a1b8c9e706e227c2203c23b11710f8e1b38afd15f62c141ecc14d093e0e2a1cfc9cd155e2ab455a8a93029a127c7bd858f073e1e0a1d9c6b501310dc67bb919886c702641b18b4b06e20ac4036855510ce0164868911917b22efc5f88ab304761ad44f7839717c2129479f88470306052c5f784270b2205dc2ff43978852127c0a68c8b0a7900ee0c9855d00750e2e2b99198870f1cf432c437190322c0a1b3c81913a90d96251832286b305347bd43578476446a1a7c3710d3d0116022844d0892113c63b41918aba1a5c71f834f0322014c8968114869f213c1b782ca85e70d3c6ec82f2859b399434f418f859a063a1a8c55d1846407c24286ce80c31574030433b99e63fe2038c12d00e10a4e3308665052501c63328e1e80db01b40388fb706750d1e06782c886870aac194433b80da01c419cc34d0e5e17ba076c1bd01d90cae1a6833906f235ec0e3832984b21a82038c07112e903de07b80aa80bf163404b805e80e3257c038808b8d5225ea00bc0170115013e00b804e8127005c04941c9802e07220fec01703f90c8e00b83b28177005c05d400b802e002a076c01701d90be600b854085eb005c74c42f3802e3a5a12ec0171d3d096600b863e84af005c6c14213802e37ca0fdc0171b8d070600b842a835f) (ReplayFast.packedGroup 6 0x1ce450f4039840200dc2e180eb0442078c01c81ff0e021c0c398875106260b4c5ca8cab089e0eba01bc20107fe00da035c06b057d037e100822507fe33dc67c83fb19e90296109859680d723342d5405d9d0238647838f0b1e1e39442bc84e50a6e30ba01bc3150e621b0c114806b01be00da01fcf071e020fec7864025804a030401f8347004a185415383730c9e03bc7ce8d6f1cee017201fc0250c6a00940528025068e00fc1b68718807f18546be837d058a3e743278e77007d030631a80a58c2a194a02ece4b1e0617ba01fc6630c1900de01f82d31aa10096012804b03860d1c2d3883100f60c7416488c501860aac07c852f026e43dc124805c804b0d1c0608025006e0ad47ce88c50dea21cc03b824500b6175a01bc02501820d1c40c8249006e35bc09b8107060e0dcc11381fd014a18742f18857020a323c7f180f505920bac47340a5826e01b44878c8f01ea02d40528059003e014c7d385c8844f086410a85d50bc6175c036805904e9041e01b8d6f026e03041a38249004a20641658fe3020e323c1ba8ddd0462243a083c2c50cbe0d3a01bc107004b03041a38037004a0ad460581b785460db41228334816f40f46ee8378804b00dc18e852f026e0d1c40c80250c3a178c10c80b706f2194c2048699036e245c0fec1fd1146335c1138ebe83fb3bb41168ea6836f0d1c10c800d0bba05bc1d185b501a20b2415788a31252249448e891b124e11f42c88e1481a3015408640b7806e193c1b680b71bea0b2205bc037063a14bc09b802510ae0aac40c80c1068e092430e85e30c9e0db406882eb0b6a2b041d18219060e047402a8ead021a04847eb8669016e260c34587d10eea12fc352898c816f17740b780b702172494489891d124e2484488891f0b220ac41484105820a28842c88a1e816f02dc085416f99ae3b442018ecc821724dc103892a81a316e432d869c816f02dc1118c7b04a633ba05bcea71b1a094c7704025806e0c740608347103217bc036802506f2377405b83c70c3e1a5c329845d0c7a03fc17940b7863a14bc09b8361001a3e6c2e685d10ca61a5430f90ed07de0a4c0688031003e02dc16180ad0bb1009601b831d004a17ba082ca23143628445078a1908fa07f202ec1bf191e23da022c055079900de060881906c2172c1be8377058a3e7416584f3055619443278e7b0b3a197c33182e9023a42f443e8697003e00dc02880451ade17bc2f085bd07dd0116297852b0d1217942ca856f0aae1534221816f033208040828299008a0172060c34703ba070c0db80f5061e0dbc88c87871ae62314244810b01810c3e0ee800f061e0b120dbc347036e0d3482844098bc64572188c06d04eb0f1c006416f82de26020cbc00d00d905be4be897712ea400c4b941078a5e1a3442980efa11a14aa072c36d01c3193c3504087837e4082041c58f057502066728f0108123c3202ec107032e0174040808305a632a46558caf08f2123a041c0810106275c6da80871e4605bc737408380ba065c08380ef01c232646588cc501ca020a077c19718d2319c6328c7901de020a114c22920d60c4439886c301be36442048d9681c303847ff410784ea09f467840fd844208a46598ccb1936335465c8ecb032e041c13a82d301f910062068ce308023382206c405081a3c12118ce29046208941148cfa846333941188eec8bbb339478384031e19080610088768b67264c4d989a50b66261a2edc031003e04c22ecc1bf1bde23f448083a511fd175e06280d503ad0a6e074826f05361c9481790331d61172e87184f08b930fbc00645c78b9a00322e2c231045e08a474e45c399a633541fd8cd0820b0ffc08245bd819a13b6276883887ff08a4100c2010812100c77d420184023c12075cc7318f20fec63a406b862a1cc4361806b01be03ac6d883ff1b59041618a87310d86041406f85bc8b83015416545bf9a4e33ec3f28d2c8b7b35dc2018d7483ef0c5c63681f68b5f20c4736806687cf1554705419983320f9c70d8d028b5726bc284899e83f70c5c0fd88c503ed169e41882ca8b4b20c4736859f8592199426a459d9da640f22cbc38b058d16568ae8cec8b273cb434f457d94c210a453e457584762b2a1f3cd7f07f633f21f0d129093219d415883e084bb0f9c12e4573867e20b42e0457191ca13ce27982ca8adb163415e444583c2111414e814e8ad719ac3368ba088972e441d58b96841317f422540a78412029c0d345698d4a2bb22b3c4ab0cfe13e22b2d12b18ad013e31382c9009e198c6f2404f87aa0b240278663115d05ae34587d10b1e05ac5c7444b8cfe112a2a5cc6b034a3ec406d4549861a0bc22a3c4bb1869151632f8d73061e1a722a0ce6300ce0f140fd453f8b1e1f0c15782c489f7163c7e744eb89f60f5400382c91cc60f1410940f18d4e13ac078853d0d123004280867f21b2161c18f81ad1f3a02c2275c6a71ee2219c07884eb12be1afc7b8438987560e2229ec9630a2225a229dc0bd09090eee1dd800681e303c4353896e88df11bc47240f181e21a9c49e446f88de0b12289c65f0a6612120cfc91b05e22462078c6a70a2603c4337819f0d161f543d3891512be178c4b68591040e17042e1862907b6407c4b24539876e084a292c61d2249067e344819f0a4914d60c381a68a53183c79886528a2717ac078450d8446)) (q (ReplayFast.packedGroup 6 0x58c28a8361032e173407340bba2820622052cc870062110a004c00901170db4012864f21f101f62be8a90806b248c0cf89288017081c48440098012022c090808b0012002c012861d006a0b24332865f0cc60ae442b85b90ca6160403e83791fda13fa01ac61d0a2e3ab42dc86610cb6166c42b86530b0206e41bc903109fd002e0458009062e00942f1861d017616e42928ead0592197c0528484801300240058093068e188c18e80930a6607dc18b80250bc602ec2dc83b50786084c01a82c9095e042413c40bb8cc2198c32d859b1f260b2419d84f48087035c7fc400b804a002c164865f063a00240fb817d0a66121402180ad8c3e029603e86528017010c02a800b026200c41e64043863a002c29980090c3e17bc03685c70ca5002e233800983ee0c7400482c90cca197c0218533001602942648236814b135c34a83de8017002c2a0404380120b2415c8317004a010c043c71b1e4d010e18e80090592010c28a83790cbe19947ba81fd0175010e01280090592197c24282b90cca13541c7804306f23e9c39783f080873fb4793400983ee0c7401282c3001214cc82d812f010e149c0564009801201d418b907d0bae0dbc18e80fd0a2a0d1c75680a503fa010c22f80af048a323c50c8a1d142e123450a404383fa010c7a88e2b1e020b6451586a5145903f60fb80250946149c09780fd05f204142db8025094603f429381f7025e0be486e810589a21a542dc40fd825e149c01282c303ee0c74056c3650bdd002618e80090a6604bc293802509460b0c0fb80fc80130de4818831d062e00941b081050a2a0d1c75680a503fa041c02880ad049a04dc0218f93001104de68a8f011e5e3b24137820e820f0c7428a8ead206200941b081071f26042e30e85b8820f07f42f780430b7634547808f2f0f360a6a082c12f0a4e009425182c303ee0c7407ec32301d717bc42b84cf010d00960128023106201e403d804b118a006c0e680fb01d30b3c1bc40df9c6a453c65640bb9fa224a205bc061078d009601280bb016e17a40128023017602dc0c890bf078d02de011852f0a6215740968e8f10ae014c23383cb071e157442b812d1d1e014c1e583951db207447c180b711de197c06f91248177009401180e901762b041c780ea81df15742af83c681d30c7434985e90cbe42fc163812d078d02ee01180bb00c2215c01290b9078d02ee01280230d2a15742a9855f1bce0f1c05d82a703ba398419581a11dae092a05dc025004615742af83c7103200e405d848307263ecc6f385c104ae0be42f18145026e15642a98695058a3e74165865f19ba06040c28219051a0bdc1be864f082205bc2ee810b01fa143205dc023004a206407286950aba154c2ac81370abe379c1e385e30b6a08647308653065607f40d4810b017500960748025004603bc18e833d0a56434c81140ef8046019429740eb8ba20662074c02500460d840328d6f026e215c34b86510c96187c073c06d001a17bc2dd85d503fa02040218ec91a2a3d9479788b104fa03a43ee4025804615742ac852b004a00dc01140bb8ab2104201bc55f0aba1a546cc887d0b7207dc331859b040500966b78819004600941628f9d0596197c168818506fa0aac27685ee804b35bc34a85ef004a0b2432f806d001a1734329836d0d3900966b785ef03ee008c2ae8553024e02ec161806d001a17441cd81c48047009401b831d0046169423685ae814b02dc2eb821481170c741d3402381160094293803703ee008c1e283b7014a00d2045c037004a07dc0438023804601b2043c1b50115008e0128527006e07dc18e8105010e14040358023025e0b0c263806b0aaa215c0d785ee810f04140128037063a021c29884cd09820f9c164865f0cc603ac07390ed221d039e32585ef1f561cba043c105006e009423380a5010e07740e19119221a133c0628787118a18d412540a588ce00740198f8303f6133c42b4087820a0094293803703ee11d4012803703ee0294233810507ae0c5c2938145063a0d842f785bb010e43441f4869709a600d4328864b05860e3c82b816f0ba607f42ee81e301de1c1c81986ff0e4a16fc6d087cb191e0924122832104d60a2c14f8ca103463ca2043c037063a17bc0128467020a0f5c18b86950aaa153c26782c9118a197c3318117020e039c73983ef1f4e021a083c38f1ce6039e81e80e70ca504160828033004a00dc00e81fb020e0c7415b81b50bde130c2d14107820a041c0dac61d1a9d041e082803700660adc18e81070cba00340ccd0ed07dd041e2d185ee820b00dc18e802503ee022c2f780a50a4e041c298810509a9041e01b831d004a07dc04585ef0a4e15540338105825e0b0c0da408b8c3a16e4331859b011503be458820d04de3cf2075ccd90049029633284a701170e2c16440378b4e00dc0128819058a0b2c332865f0cc6434405284cb099e35bc05785ef0c2a18cc04540df8c96406201bc025006e155434b82c50cbe214a052c59d1f2e0dd201ccc6d00fd00de01282c50596197c01b84cf046d00de7ce830f058a0adc12480371ade198c332802509a21a542dc806d001a17bc2e68838806f0094165812f058a119c05682b710323e7403f80a506fe198c33284f1096e0d8429884cb0d1217942f48697043219442ca83a100da109c0cc80df007200dc1288a17143a) (ReplayFast.packedGroup 6 0xa361e89198851729c44e28a7514b2128451942899c720b72114c0f1191209c4821822902af055c555428586123f6a132c26514450a0e644823d208609c4141815795f22ecc5d18b3f056219cc2c681571c7109ae354826b15b50a0e3548b6f04d709ac62d428185f62a1453b850314dd09f6352827b94fe296c1788a6684f300341bd4275965e31641418b6e84e303c46b0426f8a062ffa136c72902e908a6078822884d731641c68c5481c7187c31a86531cd21c6414280e2845308a422a827f0d52311c597841f18b108a653e8a8514ee158c114426594fa2a444e48a77145a28dc1c38a6083c318742dc8c8303c1095e12b8b78845329f453789c9145a09b451b40f78c3a366472a821901ed06d650089f713fe278450589df141a16842148671045103de1298297046e03dc13282b104ae225c14081b484cb2c1c5878b21164e2ce41d285050901095e627841f18c103de5bb8af116ce2d5c5bc82070852025c77580f71b15094e511825195362b8455089d3083e2b4a11bcc1d163230ac537841f16bd08c62f5852e8017002c47c41d38d4a280a0e5c54d0b0a072c0e9836f065108b62eb83788453164420342279326461c4c74225863e08762f58008842b2a5c1038ad082b305644da4211829a3932107c4e10d4a26b48c387950f56255c49a898523322682101c2030049083661c8b6f188e316c50383d91811080e23e868b0fa21a943cb87810402461c2b24201980a30d46298c4316d2280c0a6918c83ff10a474641fba32a237c1a483bd0a61078e6a98b9c8217176c067810a83632ec45ba8c5d18522cd40d88c5f19fe19cc15888ba839b07345d841db941630fc6268ef118b104fe06d835d027d06b62bf8164829f407c86c864106be06b40a741c9a03e43640de86411bb207220bcc1791d5d06d60da8b7683af30fc6158c11020231620e8cb77141631341448b36839b2dd41a08b34815b02b462f41b183622cd20e2cc0d18be2dd45048b3518962b741c38c3c836b282c61f8c4d1822048c57041b198be2dd444b8adc835f30fc615850318b106a616b871d0891068e479883b111221bc45b8c6f11b505f63fe87f10fee1ffa0b9cc93090d023e067808e827719fc25580b10d3e13fc0d8813a800305cc6e5800082b305644a6417982f205f4138419995e22cd454d8b2723322ce20acc95d056206620aac1590cca197c0aa419f996e0eac644419b8b62456c2c68c60833325344c489b9133e265433981978b1a126446c415f82be3abc2a6829d082e09ec2a184df1e39064655589e515f22e4c5d18b3f174e0e1c5da41899f8e2eca0c3d1190c42061c134417d8cba3cfa0b7c5db1d5a0fcc00641658dae3fa434e41638692237c20e853082ab055479f414982ca06c434f41379b7a368c63d8db91b6642146c641218cca197c1468391065e10f406b80b0822b1a9c29e410d8d121a943538c8920862e7c22581491755042e2d488e282130e0c0ed41078c2a18d42bf86530cb639dc0ed41058976138a07ec43d0d42035c07140f5964a03be7788b1c81d719fc2b384a9016103a6252854f025a10ea073c54f043a146410840df8c323df205ec6a51351023e37a808f01aa09146e840418d2a010426940458bb6011205bc12f08c102ce1e28538815b2dd411d8adc8153063c05480c302d1022e616857516bd0206832826680733f9c131403783560202012c9bb121a267c4d3895d136a26241ec893880130024012831d1cda20c4164866302160e9a012c5a70013206401b8009004a00e439684b0810f315c5418207165900e601c8037001212c4012404395be2b242b68abc806f206401b8009004a022c043837d03a603b201bc00921c6010c01b8009004a42e428d84f3004a19e416282b90cca1794045811506ea1f1405981ad0615010e40c80370086021c01280bd015a00241be88471ada03b4059c0f508c5021e636826500fd010e00482cb016602f401280870012010a059c2a7007202f40438009004a1a0c1f6819b05aa02cc16386650a6613e2059c009054e02f401b8767004a0fac1f68683054e00e4151861f1f3a0b1433280b71ed2392c0594043858a199432f8042817b021c004802501160df405e8513058d021e2338036808714cc85e801f07e2010c27c40378012438c0128037054e0aac043403780120b2c00480370bca009433c81151f4e146c162866301be401408640df80120dd40d68081004a199427f4037903200da05ed07d0a6613da05bc5c1017900de01b808b855600941538087807203b201bc00906ea00dc299837d035a075c05f8847001203ac1654037903200241ba837d035a075c05f80250cfe020401b85c1010e14ec16340878cfe3ab4251812909ea13a413c4037804a00241ba837d035a020433f80870a2a3e6401b4087894613e201bc231006d020683e9066806f245c48880df01020b4c4644009806e42fc004403b85f2199a01bc08b001200ec01b80870b6e4252043c037007600240fb831d062e00946c98fb30a6602dc46282c90cbe121405e8053010e03a205bcd931f6604ac16183c905f2380201bc009007600dc42b403b8012039c07783c71ea6009405b8517025a07dc01d911921a203f46bd80ec81fb37b41a88e6481cf0024073831d004a03f435a853281fb128c6ea40e7863a17bc012800909de)))) (q (q (q (ReplayFast.packedGroup 6 0x3a451680f714f902c66258a8b1412317459a841f176100d60588b6e802b001430d8c81000a00d430d9125002a26d421a8109807a02c438480b101d20ac43da80f7021203ce4f289ff1416127c07981ea821303a405887b5017b1aa45d980bd1745041e0dd897081ef2a3c53b89c9017b163419c40b1975e311c5428a07029a09d201ec27f167d0056002803d086a186c892847f00ce1a94186847d016209dc15880150d4e2eac4f18b9f0b1a081c24f865910be1ae426e82e081630c3434587d10f9e1cd43948277016202f45d58b9f0b1a139a05ec25b03d6053450240b1974a07ac62240678d4a1a9c521403d800a00d430d9125086a410a01ac3bb00460c7c13882c4800b00140588035007a102c23382db00ce02f2074c0e9164219c459b40e98ce619d461f40bd856e0924332865f1e3214b400889b5137624a449c81f91d4e3acc11d8b77040e2bc2033c005016200d401e840b08fa119c332865f1e320abc296801100ce3f4405e812301ee11f477b868b042a1f4432b87c30a7e388a033c01108fa0c1c34587d10f2e3f440f380bc807b00d4058803d00ce02d6008815880ff2b2c55f8a9b15c22b3457183ab0ce6126427d4067800a019c09080b1007a199415c854f0212081202fc05f15a5019e05a803d806a0014332865f1e3202c401e847d01d20484033801104a211f413e820f0179019e03f80090572197c332854f0922019c1028ec105860b5c21384390a021a7c17a83530556070481f810704a2333a083c251020d03a60908035016203a4063829881ef0c3449540e9816200d409080e9000a0abc07b828f08fa048e128820281ef1a946028c3514062b546218b69072e314a074c47d04a20a2201ac059000a0cbc01a80b5824202c4012405f95962afc1b48ae2806b0014197803d00fe02c4332865f1e3204848768441006a125434f4035856e092423e807f001219940c682b902ce0abc183803500be267418d843f05c61144463823b0515017e34587d10f9e1e5c02f80b50472195c358858f1c4502d60fc91870b65017e059805f158d02ce4d1849b0d6226cc2c889b080bf306c5fc89fb182e2d6c0918c26806b00d428088c7044e02d42c3403588fa00d201ec0b1000a199402f812101e202cc074855103de3a4c01e828281d302c402f80b308ce072a059c05900bf017c09080f12095017e0588005065e048407881c50322099412980e5052e07e411a805e8163087400280b30c46198c32f85b907860ed410980c9016102ce07b8005081602cc0da811d058603a411241b5863e0b2a059c0f10cc618742dc80b3232a068a090c40b000903de002832f0cc6048407881a304ca06442f5861d008616e405980f7036904863318617024202ba138cf67016602ba12bca85151e28b451b8a7714de27245488a7d0b2212641f1408b9596022c6638bfa833306641e88e3884a31a9411bc921061a251a0abcbb11492055c5ce422581e22ebc57c8bb317462cfc5ce83e1176903a60788271050a03c47c0827108aa03a414b8cb70d52025c5978c591b36081c3078d8681d303c411e40e581e22ce45da82571419001600282c4816f08dc4fe404384a22aaa002c2c9044a010c18f8009000a0b6c07280b701d214040088ec107620b5a074c11d01d2033c2968249125226d41498acb157e2b348018ae2852707e44ae8eb303ef08ec4dd40e981d204262138929136a24e40fc89bb0b1e257411d8870816f0c7c00282db01ca0c1c08e847d016e004434587d10f2e1dd413e810903cf079c1474109889a1a942a38d5c816f0c7c0fb800505b6039423e83070a9e03a416b842700660e4405b85010d161f443d681070212083e14782038d161f443cb81f91c72461c23d41098d4a314456a81710d9a314a083c68b0fa21eb4172876b0d4a2a0c1ab8a3481cb185464080cf01c9001618f8307023a0014233861f019e14b400880e5020e24e449489b503f23b444d785771da9041e008847d0d161f443cb8775020e04240f386a5159e3f6456241e783f238e48c389b68213113408286a51ab9041e23e868b0fa21dd43528a67097629ca072c6350ca60db473b8108800b0c7c1148009060e0394067852d002215840838697040611f40028289009a19440fe40e5863e00240fb8527025e039401290d10996079a101c939038a09940fc820281cb04bc18f8527045200240fb830708fa0a4c0f38289000a031e10784e103f2017649a850b12650016183847d05120e7c79a820301ca07f481f8f8f083610840638441000a087c02e8f0c85130a2414cc9210a1624720f3c6150c6a43440ae860b0c1a133c0d08243006610f4051901b03cd0a4e23e83070a02132c86882030d161f443c08289040207e4147c6a512690806352820085131a2c3e887ad05ca1dac3528a8314b628d48cc8a788453183c10d828f0459072e071822880bf2ddc4f08b5700be2cfa021c22505920c1c08e831f03ee01640e58f81073e0a4c2ed80cf0432041c0858443049219a40218024833707e4144819a8087010c46382e30636114421f899d0476089c145c1f9040e3a6a113c28b0a0e246a021c68b0fa21e5c3ba80350532089c02184fd0b1e08e432b8fd902062a7211ccab905e22b0a113c1f9047238e48c382270756303a14cc105131d0a4e18f86bf00110a4650080971805) (ReplayFast.packedGroup 6 0x311c62d8adb040e10a411d8edc816701f453e8a91016e288a027cb5716ee28dc5788b6716f22dd40278aa0810f128c33f80a510ce02cc07786a5138e273c50189db0562021a077c67f02921a9405e80df01de03ca07bc67f09e903ce5858b23165a464c54c40ef8562021c56b8abb06062b3a074c20708520842043c1f9010e08ec8c387950e661eac19381131c5d021e0438c5703da449c71c40df980a310c56a8c53085205340b88e5a817b296c53c8a832326287205bc14d02ed02ce05280838d4a2dac51a8b5316ca2da45768a9f16da013e214820703f23a9201ec467000a219c0ec831f094619fc0a4820b01e202946868035007600f2024d17707b900f659f8b5713c22d9c5bc81bb03fd00ee66081d9020e38ec0a687b2806f0f3c16440278012436428e84d90b0e00dc12e4023951e28b451b8a9114de29f403e8a230ce6164424d8406802b00242518519039e04bc09483bf007500164238004801f179c0044005800a0054011803d0c420a9c10e87870c52003c0138011010601244da804f05b604244a6404f81d2013c58c8b2116721e4c587404f8562013c3d881390ef2075a027cc2d1882318424c804e810703a45458257145a28dc0f282b102f5009e00780e9002a008c002803d043a0a9c3c386290c423dfc0ef8c33004e01244da80830f62163c3a582b11299020e4a58c610562013e103858d20f5012607b8b74804f298453e8a8b15220e24537400f807a001415387870c520874310800907f2008c00a847d001e0124008804f01621f443ea878101060b6c01380850f622c9459480ef13b9009e041844708fa02c43e787d50f4e1f443c0824d0562009c3d880b30319009e186802702b626da041c47d01621f5404180850f620b32058c2510d1502163528b2c810711f4186868b0faa1e9c04187b104e626c2041c47d061a1a2c3ea87a7132602f44d9404f88fa0a9c3c38629043a188402780f301060b6c090810f02d60c3449d4083810a15a2027c6a516d90126007801508fa001401e821d054e1884011804f020610cc082808305b601243c3862901be0ac44884083823e1daa027c6a51505003e00a847d000a00f4153862105a200240118f7f03be1e1c2f58629016202dc086804f05c6020c0c887b10faa1a2c183849d0d32003a0c8cc91161a27745988b25031316441524083962e2c4c5848b1101062762027c2b1061a062434587d50f9e013c3d880b283130c6c09c8450809f1f543e787a70f621ca40278c24821b11f44a5899d05620c3434587d50f9e1e9c4c980b3017b056c1788c0e816f11f405b80bd0092040c06f82b1144a26fc51382bb1451040e2c78591150d037e3a587b1124502f65358a631386295c22d8a64816f29b45448a5f151a0ccc53a40b188fa10fc489808512962bac5748aef0f262b9a042c30d0d161f543d380850f6209cc5b8408588562d72027c5910ae605d2024c49b114900f60118015000a021401e80f11f8500f6002801500460214078804903ca00d402789b5007a0ac405e404f800a0054011808501e201240f28035009e04743548224809303c4024809503120d040e68b9d17262ebc5d181f3176902565b18b7916ea2dbc5af81f316ad021607880e91efe077c05b8c33016203940248095010a2bc44ef8b0f164e05341608d0a810b163c07480df010a0ac408187a517661cdc0e840858756163c5bb8b6316ce081c6c28d230d761e5426d808482070ac42c881030f4a1cac3c181eb174e0d644f240df96ae27dc6088b93083e300a058c0f115222a3c5168a371392292453e8591056205342184049863e15c2011c015000a008c02491190c42119c892854f01620a9c3c389b50c52037c07b810916422cdc4ef8b39161e2c9c8ab82ba821303dc4dd81390f621e140ed40f796ee2bc409c8b7881bf2a1407b8a368163001488c854f0c4244940248023021202560588b7480df3b4c10c4049800a008c00a80f108fa11cc1b88621012a0a9c3c38629009201bc06f810d0d4a2c8c5968b1b13b6020c585410d85621a9408689ad0b1e1d2c09c8c45093e30da09cc58f1dbe04e2086c7a70f62056c62b40df88fa037c5998b25161a2774598845b1639037e270830d0d161f443c0820080df248c3528a791506271c52d808314e50126352895680470f5427583bb00460c7c2374015800a186c00a80df194e18d403780490e320cfc3c3810d007a3f0c0c4c0e90562410c0bd81e30312065c1d581af0b1a36143ca872902ea06447e7419784de30220c4c0e9056205ec0f18cb7033e235c3958189056216340ba88d50323126417e417b951e29dc5378281032e2982086c0050c6a186c06f8787002a01bc0248ca70219047e3528a5b14e60ccc54041058d4a299a07aca350a922d4a079c6a516b1012631a85990dc2330c07982c8804f10b423e868b0ed61f443e787750f021ca40c6810503a61dd464884b900921e0408f802701ea2ca2013c2b1004e3d0c15887750e6a12e40818385075a1d3c823817b029a0cb40f4823e82f73124469817a831b307c60d89fb1de2305a06fc0df002a001488c856107ee05660798dfc821f126c08741218d4a2da205bc0b71739037e002843501be03ce32f857e81bf001400a863501be186c32982a10afe196c30580fd0bb60b2205ec0f70f6a03cc07480bc81ef)) (q (ReplayFast.packedGroup 6 0xd600282b5001e005c1a6815318da0d0c81c4017800a0ad40078faf069a005c01a81e5118a01dc8284035869a0ad423382db0e32023c4624027853224a200bc017000a003c1a688c520a201d40e14017800a003c1a682b5117a00247ce88c5004e1c6400b8347036e08b41224017800a003c1a688c5006a153c01d8016808707f409b89c914c2025c511403ba1ea1a8200bc005118a003c01a834d056a002401387191f5e22f41bc8fa70bae005c3648182806b0d3415a8faf00ee03841bc4033824a338410f8cf6804f0d3402d86a10c6a1afc047402381fe096200acc8910f612f4821401394de288c4e48a6100fa2a2c04b83ab1b55003e43f8005800a42fc0028013085e004c0028015001e0b7c019400f802a004c00280270086008c06e852d0022003c18f80f11a1a2ea411e8d6103f23b12011c013000a3694011804f063d008e09681fa802b00140098015006a008c0218033007602d2021c0050826004a01ac005002600540118413006611f4021801101621f443cb805f006a01bc18680851b8a24aa01ac47d01621f443cb86a50069017e008847d0115010e0028013082600cc00a803b825a058a01ac47d126a26a471c80868047087401140338cfe05cc6114023802a00140098553063e3694011802721a208246b0803502ad009e0028df70025008e00280130aa643440784015800a1ad40028013063e05540bc82c68027001485f80150012179c00280150026017c0118033043a064c0138621054e265401d8c11161e303460981390c521e1a01dc9a7093626d41d5803b19d612e41a28c608077004433f8369137500ce00a84350045009e5168a3714c229bc53e8a8b00762a3a011c01300be005400280650066010c0118abf15962b4c5718b9b1a562b72011c0430066001400a805f00ca004c00485e70046009c4dd807118222c3c6018bfb181a217471c86730562126c7e24071937608ec4d38429006e2cd462e8c2905621644339849b117100de146819a8067001400a805f00ca00248688695043a15fc10586350816196c296860b0c1a0684121801d006600dc21e843701450196096855d0a4e063c03280c302d2062a032ca6900c9004e00290bf002a00242f3801280df252418689228027017c0218015000a0b44037807109620c1c00984b3059a1a9403f40138d4a004a01ec6210a95004e002801505a201c407682ab1af60cfc258830700860244037805f1352020c009858d007a05d404f872b0c521e5c3c38e39173500f601e8b58810719bc0588083010e09b43e7407180860244037805f08fa004405887d10eea01c41868237128a25244a18101128101c623e86a500e226a2048c05f1fa1022e352823704f501fe595866b00fd021e61082f1180d020e33780f516b101fe58a82f1161501c64c682f1130901be00a8005025a15748798621038e149c0b48ded00c9017e00286b50029013e03880088087087400a403d8a22255a01dc58d09360d2a013c09516ae2d7c5b38b7507022de200ac84702b2001407890bf002a009c18f8da51a1a01bc4b880b5037a11046af887b196e1ed43548429165e097c62c403584d60252013c005013a0724423815901e200d44108026806b056400280f1063e369485f8015013a06c4011806f1a1a00cc1248dfd055e197c03f90ed03f2110475581f7010d009e002831f09050056002831f1b4a42fc0ac80f10c3a215c84a88910bc6120c03780330bd6145429985a7002a14d46ef40159a1a0c7c6828ef70046088c7624005800a06f433f80150956082c423869f004e002416d83530bd6090404890c6804f001400a901f0c8219fc34f820b063e0d7c24981b322ce04ea00ac847006a0b4401a8009002a001433f80ed004e17ac15580c1014a00ec89d83670c5200f44dc89b5125224e471c87950f42056c4a6403d9fa21a944d4803d09662cac54c866b024500f64d489350cde048c0fc80132256449c0ad403b806a001407682ab0012030400a85eb004e08a40de867f0882158488c803b007a008c4dc89b50b1a017c0cd81f90f2a1e7c3d5871f0086013c4fb91991419013e045894d09360ac46834043989e0a4470b403d806a001400485eb002a009c01e904f0d4a08dc4fc89f5140a280c33582f0807b1a940028035004e08a400480ed0bd60aac06081bd088219fc00a80a50ac2446401d80ef07a6052411b80df017a03cc33782b1007a14040098b9b01ee163471c84971f8900f6101823915762b641b48ac48077020c0274035800a19fc01e80f10086053c01a895d01e2343418f81490075010e01e8005037a11040788d0d063e005433f901f21b2409479880c3010e010c3108d55014b0d1c1ee404381e205240d680ab00460394021823b1e2a395c6c78f170a6e0a42043cb5716ee28dc5788b6716f2081c2148ef2807b082c0024015800a00f400a884701cd00f665a82d101e2208200ac847000a19fc0a484a310ce3c6401e8009002a0ee428c857f014a01240ee80f707a6021c02780ad1392282c4ef8a0d13a628242c88104815b02cc05b80ad166e2c3c59a8199153502b605980ad02062afc5718ae101d22b4a081c1030b1e08ec0828c11189a05348c841058ce6081c7748e38820731846278207029a39442bd8e4e815b303462e8c4b18be02b410384291db902de5978c591812) (ReplayFast.packedGroup 6 0x3fec03d804d118a0b2406180f90aa602ea008cffb002201ea028c0090bd20c7a016c3f507e600b42c180d7003e02a46d3404f801a1a3c039404d9ff636fc03d40498a12240a021c917123a24940ce88f48077245401cc6a9124100ce63f80330806095201bd15d0d3500d62f48002801f0fd48ae800e8003000412a83fb006705b4721816d1ad2373a017c001037e0ff412a402d9e960fcc1cc8542804f19ec35740258a1e258a011c6a91229008601085c5066e3322010c22b044208bc66d401787520f6c3388fb50ef21e9c34d8629028d00560f88544802704940198cd2802303ec134400f9a42194a002c6890007211c002800301b2103a001c003000a0acc16488ef0d02003c008835b030e31ac88c862101020aa42a98181030a0f74024802f037a04fa008c00f0006001415982c90256049c40c86810c360d6c85f8c6b0c6a23c40ae860b0cce0e7407e400f8006001415982c9023a23bc40c8681002e003c85f8165002a008401180130aa623c42328f2b0a5a004411e817f0ca2323a009c0131912126c3da4023800a0acc3408667092e005c00a8021000623bc85f800f0592047440c80128043000c85f800505660b24095812711de2064340802111220be200ac005000642fc00b82b3059204744778819004600542c581150d4a1d9464486a7057a2e4200ac00505661a043338497000642fc0078023002e0b2408e88ef10321a943b286a708960052011c0050d02000c85f801705660b24095812711de2064010888d05f1008630e85eb1a5216e200bc003000a0acc47786810ab2005c86880210de600b4333885b00f9008600184150009005e74180028027410c0cf8014800f02240fe80068007001464f88470005001e647883c8007000c0de800506b60c0400b8681001e0094067824b000e1884133808501120692003c017004a033c2ed800f000a206400186810566008c22c85a90032013402a80511066004c222800680270764180868100b9001e001901f0c5200140de80170d020094007802308b20acc06785db0b523894419886d092e014402a8819000e00840094023802e009400780051032000c0de86810c3a009c2f58fd7106200d40ec853321c606f42ed83f10c3a0c0434080430b723e4c7489031026243e400c8051004500d602181e0804f005c012800f000a0d6c067824b1032000c80f90d921c6034c30e85db0bd606e47568e2d1165009600780170006001434084a3025e0124012862108e600e2012c0050006003c0128035052a2064433904b0d4e11a40138066806b003c0028003056620dc012802d08ce005c7c090e31032219c0ec803520620c041ad81bd01b617bc28c8e53083603fa01acc9d0009009e352876510f6052c59e4025800a20640018867001e039c00b812f02520acc41b8093006900864da8075134e24e44dd803712b9001e35380768007001434080030566103c1aa8d711cd60c142e78c7c800700141ad80170566001c0678003042e009c3974003908e001c0128017000a1a0415980030042079401d8003002e001c0128021000a446429680cf10321a0415985eb010620c403981a701420bac13c40218c424464002881903b21a04159856121da0084027805706ba06946e4404f8c42029421180388007009400b8007019e001440c8681056601fc027861f00b617ac071845902160154028800280b7001440c81d90a5a005c340883100b639a4156876700bb008c34d404f800a1a040038025009e15fc00b85db079e14b400286810566116402690ed1c1e0192027c007004a001400b88190a5a17ac418816f06f5010e2da80d0804b005c00385db000a1a0487680250bc601641e7805f0bce20c40374025800a206400380170d020acc02c815f004a00ee2bf810a804b001400380171032016411885eb106205bc04c400788ce211c00b800505661a041ad8007042e1f5c2628025004f0b9c16240238c9e008a012cfbd1125001e00282b30d02005c04381a91032009464e803b000e01ac013805d0bd6031c82190450419001e0028681002e0acc043812905fe327401d8025060e06a440c800700e100ee09791190c4200e426291771c65001e00282b30d02021c0d4812f0252206442b84c5099e199c003803580760be2012c01702520014159868105fe021c0d4881906b6114c87691250aaa383c220861d0c423e04123808b0cc2162c02180350a02448c1d1804f004a023c353896712c224b40488d8112dd02460fc896a811f248c2d686a70f2a259c4b08a13148e0d8c5174043a07e0c9441840358c423e0400288190c4218742f786510c961484647804303fa00d2045d1250c3a155400286810566199c76384c705da17ba043c12f025232d430a815d0d2e1314333407f84863ee403f408584c60984312805108b101fe03f83048107166406880ae80ff03540a1402d805600b42d4407d805200b425a405d80ba24e203bc96112de23ec4b689670312253a038c071004901d655f8c11182629845c9838d16ad01c623486a50d4e1d942b582031485016e00881d903fa373402d8e791d0a093c744406f8b9201b2032c4250bdd017e2f3852e80b7284c3538a22809f122c2c4403b911a068a01ac6a71425005e0028ed91bbd003e00286810afd0016002800f002e11dc002800f002e0d3401a87190135))) (q (q (ReplayFast.packedGroup 5 0x32002c02b0cee001400485590bda00d449190d1124e163c01190b91231008e01180290031008e01a89230d2620942808523123a054448d4009924200840114005800a17940154005805624942f6801100122454002891b006a248c33b86a9124200a448e80178a0a005a002c005005a002448a8929006200cc0138038806724a44888031005a0024008851b0bca247449283db0cee20a40998593006e07646e68e071d160b4c73f4031805a00640048867007500b62f6802b800a24a2014d01f0a3e002a010c5ed001100762f28132803726340dd8900801b08cc71c400b801a002c008400d8662346c2c383f9006a1fa41fc83c7001a0fe41e385c70bdd00360068063037245fc33c8031095a13e40d582ef0281006618c8000802300d4036400f8042333a005c5ed00050006004831f0bca0002003ca3d148a28ec523836b14810006004831f0d220004004831f001621040648c6d01960d7c00c807900560864066808d007a0ab4003813510964252005c001019231b400480cb06be00a40a2802b043202fc0ea817d00120c7c3488009063e17a4004831f000231b40158219003201e400580111009002e05f80c903aa032c1af8029028a0064098817c8003002418f800100161a44030400b8002002418f800b106239b4348859e8017002418f86910012002c0008055063e014400888c50b3e0104347800f0ab60f047c690af027a14a40d681f4801f167c56088df0082231400481d91ea63e0c0b38219003600741eb800f03fa010a00ec8c50592007402980a71fbe030200ec57f1c91006e10c859f03b2100400d803307ae167c0298fdf118a0b2406080a6803701247a74011858604bc02784670235002e004831f000215542918582800301540288001217e01341e3800b0a56002402e831e801701440008009063e42fc1e3804d00aa1a4404e8559217e002402782b9056a0b0c016800c800301540048045118a00440058ffb00f6011c03c8e6d018a030c07d80f9003a006c10d824302c2000402b81350a56323c01f89cb137a081c4e8405780f603e418f86910b0d002e008804500aa002418f805100ae002a007ce690c9e45247ea400b8a5604d400481d9118a0d1c164821900be187c85c800f0aa2045c006845d037e010c00585dc80af002418f869100aa01440048059078e015a008c045118a0154004831f00a244643108011068e0b24331805b0a56017c2ca800d08ba115c08881a680bf14ac1e3805d8b2a003202dc009063e01447bf83c70d22015e006846b07e90116004831f0d22002418f805500a2011441882c3009d0046310801080ab0144036404d9062) (ReplayFast.packedGroup 4 0x3403440118006003c18c85ed000206f401a806d0d22179400386770042012c41880791cda231400f80eb02320fc4017400d8052000a004c0090006003c010800703b20c642f28133006a17b403680010d2223e44828909040e3a042878901003233b432780688013000c00783190bda00042f28035000e0c1c0108471121223e447d820700120044310820b001a0652008c8f7125a06ec49a4007800617a400383b30005001e00a90bf0006003c18c8021212a1a5c47885e5003a157401688c5004e17b43488029009a01b400381fd0022008c28780251326263c498838d132100b685f800f0586000c34b855d025617b4348802b00f20c4200ad0bf001e000c31090f30bd200541618187203617b4348802b0621005600186210cee2314164857f19da00546aa4007800e00b43548003131a29e453f836b1505008e01189aa805b1aa452d401b8036258a015c003001e0c6400081bd0cee0e6c2f283f0801f000c2f685a70006179420c80290266003a014c64f19d9009e1438002803340744188884802f19e416190570172119c2f9400f801e0012008c003006a2564010894f0d52255c33b85ed002200a400c85e512aa256c00b882912a5008e4b489470612081c07889af135a26a400489350c42003667686290c9e04e2004c29703f2)) (q (ReplayFast.packedGroup 2 0x24003800480131a44005901e800f000c0148003001e0c642f281330d22008400381d9001200440fe800d0bda00040de803500da004c870802b07e20b0c45680c10036143c01140138d2207f418c800107ca004c1fe84050592005c67a8cdf043e3342006c003001e008400381d90012004418c85e50266) (ReplayFast.packedGroup 0 0x6003c18c85ed0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27308 : (runProg 6 (evenMask 217) (s27308,get4 s27308 0) p27308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h82 h84 h90 h94 h104 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27308 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3998 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5034,Z917,Z917⟩,⟨Z1823,Z5725,Z1823,Z1823⟩,⟨Z2748,Z7176,Z2748,Z2748⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4356,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5173 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7419,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z387,(R (R Z4741 u12 12) u76 76),Z387,Z387⟩,⟨Z1391,Z5447,Z1391,Z1391⟩,⟨Z2242,Z6842,Z2242,Z2242⟩,⟨Z3493,Z7608,Z3493,Z3493⟩⟩,⟨⟨Z685,(R (R Z4845 u12 12) u76 76),Z685,Z685⟩,⟨(R u1 Z1663 1),Z5590,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,(R Z6953 u82 82),Z2493,Z2493⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4044 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,(R Z5069 u84 84),Z972,Z972⟩,⟨(R u116 Z1860 116),Z5769,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7244,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z289,Z4492,Z289,Z289⟩,⟨(R u120 Z1212 120),Z5233,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2097 57),Z6753,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7493 u82 82),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4761 u12 12) u76 76) u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1447,Z5479,Z1447,Z1447⟩,⟨Z2279,(R Z6866 u111 111),Z2279,Z2279⟩,⟨Z3545,Z7674,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4876 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5620,Z1706,Z1706⟩,⟨(R u121 Z2547 121),(R Z6987 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4132 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z5119 u84 84),Z1049,Z1049⟩,⟨Z1921,Z5812,Z1921,Z1921⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7300,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4568,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),Z5268,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6785,Z2164,Z2164⟩,⟨Z3353,(R Z7523 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4802 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1554,Z5521,Z1554,Z1554⟩,⟨Z2339,Z6893,Z2339,Z2339⟩,⟨Z3609,Z7741,Z3609,Z3609⟩⟩,⟨⟨Z782,(R Z4909 u84 84),Z782,Z782⟩,⟨Z1756,Z5658,Z1756,Z1756⟩,⟨(R Z2635 u52 52),(R Z7048 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4208,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5146 u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1971 u104 104),Z5864,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2961 121),Z7356,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4660,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1365,Z5305,Z1365,Z1365⟩,⟨Z2200,Z6811,Z2200,Z2200⟩,⟨Z3424,Z7574,Z3424,Z3424⟩⟩,⟨⟨Z646,(R (R Z4827 u12 12) u76 76),Z646,Z646⟩,⟨Z1606,Z5551,Z1606,Z1606⟩,⟨Z2396,Z6923,Z2396,Z2396⟩,⟨Z3663,(R Z7808 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z811,Z4977,Z811,Z811⟩,⟨Z1790,Z5681,Z1790,Z1790⟩,⟨Z2665,(R (R Z7090 u82 82) u104 104),Z2665,Z2665⟩,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4008 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z5045,Z935,Z935⟩,⟨Z1831,Z5736,Z1831,Z1831⟩,⟨Z2764,(R Z7197 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4416,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5179 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2031,Z6740,Z2031,Z2031⟩,⟨Z3071,Z7440,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4746 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1399,Z5454,Z1399,Z1399⟩,⟨Z2247,Z6847,Z2247,Z2247⟩,⟨Z3501,(R Z7615 u111 111),Z3501,Z3501⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4857 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1674 1),Z5594,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6964,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R Z5094 u84 84),Z978,Z978⟩,⟨Z1879,Z5777,Z1879,Z1879⟩,⟨Z2825,(R Z7267 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z296,Z4508,Z296,Z296⟩,⟨(R u120 Z1224 120),Z5240,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2119 121),Z6758,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7501 u82 82),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5488,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2289,(R (R Z6875 u104 104) u111 111),Z2289,Z2289⟩,⟨Z3572,Z7701,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4883 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z5632,Z1726,Z1726⟩,⟨Z2556,Z7009,Z2556,Z2556⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1074,(R Z5125 u84 84),Z1074,Z1074⟩,⟨Z1925,Z5823,Z1925,Z1925⟩,⟨(R u127 Z2869 127),(R Z7309 u82 82),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4584,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5273,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2173,(R Z6793 u82 82),Z2173,Z2173⟩,⟨Z3372,(R Z7542 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z545,(R (R Z4807 u12 12) u76 76),Z545,Z545⟩,⟨(R Z1578 u63 63),Z5525,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2346 u125 125),Z6897,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3620,Z7750,Z3620,Z3620⟩⟩,⟨⟨Z788,(R Z4919 u84 84),Z788,Z788⟩,⟨Z1760,Z5664,Z1760,Z1760⟩,⟨(R u116 Z2643 116),Z7059,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3840⟩⟩,⟨⟨⟨Z160,Z4228,Z160,Z160⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5151 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1975,Z6716,Z1975,Z1975⟩,⟨Z3018,(R Z7372 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),Z4676,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5421,Z1373,Z1373⟩,⟨Z2217,Z6820,Z2217,Z2217⟩,⟨Z3430,Z7581,Z3430,Z3430⟩⟩,⟨⟨Z651,(R (R Z4831 u12 12) u76 76),Z651,Z651⟩,⟨Z1623,Z5566,Z1623,Z1623⟩,⟨(R Z2425 u63 63),(R Z6927 u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3689,Z7819,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z830 1),Z4992,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1799,Z5688,Z1799,Z1799⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7130,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4020 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z5059 u84 84),Z943,Z943⟩,⟨Z1846,Z5745,Z1846,Z1846⟩,⟨(R Z2770 u125 125),Z7215,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z247,Z4464,Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5188 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z6744,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u116 Z3117 116),Z7461,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5464,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2254,Z6857,Z2254,Z2254⟩,⟨Z3509,Z7636,Z3509,Z3509⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4863 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),Z5601,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,(R Z5103 u84 84),Z987,Z987⟩,⟨Z1895,Z5790,Z1895,Z1895⟩,⟨(R Z2851 u63 63),Z7274,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4532,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5251,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R Z7506 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4774 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1485,Z5494,Z1485,Z1485⟩,⟨(R Z2293 u76 76),Z6885,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3585,(R Z7713 u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4889 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5641,Z1740,Z1740⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7017 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4158 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5131 u84 84),Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),Z5838,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7328,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4624,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1347,Z5287,Z1347,Z1347⟩,⟨(R Z2183 u122 122),(R Z6798 u82 82),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3382,(R (R Z7557 u82 82) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z625,(R (R Z4814 u12 12) u76 76),Z625,Z625⟩,⟨(R u127 Z1588 127),Z5530,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2382 126),Z6909,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3641,Z7772,Z3641,Z3641⟩⟩,⟨⟨Z800,Z4932,Z800,Z800⟩,⟨Z1764,Z5668,Z1764,Z1764⟩,⟨(R u116 Z2647 116),Z7064,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3859⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4322,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5157 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z6721,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z7398 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4703,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z5429,Z1378,Z1378⟩,⟨Z2230,Z6828,Z2230,Z2230⟩,⟨Z3449,Z7590,Z3449,Z3449⟩⟩,⟨⟨Z657,(R (R Z4836 u12 12) u76 76),Z657,Z657⟩,⟨Z1640,Z5572,Z1640,Z1640⟩,⟨Z2459,Z6937,Z2459,Z2459⟩,⟨Z3696,(R Z7836 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z854 65),Z4998,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5694,Z1814,Z1814⟩,⟨Z2719,(R Z7153 u104 104),Z2719,Z2719⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4024 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z5063 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1853,Z5759,Z1853,Z1853⟩,⟨(R u126 Z2806 126),Z7223,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z268,Z4484,Z268,Z268⟩,⟨Z1194,Z5215,Z1194,Z1194⟩,⟨(R u57 Z2086 57),Z6749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3255 127),Z7470,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),Z5471,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2270,Z6862,Z2270,Z2270⟩,⟨Z3522,Z7654,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4870 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5612,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z6978,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4108,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R Z5115 u84 84),Z1028,Z1028⟩,⟨Z1908,Z5800,Z1908,Z1908⟩,⟨(R u120 Z2855 120),Z7295,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4554,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5260,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6779 u82 82),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3339,(R Z7513 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4782 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5504,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6889,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3594,(R Z7723 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z761,(R (R Z4896 u12 12) u76 76),Z761,Z761⟩,⟨Z1749,Z5654,Z1749,Z1749⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7027 u104 104),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5139 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1956,Z5845,Z1956,Z1956⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7334,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4636,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨Z2189,Z6806,Z2189,Z2189⟩,⟨Z3388,Z7569,Z3388,Z3388⟩⟩,⟨⟨Z632,(R (R Z4820 u12 12) u76 76),Z632,Z632⟩,⟨(R u127 Z1595 127),Z5544,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2390 126),Z6919,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3647,Z7799,Z3647,Z3647⟩⟩,⟨⟨(R Z807 u76 76),Z4956,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1771,Z5674,Z1771,Z1771⟩,⟨Z2655,Z7075,Z2655,Z2655⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4342,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5165 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z6726 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z7407 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4736 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,Z5441,Z1386,Z1386⟩,⟨(R Z2238 u111 111),(R Z6834 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3470,Z7598,Z3470,Z3470⟩⟩,⟨⟨Z679,(R (R Z4841 u12 12) u76 76),Z679,Z679⟩,⟨(R (R Z1656 u94 94) u128 128),Z5582,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2463,Z6942,Z2463,Z2463⟩,Z3712⟩,⟨⟨Z877,Z5014,Z877,Z877⟩,⟨Z1818,Z5711,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7163 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4002 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5036,Z922,Z922⟩,⟨Z1825,Z5730,Z1825,Z1825⟩,⟨Z2757,(R Z7183 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4376,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5174 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6735,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z7427,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4742 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5448,Z1392,Z1392⟩,⟨Z2243,(R Z6843 u104 104),Z2243,Z2243⟩,⟨Z3496,Z7612,Z3496,Z3496⟩⟩,⟨⟨Z689,(R (R Z4847 u12 12) u76 76),Z689,Z689⟩,⟨(R u1 Z1666 1),Z5591,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6955 u82 82),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4052 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨(R u116 Z1864 116),Z5772,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2815 126),Z7250,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,Z4494,Z293,Z293⟩,⟨(R u120 Z1217 120),Z5235,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2112 121),Z6754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7494 u82 82),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1458,Z5481,Z1458,Z1458⟩,⟨Z2280,Z6868,Z2280,Z2280⟩,⟨Z3546,Z7690,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4877 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5623,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6988,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R Z5120 u84 84),Z1070,Z1070⟩,⟨Z1922,Z5817,Z1922,Z1922⟩,⟨(R u127 Z2862 127),(R Z7302 u104 104),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4570,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1317 90),Z5269,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2166,Z6786,Z2166,Z2166⟩,⟨Z3355,(R (R Z7526 u82 82) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4803 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1564,Z5522,Z1564,Z1564⟩,⟨(R (R Z2342 u111 111) u125 125),Z6894,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3610,(R Z7743 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R Z783 u12 12),(R Z4911 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1757,Z5659,Z1757,Z1757⟩,⟨(R Z2637 u52 52),Z7055,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4212,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5148 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z1972 u104 104),Z6713,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2962 121),(R Z7357 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,Z5308,Z1369,Z1369⟩,⟨Z2206,(R Z6813 u104 104),Z2206,Z2206⟩,⟨Z3425,Z7577,Z3425,Z3425⟩⟩,⟨⟨Z647,(R (R Z4828 u12 12) u76 76),Z647,Z647⟩,⟨Z1611,Z5557,Z1611,Z1611⟩,⟨Z2402,Z6924,Z2402,Z2402⟩,⟨Z3670,(R (R Z7809 u104 104) u111 111),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),Z4984,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z5682,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7100,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4010 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,Z5049,Z938,Z938⟩,⟨Z1833,Z5738,Z1833,Z1833⟩,⟨(R Z2766 u125 125),(R Z7203 u82 82),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4442,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5181 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,Z6741,Z2035,Z2035⟩,⟨(R (R Z3095 u52 52) u58 58),Z7446,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4747 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1401,Z5457,Z1401,Z1401⟩,⟨Z2248,Z6849,Z2248,Z2248⟩,⟨Z3503,Z7619,Z3503,Z3503⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4859 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1675 1),Z5596,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z6965,Z2507,Z2507⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z981,(R Z5095 u84 84),Z981,Z981⟩,⟨Z1883,Z5781,Z1883,Z1883⟩,⟨(R Z2848 u56 56),Z7268,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z297,Z4516,Z297,Z297⟩,⟨(R u120 Z1228 120),Z5245,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2121 121),(R Z6759 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,(R Z7502 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4769 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5489,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2290 u76 76),(R Z6877 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3574,Z7705,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4884 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z5633,Z1729,Z1729⟩,⟨Z2560,Z7010,Z2560,Z2560⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4148 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5127 u84 84),Z1075,Z1075⟩,⟨Z1928,Z5826,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7320,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4590,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5275,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2175,(R Z6794 u82 82),Z2175,Z2175⟩,⟨Z3373,(R (R Z7547 u82 82) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R Z4809 u12 12) u76 76),Z599,Z599⟩,⟨Z1580,Z5526,Z1580,Z1580⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6898 u111 111),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3627,(R Z7754 u104 104),Z3627,Z3627⟩⟩,⟨⟨Z794,Z4922,Z794,Z794⟩,⟨Z1761,Z5665,Z1761,Z1761⟩,⟨(R u116 Z2644 116),Z7060,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3841⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4232,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,(R Z5152 u84 84),Z1129,Z1129⟩,⟨(R Z1976 u104 104),(R Z6717 u82 82),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3020 57),Z7373,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4680,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5422,Z1375,Z1375⟩,⟨Z2219,Z6821,Z2219,Z2219⟩,⟨Z3443,Z7582,Z3443,Z3443⟩⟩,⟨⟨Z652,(R (R Z4832 u12 12) u76 76),Z652,Z652⟩,⟨(R u64 Z1626 64),Z5567,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2426 u63 63),Z6928,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3690,(R Z7823 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),Z4993,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5689,Z1805,Z1805⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7145,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4021 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5060 u84 84),Z958,Z958⟩,⟨(R u116 Z1847 116),Z5748,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2771 u125 125),Z7219,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z263,Z4472,Z263,Z263⟩,⟨(R u71 Z1175 71),Z5210,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),(R Z6745 u111 111),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7463 u104 104),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1416 u26 26),Z5465,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2256,(R Z6858 u104 104),Z2256,Z2256⟩,⟨Z3517,Z7639,Z3517,Z3517⟩⟩,⟨⟨Z705,(R (R Z4864 u12 12) u76 76),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5606,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z6975,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z992 u52 52),(R Z5106 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1897,Z5794,Z1897,Z1897⟩,⟨(R u120 Z2852 120),(R Z7278 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4535,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5252,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2128 121),(R Z6765 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7508 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4775 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,Z5495,Z1487,Z1487⟩,⟨(R Z2294 u76 76),Z6886,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3589,Z7714,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4890 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5645,Z1743,Z1743⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7018,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4160 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5132 u84 84),Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),Z5839,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7329 u111 111),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4627,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1349,Z5290,Z1349,Z1349⟩,⟨(R Z2185 u122 122),(R Z6799 u82 82),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3384,(R (R Z7560 u82 82) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z628,(R (R Z4816 u12 12) u76 76),Z628,Z628⟩,⟨(R u127 Z1589 127),Z5535,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2384 126),Z6910,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3642,(R Z7777 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z804,Z4935,Z804,Z804⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨(R u116 Z2648 116),Z7070,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4328,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5158 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z6723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z7399 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4716,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z5431,Z1379,Z1379⟩,⟨Z2235,Z6829,Z2235,Z2235⟩,⟨Z3456,Z7591,Z3456,Z3456⟩⟩,⟨⟨Z663,(R (R Z4838 u12 12) u76 76),Z663,Z663⟩,⟨Z1649,Z5573,Z1649,Z1649⟩,⟨(R u64 Z2460 64),Z6938,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3707⟩,⟨⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,Z5696,Z1815,Z1815⟩,⟨Z2731,Z7154,Z2731,Z2731⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4026 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R Z5064 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1854 116),Z5762,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2807 126),Z7232,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z269,Z4486,Z269,Z269⟩,⟨Z1203,Z5220,Z1203,Z1203⟩,⟨(R u57 Z2089 57),(R Z6750 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7489 u82 82),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z436,(R (R (R Z4758 u12 12) u76 76) u84 84),Z436,Z436⟩,⟨Z1427,Z5474,Z1427,Z1427⟩,⟨Z2271,Z6863,Z2271,Z2271⟩,⟨Z3524,Z7660,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4871 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5613,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6982,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5116 u84 84),Z1032,Z1032⟩,⟨Z1911,Z5802,Z1911,Z1911⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7297,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4562,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),Z5261,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6780,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3341,(R Z7515 u82 82),Z3341,Z3341⟩⟩,⟨⟨Z519,(R (R Z4799 u12 12) u76 76),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),Z5509,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6890,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3595,(R Z7727 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z774,(R (R Z4899 u12 12) u76 76),Z774,Z774⟩,⟨Z1752,Z5655,Z1752,Z1752⟩,⟨Z2613,(R Z7030 u104 104),Z2613,Z2613⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4174 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5141 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,Z5848,Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7337,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4644,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨Z2194,Z6807,Z2194,Z2194⟩,⟨Z3390,Z7570,Z3390,Z3390⟩⟩,⟨⟨Z635,(R (R Z4821 u12 12) u76 76),Z635,Z635⟩,⟨(R u127 Z1597 127),Z5545,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,(R Z7800 u111 111),Z3649,Z3649⟩⟩,⟨⟨Z808,Z4959,Z808,Z808⟩,⟨Z1773,Z5676,Z1773,Z1773⟩,⟨Z2657,(R Z7077 u104 104),Z2657,Z2657⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4344,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5168 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z7411,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4738 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,Z5443,Z1387,Z1387⟩,⟨Z2239,Z6835,Z2239,Z2239⟩,⟨Z3471,Z7605,Z3471,Z3471⟩⟩,⟨⟨Z680,(R (R Z4842 u12 12) u76 76),Z680,Z680⟩,⟨(R Z1657 u128 128),Z5587,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u64 Z2471 64),(R Z6947 u82 82),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3713⟩,⟨⟨(R Z885 u26 26),Z5015,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1819,Z5715,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7164 u104 104) u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4004 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5037,Z924,Z924⟩,⟨Z1827,Z5732,Z1827,Z1827⟩,⟨Z2758,(R Z7185 u111 111),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4403,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5176 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z6737,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z7430,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4744 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z5450,Z1393,Z1393⟩,⟨Z2244,Z6844,Z2244,Z2244⟩,⟨Z3498,(R Z7613 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z691,(R (R Z4852 u12 12) u76 76),Z691,Z691⟩,⟨(R u1 Z1669 1),Z5592,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6959,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,(R Z5091 u84 84),Z975,Z975⟩,⟨(R Z1866 u104 104),Z5774,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2816 126),(R Z7252 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,Z4495,Z294,Z294⟩,⟨Z1222,Z5236,Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z6756,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7495 u82 82),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1461,Z5482,Z1461,Z1461⟩,⟨Z2282,(R Z6869 u104 104),Z2282,Z2282⟩,⟨Z3547,Z7693,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4879 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z5625,Z1723,Z1723⟩,⟨(R u121 Z2550 121),Z6993,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4143 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R Z5121 u84 84),Z1072,Z1072⟩,⟨Z1923,Z5818,Z1923,Z1923⟩,⟨(R u127 Z2865 127),Z7303,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4571,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5270,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2169,(R Z6788 u104 104),Z2169,Z2169⟩,⟨Z3357,(R Z7527 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4804 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1574,Z5523,Z1574,Z1574⟩,⟨(R (R Z2344 u111 111) u125 125),Z6895,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3611,Z7744,Z3611,Z3611⟩⟩,⟨⟨(R Z784 u12 12),(R Z4912 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1758,Z5661,Z1758,Z1758⟩,⟨(R u116 Z2640 116),Z7056,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4214,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5149 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1973 u104 104),Z6714,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2963 121),(R Z7359 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4668,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨Z2207,Z6814,Z2207,Z2207⟩,⟨Z3427,Z7578,Z3427,Z3427⟩⟩,⟨⟨Z649,(R (R Z4829 u12 12) u76 76),Z649,Z649⟩,⟨Z1612,Z5559,Z1612,Z1612⟩,⟨Z2408,Z6925,Z2408,Z2408⟩,⟨Z3675,Z7814,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z817 1),Z4989,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z5683,Z1793,Z1793⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7102 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4014 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5052,Z940,Z940⟩,⟨Z1836,Z5741,Z1836,Z1836⟩,⟨(R Z2767 u125 125),(R Z7207 u82 82),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4444,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5183 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6742,Z2041,Z2041⟩,⟨(R u116 Z3105 116),Z7447,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4749 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,Z5458,Z1403,Z1403⟩,⟨Z2250,Z6852,Z2250,Z2250⟩,⟨Z3505,(R Z7623 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4861 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1680,Z5598,Z1680,Z1680⟩,⟨(R u57 Z2509 57),Z6967,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R Z5100 u84 84),Z982,Z982⟩,⟨Z1893,Z5784,Z1893,Z1893⟩,⟨(R (R Z2849 u56 56) u63 63),Z7272,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z298,Z4524,Z298,Z298⟩,⟨(R Z1229 u84 84),Z5247,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2123 121),Z6760,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R Z7503 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4771 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5490,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2291 u76 76),Z6880,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3575,(R Z7707 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4885 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1735,Z5634,Z1735,Z1735⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7011 u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5128 u84 84),Z1076,Z1076⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨(R u120 Z2908 120),Z7326,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4594,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z5283,Z1341,Z1341⟩,⟨Z2177,(R Z6795 u82 82),Z2177,Z2177⟩,⟨Z3375,(R Z7548 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z609,(R (R Z4811 u12 12) u76 76),Z609,Z609⟩,⟨(R u127 Z1583 127),Z5527,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2377 126),Z6900,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3632,(R Z7759 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z798,Z4925,Z798,Z798⟩,⟨Z1762,Z5666,Z1762,Z1762⟩,⟨(R u116 Z2645 116),Z7061,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4236,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5153 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6719,Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z7378 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4688,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨Z2223,Z6822,Z2223,Z2223⟩,⟨Z3445,Z7584,Z3445,Z3445⟩⟩,⟨⟨Z653,(R (R Z4833 u12 12) u76 76),Z653,Z653⟩,⟨Z1637,Z5568,Z1637,Z1637⟩,⟨(R Z2427 u63 63),(R Z6929 u111 111),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3691,(R (R Z7824 u104 104) u111 111),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),Z4995,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z5691,Z1808,Z1808⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7147 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4022 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5061 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5754,Z1848,Z1848⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7220,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z266,Z4476,Z266,Z266⟩,⟨Z1182,Z5212,Z1182,Z1182⟩,⟨(R Z2055 u56 56),Z6747,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3207 126),Z7464,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5466,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2259,Z6859,Z2259,Z2259⟩,⟨Z3519,Z7646,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4866 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5609,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),Z6976,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4103,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5108 u84 84),Z1023,Z1023⟩,⟨Z1902,Z5796,Z1902,Z1902⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7283 u104 104),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4540,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5254,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2131,Z6767,Z2131,Z2131⟩,⟨Z3328,(R Z7511 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4777 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5497,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2295,(R Z6887 u82 82),Z2295,Z2295⟩,⟨Z3591,(R Z7715 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4892 u12 12) u76 76),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1744,Z5648,Z1744,Z1744⟩,⟨(R u116 Z2589 116),(R Z7022 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4162 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5134 u84 84),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z5841,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7332,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4628,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨(R Z2186 u122 122),(R (R Z6801 u82 82) u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,(R (R Z7561 u82 82) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z629,(R (R Z4817 u12 12) u76 76),Z629,Z629⟩,⟨(R u127 Z1592 127),Z5538,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2386 126),(R Z6912 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3644,Z7797,Z3644,Z3644⟩⟩,⟨⟨(R Z805 u76 76),Z4954,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1767,Z5672,Z1767,Z1767⟩,⟨(R u116 Z2649 116),Z7073,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3862⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4330,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R Z5161 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6724,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z7400 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨(R Z2236 u111 111),Z6831,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3458,(R Z7592 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4839 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5575,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2461,Z6939,Z2461,Z2461⟩,Z3708⟩,⟨⟨(R Z859 u82 82),Z5005,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1816,Z5698,Z1816,Z1816⟩,⟨Z2735,(R Z7155 u111 111),Z2735,Z2735⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4030 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5066 u84 84),Z969,Z969⟩,⟨(R u116 Z1858 116),Z5766,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7241,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z270,Z4487,Z270,Z270⟩,⟨(R Z1205 u56 56),Z5225,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2091 57),Z6751,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7490 u82 82),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,(R (R (R Z4759 u12 12) u76 76) u84 84),Z440,Z440⟩,⟨(R u90 Z1433 90),Z5475,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2273,(R Z6864 u104 104),Z2273,Z2273⟩,⟨Z3525,(R Z7662 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4872 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5615,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6983,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4124 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5117 u84 84),Z1044,Z1044⟩,⟨Z1919,Z5805,Z1919,Z1919⟩,⟨(R u120 Z2857 120),Z7298,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4564,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5264,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6781,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R Z7516 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z535,(R (R Z4800 u12 12) u76 76),Z535,Z535⟩,⟨(R Z1499 u125 125),Z5514,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6891,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,Z7729,Z3596,Z3596⟩⟩,⟨⟨(R Z779 u12 12),(R Z4904 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,Z5656,Z1753,Z1753⟩,⟨Z2632,Z7033,Z2632,Z2632⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5142 u84 84),Z1105,Z1105⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨(R u121 Z2956 121),(R Z7338 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4652,Z334,Z334⟩,⟨Z1361,Z5301,Z1361,Z1361⟩,⟨Z2196,Z6808,Z2196,Z2196⟩,⟨Z3413,Z7572,Z3413,Z3413⟩⟩,⟨⟨Z641,(R (R Z4824 u12 12) u76 76),Z641,Z641⟩,⟨(R u127 Z1598 127),Z5547,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2393 126),Z6921,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3651,Z7802,Z3651,Z3651⟩⟩,⟨⟨(R Z809 u76 76),Z4960,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨Z2658,Z7078,Z2658,Z2658⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4346,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5170 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6731,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7412,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4739 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,Z5445,Z1388,Z1388⟩,⟨(R Z2240 u111 111),Z6840,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3472,Z7606,Z3472,Z3472⟩⟩,⟨⟨Z682,(R (R Z4843 u12 12) u76 76),Z682,Z682⟩,⟨(R (R Z1658 u94 94) u128 128),Z5588,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2472,(R Z6950 u82 82),Z2472,Z2472⟩,Z3722⟩,⟨⟨Z887,Z5019,Z887,Z887⟩,⟨Z1820,Z5717,Z1820,Z1820⟩,⟨(R (R Z2743 u54 54) u61 61),Z7173,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4006 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z5040,Z926,Z926⟩,⟨Z1829,Z5733,Z1829,Z1829⟩,⟨Z2761,Z7195,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4408,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5178 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6738,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),Z7437,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4745 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z5452,Z1394,Z1394⟩,⟨Z2245,(R Z6845 u111 111),Z2245,Z2245⟩,⟨Z3500,Z7614,Z3500,Z3500⟩⟩,⟨⟨Z696,(R (R Z4855 u12 12) u76 76),Z696,Z696⟩,⟨(R u1 Z1672 1),Z5593,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6961,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4076,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5093 u84 84),Z976,Z976⟩,⟨Z1871,Z5775,Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z7265,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z295,Z4500,Z295,Z295⟩,⟨(R u120 Z1223 120),Z5237,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2117 121),Z6757,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7497 u82 82),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5486,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2285,(R Z6874 u104 104),Z2285,Z2285⟩,⟨Z3550,Z7698,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4881 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z5630,Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z7002,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4144 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1073,(R Z5123 u84 84),Z1073,Z1073⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨(R u127 Z2868 127),(R Z7308 u82 82),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4582,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5271,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2171,Z6789,Z2171,Z2171⟩,⟨Z3359,(R (R Z7541 u82 82) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4806 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1577 u63 63),Z5524,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6896 u104 104),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3613,(R Z7749 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z787,(R Z4914 u84 84),Z787,Z787⟩,⟨Z1759,Z5663,Z1759,Z1759⟩,⟨(R u116 Z2642 116),Z7058,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4216,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5150 u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z1974 u104 104),Z6715,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7370,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4675,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,Z5420,Z1372,Z1372⟩,⟨Z2210,Z6818,Z2210,Z2210⟩,⟨Z3428,Z7580,Z3428,Z3428⟩⟩,⟨⟨Z650,(R (R Z4830 u12 12) u76 76),Z650,Z650⟩,⟨Z1614,Z5564,Z1614,Z1614⟩,⟨Z2423,Z6926,Z2423,Z2423⟩,⟨Z3677,(R Z7818 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z823 1),Z4991,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,Z5687,Z1796,Z1796⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7123 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4016 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R Z5058 u84 84),Z942,Z942⟩,⟨(R Z1844 u52 52),Z5743,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2769 u125 125),(R (R Z7210 u82 82) u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4451,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5185 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z6743 u104 104),Z2052,Z2052⟩,⟨(R u116 Z3106 116),Z7454,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1412,Z5462,Z1412,Z1412⟩,⟨Z2253,Z6856,Z2253,Z2253⟩,⟨Z3506,(R Z7627 u111 111),Z3506,Z3506⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4862 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),Z5600,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6972,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z5102 u84 84),Z984,Z984⟩,⟨Z1894,Z5789,Z1894,Z1894⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7273 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4528,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,Z5249,Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z6761 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R Z7504 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4772 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1484,Z5492,Z1484,Z1484⟩,⟨(R Z2292 u76 76),Z6884,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3579,Z7708,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4887 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1737,Z5636,Z1737,Z1737⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7012,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5130 u84 84),Z1077,Z1077⟩,⟨Z1937,Z5833,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7327 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4603,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1346,Z5285,Z1346,Z1346⟩,⟨Z2180,(R Z6796 u82 82),Z2180,Z2180⟩,⟨Z3378,(R Z7551 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z615,(R (R Z4813 u12 12) u76 76),Z615,Z615⟩,⟨(R u127 Z1586 127),Z5528,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2380 126),Z6901,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3639,Z7769,Z3639,Z3639⟩⟩,⟨⟨Z799,Z4930,Z799,Z799⟩,⟨Z1763,Z5667,Z1763,Z1763⟩,⟨(R u116 Z2646 116),(R Z7063 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3858⟩⟩,⟨⟨⟨Z164,Z4248,Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5155 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6720,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z7396 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4695,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,Z5425,Z1377,Z1377⟩,⟨Z2224,Z6825,Z2224,Z2224⟩,⟨Z3446,Z7589,Z3446,Z3446⟩⟩,⟨⟨Z654,(R (R Z4834 u12 12) u76 76),Z654,Z654⟩,⟨Z1638,Z5570,Z1638,Z1638⟩,⟨Z2454,Z6934,Z2454,Z2454⟩,⟨Z3694,(R (R Z7834 u104 104) u111 111),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z853 65),Z4996,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,Z5693,Z1813,Z1813⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7148,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4023 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5062 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1852 116),Z5755,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 Z2803 126),(R Z7222 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z267,Z4478,Z267,Z267⟩,⟨Z1193,Z5214,Z1193,Z1193⟩,⟨Z2083,Z6748,Z2083,Z2083⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7469 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1421 90),Z5467,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2269,(R Z6860 u111 111),Z2269,Z2269⟩,⟨Z3521,(R Z7649 u111 111),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4869 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5610,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),(R Z6977 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3776⟩⟩,⟨⟨⟨Z35,Z4104,Z35,Z35⟩,⟨Z1025,(R Z5113 u84 84),Z1025,Z1025⟩,⟨Z1905,Z5797,Z1905,Z1905⟩,⟨(R u120 Z2854 120),Z7294,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4548,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5256,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,Z6772,Z2136,Z2136⟩,⟨Z3337,(R Z7512 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4779 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5501,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,⟨Z3593,Z7719,Z3593,Z3593⟩⟩,⟨⟨Z758,(R (R Z4894 u12 12) u76 76),Z758,Z758⟩,⟨Z1746,Z5653,Z1746,Z1746⟩,⟨(R u116 Z2598 116),Z7026,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3822⟩⟩,⟨⟨⟨Z88,(R Z4164 u84 84),Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5138 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1955,Z5843,Z1955,Z1955⟩,⟨(R u57 Z2945 57),Z7333,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4631,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,Z5293,Z1355,Z1355⟩,⟨(R Z2187 u122 122),(R Z6802 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3386,Z7567,Z3386,Z3386⟩⟩,⟨⟨Z631,(R (R Z4819 u12 12) u76 76),Z631,Z631⟩,⟨(R u127 Z1594 127),Z5540,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2388 126),(R Z6918 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3645,(R Z7798 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R Z806 u76 76),Z4955,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1770,Z5673,Z1770,Z1770⟩,⟨Z2652,Z7074,Z2652,Z2652⟩,Z3863⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4340,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5163 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7404 u82 82),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4734 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨(R Z2237 u111 111),Z6832,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3469,Z7593,Z3469,Z3469⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4840 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5579,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u64 Z2462 64),(R Z6941 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3710⟩,⟨⟨Z876,Z5010,Z876,Z876⟩,⟨Z1817,Z5703,Z1817,Z1817⟩,⟨Z2738,(R Z7158 u104 104),Z2738,Z2738⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4042 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z5068 u84 84),Z971,Z971⟩,⟨Z1859,Z5768,Z1859,Z1859⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7243 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z287,Z4488,Z287,Z287⟩,⟨(R Z1207 u56 56),Z5228,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2095 57),Z6752,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7491 u82 82),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z447,(R (R (R Z4760 u12 12) u76 76) u84 84),Z447,Z447⟩,⟨(R (R Z1445 u76 76) u84 84),Z5476,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2274,Z6865,Z2274,Z2274⟩,⟨Z3534,(R Z7668 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4874 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5618,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6985,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4131 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5118 u84 84),Z1046,Z1046⟩,⟨Z1920,Z5809,Z1920,Z1920⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7299,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4566,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z5266,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6782,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,(R Z7518 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z538,(R (R Z4801 u12 12) u76 76),Z538,Z538⟩,⟨Z1553,Z5519,Z1553,Z1553⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,⟨Z3606,Z7734,Z3606,Z3606⟩⟩,⟨⟨(R Z780 u12 12),(R Z4906 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1755,Z5657,Z1755,Z1755⟩,⟨(R Z2634 u52 52),Z7037,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5144 u84 84),Z1118,Z1118⟩,⟨Z1969,Z5858,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z7349,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4655,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1363,Z5303,Z1363,Z1363⟩,⟨Z2198,Z6810,Z2198,Z2198⟩,⟨Z3422,(R Z7573 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z644,(R (R Z4826 u12 12) u76 76),Z644,Z644⟩,⟨Z1600,Z5549,Z1600,Z1600⟩,⟨(R u126 Z2394 126),Z6922,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3656,(R Z7803 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R Z810 u76 76),Z4964,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1788,Z5680,Z1788,Z1788⟩,⟨Z2659,(R Z7088 u82 82),Z2659,Z2659⟩,Z3881⟩⟩,⟨⟨⟨Z194,Z4348,Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z5172 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7416,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4740 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨(R Z2241 u111 111),Z6841,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3489,(R Z7607 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z683,(R (R Z4844 u12 12) u76 76),Z683,Z683⟩,⟨Z1659,Z5589,Z1659,Z1659⟩,⟨(R u64 Z2474 64),(R Z6951 u82 82),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3733⟩,⟨⟨(R Z888 u26 26),Z5027,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1822,Z5723,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7174 u82 82),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27308 ok27308)
