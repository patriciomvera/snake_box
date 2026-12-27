import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s32656 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 7453340386469849055280) (lf 155653)) (node (lf 7046832167) (lf 8855256905078282829868) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745223) (lf 1035953265466703958) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943847) (lf 7969759128750899150860) (lf 16040943847) (lf 16040943847))) (node (node (lf 1155211) (lf 102263910219834) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 109957203165236) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1103483074916057126) (lf 5436465227) (lf 5436465227)) (node (lf 136905573990584) (lf 7969759133148945661972) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1220629) (lf 131950455947350) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 675614717875765256) (lf 8120901717) (lf 8120901717)) (node (lf 3457325) (lf 882787997316579350) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 819740899860201500) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222547104) (lf 8412670170690432434248) (lf 104466222547104) (lf 104466222547104)) (node (lf 56631493189671) (lf 7969876220142187741192) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375461) (lf 747687705076613156) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 102263909990452) (lf 855785091249979448) (lf 1335431)) (node (lf 10920940896786177097736) (lf 8855337969871575646252) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 119310502125765) (lf 1117021358502264922) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507191877809) (lf 936825695286984716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552966797) (lf 954873081494143048) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 1053958868151468084) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 134703328591940) (lf 16174948557) (lf 16174948557)) (node (lf 3514795) (lf 7674737328758622568468) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 1035953267681312868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 9150620988537844842550) (lf 16644513974) (lf 16644513974)) (node (lf 14832803997) (lf 7453205256490795139080) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 7453223280784909303834) (lf 3440955) (lf 3440955))) (node (node (lf 10805813393) (lf 8486403079600620503068) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 5534689831825006821388) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244399) (lf 882795693897973796) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9463472261) (lf 131948911951879) (lf 7453367415764194721854) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1080958476085837868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033081294923) (lf 1103478674856214536) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 6493947549655459119124) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 1026932874555457612) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1117018059967332404) (lf 12282388643) (lf 12282388643)) (node (lf 116562394103954) (lf 6272523563778688778248) (lf 116562394103954) (lf 116562394103954)) (node (lf 3293463) (lf 6125039690877872898070) (lf 3293463) (lf 3293463))) (node (node (lf 5972959253) (lf 1080992560946429963) (lf 5972959253) (lf 5972959253)) (node (lf 1548475) (lf 9150503897146556252218) (lf 1548475) (lf 1548475)) (node (lf 7181492323) (lf 7010510420318724866056) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 7453340374375221149722) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 1053928081825906716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 1117004865827684428) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738633) (lf 5682272791614206427148) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424633) (lf 7453313359374526644262) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 1035927979182309430) (lf 1071964470836527172) (lf 1368199)) (node (lf 103915460059301) (lf 1035927976698888244) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495239061920104460) (lf 1103483073708097556) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798647) (lf 7674566191972782178324) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1053958870097805396) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 900819986804178998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 7674512142180183867400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277089) (lf 6789167513528898502678) (lf 3277089) (lf 3277089))) (node (node (lf 85772310036618) (lf 9150359765465805717532) (lf 85772310036618) (lf 85772310036618)) (node (lf 1564847) (lf 9150611983537613340730) (lf 1564847) (lf 1564847)) (node (lf 1603338648727339044) (lf 792708308187611144) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473749) (lf 828750299346173984) (lf 3473749) (lf 3473749))) (node (node (lf 1368103) (lf 837764092583641132) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1117009263874195540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139978) (lf 6272613637970259607564) (lf 130857656139978) (lf 130857656139978)) (node (lf 837755301926486044) (lf 972868785957175334) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 286731) (lf 900814492802809900) (lf 882802290967740464) (lf 286731)) (node (lf 3825606693) (lf 837764094731173932) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874309) (lf 1053968763756265558) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 792710507210866700) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 1035930175722176523) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1080973869248479284) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1103483075587145776) (lf 7449731147) (lf 7449731147)) (node (lf 16376365244) (lf 7969786154746709934100) (lf 16376365244) (lf 16376365244))) (node (node (lf 46732801187861) (lf 136348770959446) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1080963973643943990) (lf 1515577) (lf 1515577)) (node (lf 136903762026697) (lf 6789095448238279049224) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375413) (lf 909809595080851478) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615939724) (lf 9150404801462079504412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 9150539933640156676168) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 7969885227341442498568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506533) (lf 765702103586127908) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 116553870114827) (lf 7674737348549831868472) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 954857684774584364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125705) (lf 8855491123045232099428) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507124760752) (lf 6124994653782087483412) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7527046286980976582794) (lf 1026930675532202056) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 125351037157428) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027399313) (lf 134703462809670) (lf 14027399313) (lf 14027399313)) (node (lf 3195149) (lf 909808495569223700) (lf 3195149) (lf 3195149))) (node (node (lf 2214780949) (lf 1080989262411497483) (lf 2214780949) (lf 2214780949)) (node (lf 32439015923739) (lf 7527172404258653405242) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810593) (lf 6125057697579801018376) (lf 1810593) (lf 1810593)) (node (lf 3211583) (lf 7010510430214329516058) (lf 3211583) (lf 3211583))) (node (node (lf 2617548835) (lf 7822338307344378200092) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8634112164368642523208) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408241) (lf 936838889426518052) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 136348502523956) (lf 909831585313407038) (lf 10000375941)) (node (lf 1417261) (lf 8634112148975479734316) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 1103492968507588616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 7305604288900155785236) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 1080976070084001868) (lf 5435957257) (lf 5435957257)) (node (lf 837769598262853778) (lf 1080992560946430004) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1531272257522515988) (lf 5534689829625983565832) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195163) (lf 7674566193072293806102) (lf 3195163) (lf 3195163))) (node (node (lf 3825475593) (lf 1117024657037197323) (lf 3825475593) (lf 3825475593)) (node (lf 1548445) (lf 8855392020763685584954) (lf 1548445) (lf 1548445)) (node (lf 15369789603) (lf 7969741112153366380552) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 909811794104107034) (lf 3457353) (lf 3457353))) (node (node (lf 6778363941) (lf 1080949679992815644) (lf 6778363941) (lf 6778363941)) (node (lf 117111747289221) (lf 8855464088253328293964) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121098345) (lf 675616916899020812) (lf 8121098345) (lf 8121098345)) (node (lf 3539321) (lf 8781478932684030279718) (lf 3539321) (lf 3539321)))) (node (node (node (lf 598025) (lf 1053942377691824182) (lf 972888577166475338) (lf 598025)) (node (lf 846773498580123812) (lf 900822184887795764) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301387) (lf 134700241584150) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712130743) (lf 7453223277486374420500) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 1080980468130512980) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 8633977046484216512566) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713788950) (lf 5903633718300100444168) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260711) (lf 7305703369191469744150) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 918820090991247388) (lf 1286173) (lf 1286173)) (node (lf 12819341497) (lf 9150639005135377612858) (lf 12819341497) (lf 12819341497)) (node (lf 125909316706469) (lf 7453313342881852227592) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 7674737335355692335136) (lf 3408215) (lf 3408215))) (node (node (lf 127005875364007) (lf 94563771777068) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 1117009263874228308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071985919098699946) (lf 7305631306099873546252) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 954848888546885643) (lf 7453313361573549899818) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915282369413164) (lf 7674755358550294872112) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 9150422824656682041388) (lf 7046897701) (lf 7046897701)) (node (lf 57729259970569) (lf 1117021358502264918) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211025) (lf 7305793435686459179020) (lf 7584211025) (lf 7584211025))) (node (node (lf 81000834017446539126980612) (lf 1080966174210916410) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1035940071326974004) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 1103500667773452336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958079) (lf 7969822183543728963604) (lf 1958079) (lf 1958079))) (node (node (lf 954848892909928580) (lf 126450683035659) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466999) (lf 1053942375477100598) (lf 466999) (lf 466999)) (node (lf 190221619183642) (lf 7674539163777948139528) (lf 190221619183642) (lf 190221619183642)) (node (lf 3506485) (lf 6272613645666841002010) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 8412553052910864777244) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1053952271081717832) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 7969903241739952013320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 792723701350400036) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 6040223755) (lf 7674755362948341383224) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 8634031084182186917932) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311039013001) (lf 9150639029324633423974) (lf 119311039013001) (lf 119311039013001)) (node (lf 974899) (lf 7010438369321756573716) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 1080973870792310856) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 136347495612468) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 134704670769240) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 1071938082557460500) (lf 3162383) (lf 3162383))) (node (node (lf 2214780937) (lf 1117018061242564708) (lf 2214780937) (lf 2214780937)) (node (lf 11584834533905444192282) (lf 8412616119798322495546) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832836817) (lf 7305649318299359805448) (lf 14832836817) (lf 14832836817)) (node (lf 3350935) (lf 765696606027989018) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 954848888949997596) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 9150639012831959007304) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454243913) (lf 7010429357724455305228) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391859) (lf 7453250308979743342630) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 900819990092513334) (lf 891820485338775620) (lf 13221666949)) (node (lf 26941055082509) (lf 9150638997438796218412) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 1103463281961631756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2040053) (lf 6125039689778361270292) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 116557292945492) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 7527109351664846848054) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530437) (lf 6124985639985762959368) (lf 119311307530437) (lf 119311307530437)) (node (lf 3391773) (lf 7453223278585886048278) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028833030750228) (lf 7379472334386467536924) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1432179320012783646) (lf 1080966172667199546) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772442819) (lf 6789167505832317108232) (lf 15772442819) (lf 15772442819)) (node (lf 3490125) (lf 738678306798600224) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 8855491109851092566092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 6789095450437302304780) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 7453367402570055188518) (lf 3383707) (lf 3383707)))) (node (node (node (lf 109960357789828) (lf 1116992772206690358) (lf 109960357789828) (lf 109960357789828)) (node (lf 846773498580074636) (lf 102260621656116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 134700912672800) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 6494001592850987663380) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 9060434006) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 8633995060882726027318) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 6493929528659879837704) (lf 48934106603593) (lf 48934106603593)) (node (lf 3457321) (lf 7231952421693516349462) (lf 3457321) (lf 3457321))) (node (node (lf 18143888187405) (lf 1026906483658752028) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308705) (lf 918844281186779208) (lf 12819308705) (lf 12819308705)) (node (lf 134155788124324) (lf 7305766411889671651336) (lf 134155788124324) (lf 134155788124324)) (node (lf 3359067) (lf 909815092638990368) (lf 3359067) (lf 3359067))) (node (node (lf 1035927981531652230) (lf 1080958476085526572) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 9150621005030519259220) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 7453223273088327909388) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1026906486276390940) (lf 882798992432857130) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1335429) (lf 1080958477897957420) (lf 972874283515314224) (lf 1335429)) (node (lf 7046832137) (lf 900814489514475564) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745161) (lf 1053968763756265562) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161841) (lf 891789699013197836) (lf 7584161841) (lf 7584161841))) (node (node (lf 95118293082253) (lf 1116994970222805003) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 116554004594740) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226405969936) (lf 134702925938750) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3227907) (lf 855765300040679444) (lf 3227907) (lf 3227907))) (node (node (lf 116558702747780) (lf 131948912263179) (lf 116558702747780) (lf 116558702747780)) (node (lf 8120639541) (lf 8855464076158700388406) (lf 8120639541) (lf 8120639541)) (node (lf 1810645) (lf 6125039683181291503624) (lf 1810645) (lf 1810645)) (node (lf 3424567) (lf 7305631313796454940698) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 7822320292945868685340) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1035937872303833160) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 936823496263729160) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 7453340379872779288612) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 126450682724363) (lf 936849884542795832) (lf 1409392645)) (node (lf 129205167038635) (lf 1035922479141011500) (lf 129205167038635) (lf 129205167038635)) (node (lf 972888033719779464) (lf 1103463281693196296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1666396739890462770) (lf 675621314945531924) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 1117002668079775816) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 131948912263220) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 5682227753418909384712) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 6789095455934860443670) (lf 3293455) (lf 3293455))) (node (node (lf 5972877321) (lf 1080990361923141643) (lf 5972877321) (lf 5972877321)) (node (lf 855787295844221082) (lf 9150485882748046737466) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120960776274080) (lf 8781388844198808289288) (lf 120960776274080) (lf 120960776274080)) (node (lf 3227973) (lf 7453313352777456877594) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 8855392004271011168284) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 8855392030659290234956) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047274569) (lf 7674512144379207122956) (lf 7047274569) (lf 7047274569)) (node (lf 3539315) (lf 792724800862027814) (lf 3539315) (lf 3539315)))) (node (node (node (lf 319495) (lf 100064886964278) (lf 8781560013969997512772) (lf 319495)) (node (lf 1351104630041640972) (lf 954863182198259764) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 1103464382010146836) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 7010483405318030360596) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 1026937269984591883) (lf 10805715081) (lf 10805715081)) (node (lf 34638441930775) (lf 8855274924974350483510) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 7010429355525432049672) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522845) (lf 7305658333195195957270) (lf 3522845) (lf 3522845))) (node (node (lf 32437673631771) (lf 774704903854850076) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 1116994970223067194) (lf 12819325103) (lf 12819325103)) (node (lf 57731139264581) (lf 6789194527430081380360) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342673) (lf 747685506053357600) (lf 3342673) (lf 3342673))) (node (node (lf 1026915284114751620) (lf 8855491083462813499420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167501956) (lf 1026937269984608340) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630361895557480490) (lf 7453178237092054122508) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85765396856843) (lf 891803992664358950) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 106507) (lf 900822189384204346) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 1116994970222805044) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 1103490771363348516) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905708437720) (lf 747678908983590932) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 125353654517846) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 954863182601158710) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 7305586267904576503816) (lf 5973401673) (lf 5973401673)) (node (lf 3260715) (lf 7453340372176197894166) (lf 3260715) (lf 3260715))) (node (node (lf 121506840682651) (lf 1116978477548339228) (lf 121506840682651) (lf 121506840682651)) (node (lf 12685025441) (lf 8855355999663247949896) (lf 12685025441) (lf 12685025441)) (node (lf 61029942616103) (lf 855758702970912776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 6789149506826970382372) (lf 3490139) (lf 3490139))) (node (node (lf 2617548809) (lf 7822239236948668891180) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 125351037190230) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 7453232280287582666764) (lf 16175194347) (lf 16175194347)) (node (lf 1080949681536499740) (lf 909820590197129258) (lf 1080949681536499740) (lf 1080949681536499740)))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 7305793455477668479024) (lf 286725)) (node (lf 3825524745) (lf 9150404810258172526636) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964745) (lf 1053967664244621398) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 765688909446594572) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 102260621656075) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 1026930672914726964) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1103490771497566246) (lf 5436465223) (lf 5436465223)) (node (lf 2007261) (lf 6789194534027151147028) (lf 2007261) (lf 2007261))) (node (node (lf 3557007381) (lf 131950724382806) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 100061598629942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 8781325793804024987656) (lf 8120901705) (lf 8120901705)) (node (lf 3506477) (lf 7674737329858134196246) (lf 3506477) (lf 3506477))) (node (node (lf 121506572181645) (lf 8486322014807327686684) (lf 121506572181645) (lf 121506572181645)) (node (lf 104465954111648) (lf 8486457146985404858440) (lf 104465954111648) (lf 104465954111648)) (node (lf 65428391780423) (lf 882780300735184904) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391845) (lf 8781397866791225835556) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 109960223064116) (lf 7453367412465659838520) (lf 1597575)) (node (lf 10920940896786848186376) (lf 9150485875051465343020) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 110514274869385) (lf 1117024657037197402) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175186128) (lf 972854492306014220) (lf 16175186128) (lf 16175186128))) (node (node (lf 6346382602072256233604) (lf 109960223178824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 1080980466318344244) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 1103492972668338246) (lf 14027432081) (lf 14027432081)) (node (lf 3547567) (lf 7969885233938512265236) (lf 3547567) (lf 3547567))) (node (node (lf 100065692762246) (lf 1035953265466703883) (lf 100065692762246) (lf 100065692762246)) (node (lf 1531963) (lf 8855491097756464660534) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 7674566185375712411656) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 738675008263716890) (lf 3473723) (lf 3473723))) (node (node (lf 1319069) (lf 8633977032190565351452) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 8634103157169387765832) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720617126) (lf 5682263784414951669772) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 7453376408669798318116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 131950455947316) (lf 882809987549134910) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 1116987273641672748) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50032947060803) (lf 1103483072902791176) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 6789095454835348815892) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1035940073541779532) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1053968763756265524) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 6493884492663606050824) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 6789122477532624715798) (lf 3408153) (lf 3408153))) (node (node (lf 3825377289) (lf 1080992562758418538) (lf 3825377289) (lf 3825377289)) (node (lf 12685107373) (lf 954865381355978810) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 7305658325498614562824) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 882790196339834906) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 1080949679992782876) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1080976068271882316) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032805) (lf 7231799293808627335180) (lf 8121032805) (lf 8121032805)) (node (lf 3449251) (lf 7674674288259443916838) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 1053942375476805639) (lf 7969930297422576746566) (lf 1630343)) (node (lf 95119232770189) (lf 1053942375476805684) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 1103492969312894996) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986667575) (lf 7969714097152671875092) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 1053958868151468043) (lf 14027202705) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 900819987072614454) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 7969660047360073564168) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293473) (lf 7453250300183650320406) (lf 3293473) (lf 3293473))) (node (node (lf 102265051635850) (lf 819740897712701468) (lf 102265051635850) (lf 102265051635850)) (node (lf 12819325111) (lf 8855473085556978401338) (lf 12819325111) (lf 12819325111)) (node (lf 13134550210374361710628) (lf 8781442887394336833544) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490133) (lf 7453340377673756033056) (lf 3490133) (lf 3490133))) (node (node (lf 6912663591) (lf 900814488306352172) (lf 6912663591) (lf 6912663591)) (node (lf 98531217821735768226848774) (lf 1026937269984641108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857656139946) (lf 6789122472035066576908) (lf 130857656139946) (lf 130857656139946)) (node (lf 900805696441352220) (lf 7453277332776530870314) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548875) (lf 954857688331354156) (lf 7453376415266868084784) (lf 548875)) (node (lf 3288637449) (lf 8412553061706957799468) (lf 3288637449) (lf 3288637449)) (node (lf 44535120437257) (lf 1080990361923141718) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211049) (lf 7453313345080875483148) (lf 7584211049) (lf 7584211049))) (node (node (lf 42334217805837) (lf 1035930178205564986) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 1117002666804314164) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1103489672657010736) (lf 7449731143) (lf 7449731143)) (node (lf 2023663) (lf 792714905257377812) (lf 2023663) (lf 2023663))) (node (node (lf 117108525670547) (lf 125351037190155) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 1116992771199778870) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 7010456377123196321800) (lf 16711885001) (lf 16711885001)) (node (lf 3391797) (lf 936831192845123606) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 7379535384781250838556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 109957203279944) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 891787499989942280) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539301) (lf 6789194542823244169252) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 116557561364532) (lf 7969885253729721565240) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 954857685043019820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 9150639028225121796196) (lf 119311039013061) (lf 119311039013061)) (node (lf 16174940336) (lf 6272568606372032331796) (lf 16174940336) (lf 16174940336))) (node (node (lf 7527046286980775231620) (lf 1035937874518523976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686383) (lf 126450683002932) (lf 16174686383) (lf 16174686383)) (node (lf 132505178546321) (lf 1103512763877933126) (lf 132505178546321) (lf 132505178546321)) (node (lf 3260685) (lf 7969930269934786052116) (lf 3260685) (lf 3260685))) (node (node (lf 1543675913) (lf 1080989264223535204) (lf 1543675913) (lf 1543675913)) (node (lf 1414164371814629418) (lf 7822320309438543102010) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777873) (lf 6272631650169745866760) (lf 1777873) (lf 1777873)) (node (lf 3244351) (lf 7453232287984164061210) (lf 3244351) (lf 3244351))) (node (node (lf 2885984291) (lf 8855355975473992138780) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 8855473093253559795784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457393) (lf 972867686445547556) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 136347495333899) (lf 972881980096708670) (lf 11074117765)) (node (lf 26941055131685) (lf 8855473077860397006892) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206375243971) (lf 1103496267042521096) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859763) (lf 7453178241490100633620) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1117004865827602439) (lf 3288604689) (lf 3288604689)) (node (lf 1387139475112869924) (lf 1117021358502264884) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12544182333624451366932) (lf 5682263782215928414216) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3277083) (lf 7969714098252183502870) (lf 3277083) (lf 3277083))) (node (node (lf 5972959241) (lf 1117024658312331376) (lf 5972959241) (lf 5972959241)) (node (lf 12684992669) (lf 9150539925943575281722) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 747672311913824264) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 936833391868379162) (lf 3195211) (lf 3195211))) (node (node (lf 6778429477) (lf 1116978477548650524) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311429) (lf 9150611993433217990732) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584161865) (lf 6051225687487578062860) (lf 7584161865) (lf 7584161865)) (node (lf 3187075) (lf 7453340380972290916390) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 1080963975187660854) (lf 972891875701358672) (lf 79174032212100)) (node (lf 792728653582860428) (lf 918836583665713204) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 1103472078994309146) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023655) (lf 7674584206371291693076) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 1117009264881107028) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 8855337975369133785142) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 6051207670890045292552) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3309863) (lf 7453277321781414592534) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 954848888547082268) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341489) (lf 9150666026733141884986) (lf 12819341489) (lf 12819341489)) (node (lf 134155788370116) (lf 7674674271766769500168) (lf 134155788370116) (lf 134155788370116)) (node (lf 3424599) (lf 7969885240535582031904) (lf 3424599) (lf 3424599))) (node (node (lf 819750800901554310) (lf 94564040212524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 8855464092651374805076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 7453205258689818394636) (lf 1957999) (lf 1957999)) (node (lf 954848892238331932) (lf 828755796904312874) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1106053) (lf 1035922479140667403) (lf 7969903263730184568880) (lf 1106053)) (node (lf 7046733833) (lf 7527172396562072010796) (lf 7046733833) (lf 7046733833)) (node (lf 57730333810761) (lf 1117024657037197398) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584210993) (lf 7674728317161321299980) (lf 7584210993) (lf 7584210993))) (node (node (lf 81000834017453136398098442) (lf 1080966172666970123) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 1053954470104891444) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 134701986414640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510730430) (lf 828743702276407316) (lf 16510730430) (lf 16510730430))) (node (node (lf 116558702747794) (lf 128649974726667) (lf 116558702747794) (lf 116558702747794)) (node (lf 8120639543) (lf 1080963973643976758) (lf 8120639543) (lf 8120639543)) (node (lf 190221619118106) (lf 7969687068957837836296) (lf 190221619118106) (lf 190221619118106)) (node (lf 3522869) (lf 6789122479731647971354) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 8855274910680699322396) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1080973869248593992) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 909801898499457032) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539303) (lf 8781442902787499622436) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1089541) (lf 9328869428) (lf 7969903268128231079992) (lf 1089541)) (node (lf 102816082665643) (lf 8855392013067104190508) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882211819716) (lf 9150666050922397696102) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 811091) (lf 7231799298206673846292) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1080973871060746312) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 125351037190196) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 134706147213416) (lf 5839167571) (lf 5839167571)) (node (lf 3211535) (lf 5903651740395191353366) (lf 3211535) (lf 3211535))) (node (node (lf 3825475607) (lf 1053968765702455398) (lf 3825475607) (lf 3825475607)) (node (lf 105015911211163) (lf 8486403096093294919738) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832836769) (lf 7453223270889304653832) (lf 14832836769) (lf 14832836769)) (node (lf 3547567) (lf 7453277323980437848090) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 8412670146501176623132) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 9150666034429723279432) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584161895) (lf 7231790286609372577804) (lf 7584161895) (lf 7584161895)) (node (lf 3424627) (lf 6789194543922755797030) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 918834388870463542) (lf 8781541999571487998020) (lf 13221798021)) (node (lf 1351106279510458404) (lf 9150666019036560490540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128656485138570) (lf 1103478675124649996) (lf 128656485138570) (lf 128656485138570)) (node (lf 2007269) (lf 6272613642368306118676) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 116557292978260) (lf 10805715085) (lf 10805715085)) (node (lf 1387139475112755220) (lf 7822257256844736544822) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510599237829) (lf 6272559592575707807752) (lf 121510599237829) (lf 121510599237829)) (node (lf 3440925) (lf 7969732112650693017622) (lf 3440925) (lf 3440925))) (node (node (lf 10330573028832359645192) (lf 7527046286976412385308) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1432179319744348190) (lf 1116994970223034426) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15772442787) (lf 7305676339897124077576) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 6789149504627947126816) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565637) (lf 8634112140179386712092) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 9150639015030982262860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098570) (lf 7010456379322219577356) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 126452897726475) (lf 882796793409601574) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 109960827576454) (lf 1116992771199516683) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 1026922976333217844) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1103475378200330276) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121032793) (lf 6789149498030877360148) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161191059) (lf 6040502283) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 8855355989767643299894) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 6789077433839769534472) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522857) (lf 7453313350578433622038) (lf 3522857) (lf 3522857))) (node (node (lf 1279039888305635348) (lf 1035913683047710748) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819243169) (lf 8412634141893413404744) (lf 12819243169) (lf 12819243169)) (node (lf 1892455) (lf 7453340364479616499720) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 936836690403262496) (lf 3391835) (lf 3391835))) (node (node (lf 8486322024707295297670) (lf 1116987273641361452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 8855491114249139077204) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143398363182) (lf 7969732107153134878732) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1035913683047514123) (lf 7453376411968333201450) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1597573) (lf 1116987273641295883) (lf 1071953475720249392) (lf 1597573)) (node (lf 7046897673) (lf 8412616112101741101100) (lf 7046897673) (lf 7046897673)) (node (lf 99135754527527676485877768) (lf 1080990361923141722) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454063665) (lf 7674755338759085572108) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479126669) (lf 1116994971498381370) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 116554273030196) (lf 16040583343) (lf 16040583343)) (node (lf 14027432137) (lf 1103490773510832196) (lf 14027432137) (lf 14027432137)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 131950724382810) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 9150611981338590085174) (lf 8120639541) (lf 8120639541)) (node (lf 1810637) (lf 6789122469836043321352) (lf 1810637) (lf 1810637)) (node (lf 3522871) (lf 7453205266386399789082) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 900805693153017884) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1053952271081750600) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 972852293282758664) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457387) (lf 7305793448880598712356) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 126453166161972) (lf 972878681561825336) (lf 2483134469)) (node (lf 129205167055019) (lf 1053936877918928940) (lf 129205167055019) (lf 129205167055019)) (node (lf 972891882211819656) (lf 1103464381204840456) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023669) (lf 6051225691885624573972) (lf 2023669) (lf 2023669))) (node (node (lf 95667176423558) (lf 954875280248963148) (lf 95667176423558) (lf 95667176423558)) (node (lf 3959857203) (lf 136347495645236) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 5903588682303826657288) (lf 5839151123) (lf 5839151123)) (node (lf 3326223) (lf 7453178242589612261398) (lf 3326223) (lf 3326223))) (node (node (lf 5973155863) (lf 1080990363735162982) (lf 5973155863) (lf 5973155863)) (node (lf 855787295844155546) (lf 7822338323837052616762) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 6272640657369000624136) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 7674674281662374150170) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 9150539935839179931724) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642341) (lf 7969660049559096819724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 7010591501604692099110) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 100064886997046) (lf 7969930296323065118788) (lf 581639)) (node (lf 1351106279510409228) (lf 100061329932340) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 1103466581033435156) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 7231844334202947633172) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 1035944471588290644) (lf 11879456905) (lf 11879456905)) (node (lf 31339772698647) (lf 9150422830154240180278) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 7231790284410349322248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178785) (lf 7453232285785140805654) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 8412490002516081475612) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564859) (lf 8486529196882861523002) (lf 1564859) (lf 1564859)) (node (lf 55531981545509) (lf 7305703361494888349704) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375445) (lf 7453250305681208459296) (lf 3375445) (lf 3375445))) (node (node (lf 125355399856260) (lf 9150638988642703196188) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 1035944469373567060) (lf 1630279) (lf 1630279)) (node (lf 13355938164155175485482) (lf 7674539165976971395084) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 85771235524636) (lf 7674755353052736733222) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 221195) (lf 918836587893719098) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 918844280247222324) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769868) (lf 1103496268921569316) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905708437688) (lf 6494019607249497178132) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013756563) (lf 126452897726550) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 8486457137089800208438) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 7453160220494521352200) (lf 8120901719) (lf 8120901719)) (node (lf 3309867) (lf 7969849206241004863510) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 6863008536317934354460) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416589985) (lf 9150503904843137646664) (lf 12416589985) (lf 12416589985)) (node (lf 57731273252903) (lf 7305793433487435923464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 7305658340891777351716) (lf 3539291) (lf 3539291))) (node (node (lf 7046750245) (lf 819749695953223724) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852103) (lf 126450683035734) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192090799) (lf 747674510937079820) (lf 132507192090799) (lf 132507192090799)) (node (lf 1080949679992307723) (lf 972870984980430890) (lf 1080949679992307723) (lf 1080949679992307723)))))) (node (node (node (node (node (lf 548869) (lf 819749699509993516) (lf 7453367408067613327408) (lf 548869)) (node (lf 7046897703) (lf 7379535393577343860780) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 1080989262411497558) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 7453277316283856453644) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 102263910252602) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1035937872303685684) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 134701315325990) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 7453277320681902964756) (lf 2007229) (lf 2007229))) (node (node (lf 5704491029) (lf 136348502523990) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 1026920777310191670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 5903651732698609958920) (lf 14564368585) (lf 14564368585)) (node (lf 3522861) (lf 7969885235038023893014) (lf 3522861) (lf 3522861))) (node (node (lf 6936696433977169445004) (lf 8633895967397272535068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103366442483872) (lf 8634031099575349706824) (lf 103366442483872) (lf 103366442483872)) (node (lf 61029808136231) (lf 7453376393276635529224) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 7453250307880231714852) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 109960491499572) (lf 882806689014251576) (lf 1204363)) (node (lf 1400875) (lf 8855355984270085161004) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 8855473108646722584676) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175186096) (lf 5682272796012252938260) (lf 16175186096) (lf 16175186096))) (node (node (lf 7526974222789667537028) (lf 109960491614280) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124826914795126800) (lf 1117009263874179124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178579089) (lf 1103496271203270726) (lf 132505178579089) (lf 132505178579089)) (node (lf 3383707) (lf 891794097059708948) (lf 3383707) (lf 3383707))) (node (node (lf 10134634630) (lf 1035953267949748324) (lf 10134634630) (lf 10134634630)) (node (lf 34638576115739) (lf 9150639002936354357302) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810649) (lf 7969714090555602108424) (lf 1810649) (lf 1810649)) (node (lf 3506491) (lf 6272640667264605274138) (lf 3506491) (lf 3506491))) (node (node (lf 1319057) (lf 8855337961075482624028) (lf 1319057) (lf 1319057)) (node (lf 55530505183301) (lf 8855464086054305038408) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 5903624713299868942348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 7674737337554715590692) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 131948911951883) (lf 7453376422963449479230) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 8855464070661142249516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 1103489669972656136) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 7010456383720266088468) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 1035940071326973963) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1080990361923141684) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 7453115184498247565320) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490073) (lf 7231844335302459260950) (lf 3490073) (lf 3490073))) (node (node (lf 5972860937) (lf 1117021358502264843) (lf 5972860937) (lf 5972860937)) (node (lf 12685107357) (lf 954865381624414266) (lf 12685107357) (lf 12685107357)) (node (lf 15772459235) (lf 7453232278088559411208) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 7674755346455666966554) (lf 3342663) (lf 3342663))) (node (node (lf 55528357404707) (lf 1116978477548617756) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571875973) (lf 1117004865827717196) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258185) (lf 7453160222693544607756) (lf 7047258185) (lf 7047258185)) (node (lf 3473785) (lf 7969822193439333613606) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 1053942377423388726) (lf 936857581124190278) (lf 1122313)) (node (lf 97318390243469) (lf 1080963973643681844) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 134700107366420) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2040055) (lf 720657311219318804) (lf 2040055) (lf 2040055))) (node (node (lf 7674638256168252833928) (lf 1080980467862077524) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091763) (lf 8412616117599299239990) (lf 105015777091763) (lf 105015777091763)) (node (lf 47834326425623) (lf 666607518621007880) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326241) (lf 7969759134248457289750) (lf 3326241) (lf 3326241))) (node (node (lf 837755303000948874) (lf 837755296490618908) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819325103) (lf 9150620990736868098106) (lf 12819325103) (lf 12819325103)) (node (lf 1603336999258325028) (lf 7010591485112017682440) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539285) (lf 855771897110446112) (lf 3539285) (lf 3539285))) (node (node (lf 88859811120685952352403462) (lf 918828887084269612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520195) (lf 1035944469373599828) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857655943338) (lf 7010483400919983849484) (lf 130857655943338) (lf 130857655943338)) (node (lf 900805696709787676) (lf 7969786166841337839658) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 286739) (lf 94567328825388) (lf 7674737344151785357360) (lf 286739)) (node (lf 7046832165) (lf 8633913990591875072044) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745221) (lf 1117019159478976598) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913489) (lf 828739304229896204) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 80999653353768227677749252) (lf 1053944574500093963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 954875276826345524) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1103490772168654896) (lf 1712209) (lf 1712209)) (node (lf 16577847487) (lf 7010591491709087449108) (lf 16577847487) (lf 16577847487))) (node (node (lf 117108525670533) (lf 125353654517850) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655861) (lf 1026920777310224438) (lf 3825655861) (lf 3825655861)) (node (lf 136354006204616) (lf 7305604282303086018568) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424565) (lf 972859989864153110) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615890572) (lf 7822257242551085383708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 1026930672914841672) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 7453277329477995986980) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 5771788299) (lf 891813888269008952) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 8412670155297269645356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 9150666049822886068324) (lf 114912455598217) (lf 114912455598217)) (node (lf 974947) (lf 6493929535256949604372) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 1035937874786959432) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 128649974693940) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 134703731245130) (lf 16174948497) (lf 16174948497)) (node (lf 3293453) (lf 936830093333495828) (lf 3293453) (lf 3293453))) (node (node (lf 3825393685) (lf 1117018059967332359) (lf 3825393685) (lf 3825393685)) (node (lf 1414164371814629402) (lf 900822185827434554) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1777825) (lf 6493992579054663139336) (lf 1777825) (lf 1777825)) (node (lf 3277119) (lf 6789167515727921758234) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 9150620998433449492552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274597) (lf 6493920523659648335884) (lf 7047274597) (lf 7047274597)) (node (lf 3482023) (lf 1071946878650482724) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 136348770959412) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 26941055131661) (lf 9150620983040286703660) (lf 26941055131661) (lf 26941055131661)) (node (lf 112163810721930) (lf 1103500665089097736) (lf 112163810721930) (lf 112163810721930)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1117004865827602443) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869908) (lf 1117024657037197364) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 5903624711100845686792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293467) (lf 720658410730946582) (lf 3293467) (lf 3293467))) (node (node (lf 5973155849) (lf 774704901304713244) (lf 5973155849) (lf 5973155849)) (node (lf 1564735) (lf 1026922976333447226) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 972862188887408666) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 8486529180390187106332) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 8855473095452583051340) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032777) (lf 6125012663782550487052) (lf 8121032777) (lf 8121032777)) (node (lf 3219847) (lf 855775195645329446) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900799099506311300) (lf 1080963973643681803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580123788) (lf 954865381221548084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713566560397) (lf 1103472079396962336) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023607) (lf 7969732111551181389844) (lf 2023607) (lf 2023607))) (node (node (lf 10134659219) (lf 1117009263874179083) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 6124994647185017716744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3408169) (lf 7969786155846221561878) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236557) (lf 85767678754844) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341473) (lf 7822338331533634011208) (lf 12819341473) (lf 12819341473)) (node (lf 134155788370084) (lf 7969822176946659196936) (lf 134155788370084) (lf 134155788370084)) (node (lf 3473751) (lf 891800694129475616) (lf 3473751) (lf 3473751))) (node (node (lf 1035923583015338118) (lf 1026915279751774252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457260597382) (lf 9150611997831264501844) (lf 126457260597382) (lf 126457260597382)) (node (lf 62129856929895) (lf 7674566187574735667212) (lf 62129856929895) (lf 62129856929895)) (node (lf 85771235803164) (lf 7453340383171314171946) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1138821) (lf 1053936877918584843) (lf 909823888732012592) (lf 1138821)) (node (lf 3825606665) (lf 7822320301741961707564) (lf 3825606665) (lf 3825606665)) (node (lf 48933703852041) (lf 1080989262411497562) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856716849) (lf 882782499758440460) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95117487743109) (lf 1080966174479351866) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 1080976068271767604) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 134702523285560) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 991345) (lf 7453340371076686266388) (lf 991345) (lf 991345))) (node (node (lf 116558232961156) (lf 128652189450330) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639543) (lf 1116992771199811638) (lf 8120639543) (lf 8120639543)) (node (lf 1558295504352788506) (lf 693629116385280008) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 9150422815860589019164) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1117002666804428872) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 8781559980984648679432) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 7453313358275015016484) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 125351036878859) (lf 909828286778523704) (lf 872488965)) (node (lf 102815948431523) (lf 9150539918246993887276) (lf 102815948431523) (lf 102815948431523)) (node (lf 7969930299079227113608) (lf 9150666053121420951658) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 811059) (lf 7674521155976508391444) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 1117002667811340360) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 126450683035700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107603027) (lf 5460866824533992112136) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 6125012669280108625942) (lf 3244303) (lf 3244303))) (node (node (lf 5972959255) (lf 1053968763756265483) (lf 5972959255) (lf 5972959255)) (node (lf 102816351084699) (lf 8633977048683239768122) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832771233) (lf 7969732104954111623176) (lf 14832771233) (lf 14832771233)) (node (lf 3178821) (lf 7010591495007622332442) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 8486457122796149047324) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 954875276960628812) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 7305577262904345001996) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473779) (lf 7453277330577507614758) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 954863182198259723) (lf 7674755369545411149892) (lf 73735)) (node (lf 11068262641749675245580) (lf 837769590141796404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 1103492968776024076) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 6493974571253223391252) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 116557561413716) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 8412553067204515938358) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 6493920521460625080328) (lf 121510599237781) (lf 121510599237781)) (node (lf 3473693) (lf 738672809240461334) (lf 3473693) (lf 3473693))) (node (node (lf 10330573028833030733832) (lf 7822194192156302082076) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 11732412989545260630046) (lf 1026922976333479994) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8634112179769926238370) (lf 7453250292487068925960) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211601) (lf 7305658338692754096160) (lf 3211601) (lf 3211601))) (node (node (lf 94569074278532) (lf 8855473069064303984668) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670170696942895236) (lf 9150666036628746534988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545429098538) (lf 7231817308207136849932) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 774704906874748956) (lf 7453376409769309945894) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 109960827576452) (lf 1116992772475125814) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 1053944574500094004) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989769924) (lf 1103478676735262756) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121032761) (lf 7453232284685629177876) (lf 8121032761) (lf 8121032761))) (node (node (lf 10403111059) (lf 9328869462) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 9150503894947532996662) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401685) (lf 7010438362724686807048) (lf 5973401685) (lf 5973401685)) (node (lf 3162411) (lf 7969822184643240591382) (lf 3162411) (lf 3162411))) (node (node (lf 1279038238836817932) (lf 1053928081825628188) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685090993) (lf 8486421118188385828936) (lf 12685090993) (lf 12685090993)) (node (lf 65428391796839) (lf 7674701293364533772296) (lf 65428391796839) (lf 65428391796839)) (node (lf 3440987) (lf 972865487422292000) (lf 3440987) (lf 3440987))) (node (node (lf 3288653861) (lf 6863008545114027376684) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964805) (lf 9150639019429028773972) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503516619794991923246) (lf 738667311682322444) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1035913685531148316) (lf 7674755355251759988778) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 1138823) (lf 1116987274916986924) (lf 7453340390867895566392) (lf 1138823)) (node (lf 10920724719606016802824) (lf 8486403088396713525292) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 99135754527527676485861384) (lf 1117019159478976602) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7583965233) (lf 7969903243938975268876) (lf 7583965233) (lf 7583965233))) (node (node (lf 112711552868493) (lf 918844284475113544) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1026937269984591924) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 1103496271069052996) (lf 132505178579145) (lf 132505178579145)) (node (lf 3350935) (lf 7674728321559367811092) (lf 3350935) (lf 3350935))) (node (node (lf 5838725143) (lf 136347495645195) (lf 5838725143) (lf 5838725143)) (node (lf 991289) (lf 8634112154473037873206) (lf 991289) (lf 991289)) (node (lf 1810589) (lf 7231844327605877866504) (lf 1810589) (lf 1810589)) (node (lf 3359035) (lf 7674566195271317061658) (lf 3359035) (lf 3359035))) (node (node (lf 1297054836638056464) (lf 900805693421453340) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161633475) (lf 1080973869248626760) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 8781623031379431981064) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506539) (lf 7453367401470543560740) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 128651921014836) (lf 8781623057767711047736) (lf 4630618117)) (node (lf 129205167022243) (lf 1080958476085805100) (lf 129205167022243) (lf 129205167022243)) (node (lf 972891882211803272) (lf 1103472077786349576) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2007267) (lf 6125012668180596998164) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 112159514902604) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1035953265466703924) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 6051162634893771505672) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 7969687076654419230742) (lf 3227927) (lf 3227927))) (node (node (lf 2214764553) (lf 1117019159478976523) (lf 2214764553) (lf 2214764553)) (node (lf 846779546229620890) (lf 8412634134196832010298) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 6494001586253917896712) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 7969822186842263846938) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 85767947468828) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 1035940071327055948) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 666609717644263436) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375481) (lf 7231952430489609371686) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122439) (lf 1026920777309929483) (lf 936856481612562500) (lf 1122439)) (node (lf 97318390292645) (lf 100061598367796) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1103469879568367636) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 7305631310497920057364) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 1035944469373550603) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 7527172402059630149686) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 7305577260705321746440) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211553) (lf 7969741119849947774998) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 8633850931400998748188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292335) (lf 8634103149472806371386) (lf 12819292335) (lf 12819292335)) (node (lf 57731139018789) (lf 7453277314084833198088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 7453277327278972731424) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 9150666010240467468316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 1053958868151484500) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 7969687071156861091852) (lf 131407411962027) (lf 131407411962027)) (node (lf 819740897712504843) (lf 7969903258232626429990) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 352267) (lf 954865381221548043) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 954873077803057204) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 134701181108260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1121531563521802424) (lf 6789167512429386874900) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 126450683002891) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8634031089679745056822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 7674521149379438624776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375405) (lf 855766399552307222) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682645) (lf 7379517370382741323804) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466222612656) (lf 954873077937373256) (lf 104466222612656) (lf 104466222612656)) (node (lf 61029808365639) (lf 7453367386077380771848) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 7453232293481722200100) (lf 3318163) (lf 3318163))) (node (node (lf 3825606695) (lf 819749696221659180) (lf 3825606695) (lf 3825606695)) (node (lf 57729796874311) (lf 131948912263254) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194343) (lf 6789167508031340363788) (lf 16175194343) (lf 16175194343)) (node (lf 1080949681804935196) (lf 7453313364872084783152) (lf 1080949681804935196) (lf 1080949681804935196)))))) (node (node (node (node (node (lf 155659) (lf 837764098019508268) (lf 7674728336952530599984) (lf 155659)) (node (lf 7046750217) (lf 7527109346167288709164) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852101) (lf 1117018059967332438) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080995317913796782) (lf 7969786150348663422988) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1663115) (lf 1026922976333217803) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 1053952271081603124) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1103512761730449446) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 7674638249566820237332) (lf 1810621) (lf 1810621))) (node (node (lf 5704687637) (lf 136347495612427) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 1053942375477067830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 6125012661583527231496) (lf 16711885013) (lf 16711885013)) (node (lf 3326257) (lf 891795196571336726) (lf 3326257) (lf 3326257))) (node (node (lf 8117414157133615939732) (lf 8855256896282189807644) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 8855392028460266979400) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 7674737322161552801800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457381) (lf 7969759141945038684196) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 112159514787892) (lf 7453376419664914595896) (lf 1335435)) (node (lf 58827831877675) (lf 9150503889449974857772) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614601) (lf 9150621013826612281444) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507124760752) (lf 5903633724897170210836) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7527046280383705464964) (lf 109960491647048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 6040502324) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 1103500669249847366) (lf 16174948553) (lf 16174948553)) (node (lf 3178765) (lf 7674755343157132083220) (lf 3178765) (lf 3178765))) (node (node (lf 12215050374) (lf 1053967664244621323) (lf 12215050374) (lf 12215050374)) (node (lf 34638576050203) (lf 9150666024534118629430) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810641) (lf 720650714149552136) (lf 1810641) (lf 1810641)) (node (lf 3522875) (lf 6789149501329412243482) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 9150485866255372320796) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 9150611991234194735176) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 6051198665889813790732) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342703) (lf 891802893152731172) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 131950724382772) (lf 7674755366246876266558) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 9150611975841031946284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99739700883462732043010058) (lf 1103490769484300296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 7231817312605183361044) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1053954472319729740) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 1117019159478976564) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 630578721601978376) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3522841) (lf 7453205264187376533526) (lf 3522841) (lf 3522841))) (node (node (lf 5973155861) (lf 1117021359777448042) (lf 5973155861) (lf 5973155861)) (node (lf 1548461) (lf 8412670162993851039802) (lf 1548461) (lf 1548461)) (node (lf 15369789635) (lf 7674593206973476683784) (lf 15369789635) (lf 15369789635)) (node (lf 3408201) (lf 7969903251635556663322) (lf 3408201) (lf 3408201))) (node (node (lf 3557138469) (lf 1026906483659063324) (lf 3557138469) (lf 3557138469)) (node (lf 125908377247941) (lf 8486529206778466173004) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 7674521151578461880332) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506553) (lf 828753597881057318) (lf 3506553) (lf 3506553)))) (node (node (node (lf 139273) (lf 1053942375476805643) (lf 972886378143219782) (lf 139273)) (node (lf 103915728511117) (lf 1116992771199516724) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 1103472078725873686) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130791) (lf 6493992585651732906004) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1080980466318344203) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 8486403093894271664182) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788998) (lf 5682272789415183171592) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3227943) (lf 765694407004733462) (lf 3227943) (lf 3227943))) (node (node (lf 102264984453258) (lf 900805692213329948) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819292335) (lf 8855491099955487916090) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727093284) (lf 7305739390291907379208) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359063) (lf 882793494874718240) (lf 3359063) (lf 3359063))) (node (node (lf 127005875298467) (lf 954857684640104492) (lf 127005875298467) (lf 127005875298467)) (node (lf 109964519030918) (lf 1080980466318393428) (lf 109964519030918) (lf 109964519030918)) (node (lf 129207784521898) (lf 7231844329804901122060) (lf 129207784521898) (lf 129207784521898)) (node (lf 918820095219302428) (lf 792726999885283370) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 548899) (lf 94567328858156) (lf 891809490222497840) (lf 548899)) (node (lf 3825508361) (lf 8855274919476792344620) (lf 3825508361) (lf 3825508361)) (node (lf 48933166948361) (lf 1080992560946430038) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 7453340366678639755276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000833945388945089052676) (lf 1053944576715079738) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 1026932871938015284) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 1103496269726875696) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023615) (lf 7453313349478921994260) (lf 2023615) (lf 2023615))) (node (node (lf 85771907383428) (lf 126452897726554) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136309) (lf 1035927976699183158) (lf 66524279136309) (lf 66524279136309)) (node (lf 190221619183690) (lf 7453178234893030866952) (lf 190221619183690) (lf 190221619183690)) (node (lf 3473717) (lf 6125039693076896153626) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 837755298369716252) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 1035937872303800392) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 7674755336560062316552) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 7969786163542802956324) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 9328836660) (lf 8781541992974418231352) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 8486457131592242069548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502109321) (lf 8855491124144743727206) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 6789077440436839301140) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 1053952273296474184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 131948912230452) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823225868432) (lf 134704133898320) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3326221) (lf 972858890352525332) (lf 3326221) (lf 3326221))) (node (node (lf 5972877333) (lf 1117018059967332363) (lf 5972877333) (lf 5972877333)) (node (lf 1414162721943142426) (lf 900822186095870010) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1712289) (lf 6789140484234552836104) (lf 1712289) (lf 1712289)) (node (lf 3309887) (lf 7453250302382673575962) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 954848888681562140) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 8855491107652069310536) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642343) (lf 6789068428839538032652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359091) (lf 6789167522324991524902) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 837769595577647158) (lf 7969885260326791331908) (lf 11074183301)) (node (lf 24741897609229) (lf 8855491092258906521644) (lf 24741897609229) (lf 24741897609229)) (node (lf 128656552321162) (lf 134699302060040) (lf 128656552321162) (lf 128656552321162)) (node (lf 1108019663920054450) (lf 7969687075554907602964) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436219409) (lf 1117004867103031372) (lf 5436219409) (lf 5436219409)) (node (lf 11363446580124630417428) (lf 7379535399074901999670) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522401300) (lf 6051198663690790535176) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3375389) (lf 6125057705276382412822) (lf 3375389) (lf 3375389))) (node (node (lf 10330428900450144256008) (lf 6715389547731715719196) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 11732412989545260630046) (lf 1053944574500323386) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 6494019600652427411464) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 7453223284083444187168) (lf 3457357) (lf 3457357))) (node (node (lf 55528357404677) (lf 8855464061865049227292) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670172896167502018) (lf 9150621000632472748108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 6272586616372495335436) (lf 1925227) (lf 1925227)) (node (lf 3416479) (lf 7305793449980110340134) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900799099506311300) (lf 1080963975456096310) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 102260353220660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 1103490771094913056) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781943) (lf 738671709728833556) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1117009265149542484) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 7822338321638029361206) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 6272568599774962565128) (lf 1777753) (lf 1777753)) (node (lf 3424553) (lf 792716004769005590) (lf 3424553) (lf 3424553))) (node (node (lf 15944730714125) (lf 85767947190300) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308721) (lf 918844280918343752) (lf 12819308721) (lf 12819308721)) (node (lf 1099004218327990436) (lf 828737105206640648) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490135) (lf 7674755349754201849888) (lf 3490135) (lf 3490135))) (node (node (lf 1035927981061849222) (lf 1053936877918650412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 126457193447558) (lf 8855473099850629562452) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076833871) (lf 6125057699778824273932) (lf 61030076833871) (lf 61030076833871)) (node (lf 85771235835932) (lf 7453367404769078444074) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 1204357) (lf 1080958476085461003) (lf 936845486496284720) (lf 1204357)) (node (lf 7046897713) (lf 900814489246040108) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874249) (lf 1117018059967332442) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161873) (lf 7674737324360576057356) (lf 7584161873) (lf 7584161873))) (node (node (lf 112709673787525) (lf 1116994971229945914) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 1117004865827602484) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540187664) (lf 1103490773108179006) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3187075) (lf 7969849205141493235732) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 131950455947354) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466997) (lf 8486529194683838267446) (lf 466997) (lf 466997)) (node (lf 1558295504352788506) (lf 6051252706886319079432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 7231844337501482516506) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 7527172387765978988572) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1026930672914874440) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 7969930263337716285448) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 828752498369429540) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 125353654517812) (lf 7969930289725995352120) (lf 4630585349)) (node (lf 129204227498147) (lf 1026915279752052780) (lf 129204227498147) (lf 129204227498147)) (node (lf 936859236700815496) (lf 1103458883646619656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 679987) (lf 7969669061156398088212) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 1117002666804314123) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 128649974726708) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 5534653800828964536328) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 6272586621870053474326) (lf 3260687) (lf 3260687))) (node (node (lf 3825393673) (lf 1053968765970890854) (lf 3825393673) (lf 3825393673)) (node (lf 855787295844221098) (lf 8855337977568157040698) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564335777) (lf 738665112659066888) (lf 14564335777) (lf 14564335777)) (node (lf 3195205) (lf 7231952423892539605018) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 8634031075386093895708) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 954875277229064268) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032807) (lf 7453151215494289850380) (lf 8121032807) (lf 8121032807)) (node (lf 3506547) (lf 7969786164642314584102) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 954863185889493046) (lf 909834883848290372) (lf 188423)) (node (lf 1351106279510458380) (lf 900819985864507444) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 134699570495500) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 6789122476433113088020) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 1026937272333533268) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 8633913996089433210934) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 6789068426640514777096) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490077) (lf 6789149499130388987926) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 774704903586414620) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1080966172667232314) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 7969759126551875895304) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 7453232291282698944544) (lf 3244369) (lf 3244369))) (node (node (lf 125355869642914) (lf 9150620974244193681436) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670172895966150788) (lf 116554273046612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545428901930) (lf 7305604284502109274124) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 774704907143184412) (lf 7969885243834116915238) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1138699) (lf 900822189115768890) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1080966172666970164) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 1103483074781839396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13872496543862660726840) (lf 7969741118750436147220) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013723795) (lf 125351037157387) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 954863182332723254) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 7231799291609604079624) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 828744801788035094) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305586188) (lf 1080949679992504348) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685090977) (lf 8633995070778330677320) (lf 12685090977) (lf 12685090977)) (node (lf 61029942616135) (lf 7969849198544423469064) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 6494001601647080685604) (lf 3473755) (lf 3473755))) (node (node (lf 3825524773) (lf 7379517379178834346028) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 9150666041026793046100) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090855) (lf 6789149493632830849036) (lf 132507192090855) (lf 132507192090855)) (node (lf 1053928084040663068) (lf 7969903260431649685546) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 1204359) (lf 100064886702132) (lf 7969849224932702535736) (lf 1204359)) (node (lf 10920940896786848202788) (lf 8633977040986658373676) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 114912455614661) (lf 1080992560946430042) (lf 114912455614661) (lf 114912455614661)) (node (lf 13577312605488242360368) (lf 909804097522712588) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112711552835717) (lf 954873081225707592) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 1035944469373550644) (lf 3288719405) (lf 3288719405)) (node (lf 114912724066449) (lf 1103500669115629636) (lf 114912724066449) (lf 114912724066449)) (node (lf 3482023) (lf 882786897804951572) (lf 3482023) (lf 3482023))) (node (node (lf 5838921751) (lf 136348770959450) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 8855473083357955145782) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 7305631303900850290696) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 6789140494130157486106) (lf 3391803) (lf 3391803))) (node (node (lf 10805813393) (lf 8412616103305648078876) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 1117002666804461640) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 1071931485487693832) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539307) (lf 7674728330355460833316) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630683653) (lf 128652189450292) (lf 1071957873766760504) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1116987273641639980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1103473177297993736) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 6272586620770541846548) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 1026932871938015243) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 1080989262411497524) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 6124949611188743929864) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 693636812966674454) (lf 3277079) (lf 3277079))) (node (node (lf 3825475605) (lf 1117019160754192486) (lf 3825475605) (lf 3825475605)) (node (lf 855786745484361882) (lf 8855355991966666555450) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 6789149491433807593480) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 828747000811290650) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 1026906483659030556) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342661) (lf 1080976068271849548) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584161893) (lf 8781316788803793485836) (lf 7584161893) (lf 7584161893)) (node (lf 3408249) (lf 7305739406784581795878) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 1035927976698888203) (lf 972885278631592004) (lf 1237127)) (node (lf 97318390292621) (lf 1026920777309929524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 1103472078591655956) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986798679) (lf 7453205263087864905748) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 1035944471856726100) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 7822320307239519846454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 7453151213295266594824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244321) (lf 747680008495218710) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 8855211860285916020764) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564855) (lf 8855464078357723643962) (lf 1564855) (lf 1564855)) (node (lf 1603338648727339076) (lf 7969786148149640167432) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424597) (lf 7453313356075991760928) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642884) (lf 819749693805723692) (lf 125355869642884) (lf 125355869642884)) (node (lf 98530627489893313900199942) (lf 1080980466318360660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 693631315408535564) (lf 131407411765419) (lf 131407411765419)) (node (lf 819740903416971292) (lf 909818391173873702) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 614411) (lf 954865384912748602) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 109956934729780) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989720716) (lf 1103478676869480486) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1121531563521802424) (lf 7453250299084138692628) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7748434236364146507923) (lf 126453166162006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8855392018564662329398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 7969669054559328321544) (lf 5973385289) (lf 5973385289)) (node (lf 3440941) (lf 7674728322658879438870) (lf 3440941) (lf 3440941))) (node (node (lf 103914654638221) (lf 7822239228152575868956) (lf 103914654638221) (lf 103914654638221)) (node (lf 104466222612640) (lf 954873078205808712) (lf 104466222612640) (lf 104466222612640)) (node (lf 61029808365607) (lf 7674728314962298044424) (lf 61029808365607) (lf 61029808365607)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795))) (node (node (lf 3288653833) (lf 8412535047308448284716) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453641) (lf 136347495645270) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194287) (lf 7453250294686092181516) (lf 16175194287) (lf 16175194287)) (node (lf 1116978478555529244) (lf 828759095439196208) (lf 1116978478555529244) (lf 1116978478555529244)))))))
set_option maxRecDepth 524288 in
private def p32656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b347688ec702da0234000815c9da3468c0fa8ed0a36306b403e827903320b748d88dd9049a08ac37b87cd0e520d4a8d8c2dd033206b403e8279064e46da8b5c27900ba3ec47958edb1bf201f40cb832701d6093411686fb0efa1b340ae816d02de3d5c8b58e74a2df45bc8d851bf805e00b40ee90c7022d45be8b78d4523763b6a8a8c07d010208bc11681ab049245447be51bb826246ea8dec52d1fb946e63958354a2df0a0c8b782dd1d763b8c03d8197064e06b411786f70f9a1ca41a8516fa2de0a0c03d8197237246cc7f151bb9eae14b409c8fdc87df018c1f751b9864e06b48dbc22f236b1bdc3e6872906a946ce0ff8d54a3633f2c80091af83fe35ca8b7cd0f03fe3cca365c6cb045d1cbe1a1833a8d9745bc365472b8efa1cba373c6e70f761caa8d6cffd03fe35a28d5d1a91db60b647e051a985ba0b5c77951a780f2030c128803b011944ce06d9132a0ff021483f4a0980ba011403746b78d6e02ba503ca09088a281a8d2c04121351ba6020805d0dd1468e022909aa343011485d519f808242ea8cec0e30175451e8a38090a243048c00b912080eb011c03a519b894e18aa8c6c07d0d791a7602a807f0d3a46323a5c7cd0e95466604282890175113e043844ea32f0ac405d519580c20a2c05d5193881612428c8c4a10c55463e01a8090a31b120402a838d07fe0f828c5c7530925462625280baa30f035c13846bb8d7602ba358c6b1015d1ec63e787b10c714616027810e8e5b1e8c39651838efa1bea89dc0852275049602f8124a303065c8bdc07b22f51ce63dd8738a2ff06c4136517d81da44c23a2c7310e8945ee1a7815d0e5e1df43665179a22e45628a3d147015d45de0d881d4a2eb1acc0575137864e02bc89b815ca11f02bc24b908f0d6145060d79140a2e719c41904229864e08a2893c061224d45c603e82288e171f3c385471f8f9e1c7a8b7c7a30df145b602e916b808644828adc05d22b545a637d877d0d59459e04080d504ca45428b2c103020e26da8b1c28b03d5458638786f18f5a1bc2350c6a10ec5449e14591268ee71f3c3b947c18f861f0235cc6b9015d1d763e7875ca2bf0aec166515d85760cb28adc0db2285456615d82caa257034c895514581a245128abc15b22a544c602f9130a2a70aec8a946f58f961bd28aac7bb0dcd1a5e05786b10d2e1b6e36d819c8d7b015c05786bd0241454e165910f06591c763e8871c8e171c2c16546a98f9a1aa289ac639226a1e028a8c04b0145453e3e686f6a29b068c1c2514b831e05b48a4c0af011e451e35887cb0d4d4516040804101451a763a280af0d3a1aea35ac6b5015d1cfe3dd873ea287010c03546bd8d7a1eec35a512b810205ec8955141852e44fe03082e903d544f63d186ca8d931f34364513b8362091a39dc7cb0e7544e63a98490a26f1b243e686b282c7020c0b146e981a201aa35fc6bf0f461ba289ac7d10f5d077e04281de8dd705b43eb4453810e114a34dc69b0dd544ce020806a8f2f1f3c3cb513185d6048a897c6eb015e1a6c35c41df8526090a0ebc1d70032077a896c42f0f55059e04180f502cd44ae02480a2a253018414b9127835e07aa3d5c05d00e11a7e34f87aaa24b006c01781d4a247011c036512181b201aa88fc08302cd44762fe86928e3719541dd851f09b51a8e351871aa21f443c38e41b9837206ec32750cf8692433a33cc6510a1219e2350c6a10f8d446e04d847ea233056c0b951178f7e44563e7870aa227197c1ee84e6a22319a4328831f0cf9076602581d88e2b1f4438a510f8fa21c22886c4b50991442e08f82e0a2130ae40f182de8f671ecc31c5107894a189a882c6d30ebf1f0c3af47718ee21f4436751038cca1a4a880c6650cf7194433d46c58d421b1287fc66521d543f603484f919fd1a9635287710a1d43ee32886670cf60dbc31450f98942188a87bc511065a43d63bc877f0e4943ce263850f21e31d6c877c7d10ee143b60ad832ea1d7194433c50e9834614e2873c51121cb18e43ba87c30f65438e27390e18eb61d9e3e88766a1bf0ce419d82c50481437616690db8da61c363e1870ca1b30e0486bc2b3055602ea86ac4b70a21434e015802d0aa9433e29190cea1a306fc14a8240a19f067c04d8188a19b0d2434450cb852608fa864c2910481431e28f83c708e915ae329856aa18b13c4861c4b3098d430600b802d07a142fe0d88261047d42f61ad8338a177017406d806aa1730e5c2264bc7978e42de85b85a70b762f3a85bcbd50b522f325e3cbcb179216bc5e350b5a16a365c1fe8d88a16b42b46cc84011b0d42ce087802b03b542c61a1833ca15f0d1c34450ad88260fec6c550ab8e8242a63d186bea14f06cc0da864e87cf018c1f350a58c4618ac851c28f0175428607984c0a13f146c23d467f8cce19fa84ec4810929426e06c909980ba01aa84bc0ed0221425628d847e8d03142c34050938ca2199433e509180ba036c037508f8f961d4a226c087089914d629a8688a11b149c344508b8a521a22233c0870722119a1f4c05d084e0fa2036c05d01ba10b4036446788ce1132844c63f210f148c842c34b0d11420e1a490818a461a2283fc295048541f60db823ea0f711142eb47838f9e1e0a83cc51b0d1141de2228514a0eb12a405d507381fa0582838c4bd097e00c2837c1b7052207ca836c4b70a1d) (ReplayFast.packedGroup 6 0x401480587b788ba120c3db4d7d849e42b2359c035017e4002049cd9300d61bd48c786b303fe024a365c2bb0655024e04986ca8d5b11740474093a36e024c8d9803904023aa48be8f08812746dc01981ad031e01ec065819b04ee0164094813520d2331466f8d91049a05b401e822b1afa453c8c184d722ea1ab408a8093004a00b422a83d1085603946ca8d8ea0d304d401991b3007a08043d59069085e415a8dbc277035a464c8d9c2011c3d464e065816d049a40028c7c06b232601ac7e883711eb51bd679586f51f61364e37484730fa23ed2239c6e908e646cc7d8418183021a22239c6e91b26463a0c1c0d7030611cc05251b58bfe02ea8d8c38f07cd46be1c783d09b2707fc1008d92a35b1944344519386e23c6a8c7c6f51e55462e358918aa2f71c9c31c4d95890612146c28d9500c63fca7e8c6f500d608047e88f71040207fc0fe81ad22f645b46c95181871e0fba8bdc27506e2382c747824d018605bc01c90009fa307fc7e8837103fa46948d6516f8056005c0ea516b8ae60fba8b1c51f0d113f7e1c783ea9fbb1a643844fdb8a5a36427eac38907c13f463748d208f77127431541b583aa06d42f3417f82fe028a3dcc02b03b91bd603586f51eae1eec3dc8fc1042e3f7a3dcc0cb031e09d43748df9049a05b48568f7d008a1eac84c80dd1fb6458c73a917d1db6015c09a8fdd085e10a47e88fd5007a117424187b8a2c704a48b15165871e0f52856c03b03564006046916904551bd613a90011bf2093406187bb01b245b473a816f0072023435386f5045606ac8568f7ca2c73b6c1758126a2a304dc8a5c7c31db50e561ca83930c9d400637487bb9a8a08647ef41a78e2a1c22035c06b05aa069c3dd90011e663f8c13f8327032e06b41825147808642628a1c16f05f91eee0d387bb0d9542ce370819ca09314846aec34903111eee0d382011e92069c03582d5035a09dc3dd8d5d04021be43969121209135761158d5d049a3762856c04521313576117822b064e093470747bb834e1ba43dd87d19aba081c80a47bb8dd2069c3dd91b28f9f1f0c77147bb834e1ba43dd806a8e53453c39447cd9c961f2e75d87c381da04923ddd1af05aa06b413b81ff1a1e0c9c0cb8305a36a08ba17ec0e900e108b617e86470609069e03582d51e563f2c7d88fb5064e09fc0cb81a71bf209348da822c834f3cac7e581971f6209fc193806b05aa02043748d4523763b6c02f87c31eae0d3c09e87291cea453c02480ed045e08b40d3800d0356092401891811efa05a48a880ab01ae1eea3e1cf2b032e0c9c3e587c302f639d23e1cf2b064e065c3e187cb81a609fc8da91508f873cac074819704fe0c9c0b4917a8f77006c8df47b980f2451a3dbc0c122951a76243869c80e309fc038422980fa08a23d9c0c923251eb602790b28f4f01e48c747a5809e07523d1c41521591a06328868082bb01ec0ae409180f20242115c07d04550f8602d83e0811b01e4046444980fe11221efc05b07bd0f8e02d83e283cb01640f2412180ae0482223c07f088d023e03c808e812701e4049422f80fa08ba116c07d04591e1602f91428eff1f0c3d9476b8f861daa38cc7c30e311bbe3e186ee8e671f0c3c246d18f9e1b42008c7bb00211ac63e586b08e4f1ccc39347138e661c4a382c7330e091bce39986f28db31ccc36c46c78e661b1a3bcc77f0ef11dbe3bf876e8ec71dfc3b147518efe1d4236bc77f0dad1e6e3d6879a8f231eb43c8474f8f5a1d3a3a4c7ad0e911e1e3d687868d331f4434c47958fa21e523c6c7d10f191cc639887a68eb31cc43ac477d8efa1e92370c7a30dc11cde3e687368c731ee431c47b58f6e18e23d7c7b50c711a663d7863880231a640085121864e065c13f834ea1a30a4c2fc835b048d432e03091628cf3199c33c50c9810a434285fc0852191424604290ca8cff194433f507d810a42fa055c0810155029e04080a68adb194c2b641eb80c207aa228c08708a107ce03081f283df01840f741ed80c207b20f8c06103e1091e0428246847f021411f4241810a0902121c085048541ce042907c848b021412244dd8caa1372039c05d00e5029604080a48147020405140a9810202a22b8c6530ae115be329856e89c3195427044db8caa136a26fc65509bd01be02e806e8cfb194433e506f810641ca0b0c08302c10596041816487d7018c1f543ed80c60fb2822c66721d541061cb83e69fef01148484ff580c241ba7f9c29b01753fbe07681229fdb0964631c70f0e031eb438046fb868e09a237bc0d301020c9c0388169014a028c28d83470d12195431e8c630bce459453a406b80d6049e02f81268d9708047fc418586920612359c2011e91048e02f8122815f02bc0b6816b1b6d02be6f5816f1cbd01c603e8197064e1b2c0ae406d80be4482035d16f00d63f2c8008f411fda3be402c827700f606540d68fef1ec6032c3748e0f049a05b411586f70df61f343be86b30d5a02bc0468033007a410402e807100da108c823848320893fbe0fa91a31f3101ae0358f331f6a3f8c7758ed180f6065c1938283035a0b748db406b84f21ba48b580591da23cbc7718dff018607d47c2804523463d6c09a8ff700f60174035807101ba10bc2148ff51fde3fcc22e803d0906452a768c27900fa06b48d88ebb1b8a065c19380c3049a08bc37d877d0d5a)) (q (ReplayFast.packedGroup 6 0x178a662c239066d2226157862690730d044448839127b0aec19748fd80fe01f43e843318662199442fc69512790cc603d807f00fa1a4c1a6835f06b6244447e885f111212dc15e8331189343d428b47cd8f361f4c03b87cd0c761f2c349881386c21f3c3f9d0d70c4d1f3e25680ba8f9701fc03e85eb0bf21f2a3e6c7cf0f9a204a3e8c53f0bb11f3e03e80790e02095c14e874f00fe18ac2468461094223123e6c07b00f201f4344834b06861fcc444883905760cbc39286d7020605d23e5c5d712691ede25a85148f0b020406980ba8df3148c8678349017602040c446f78d0e11d2310c38f08420f9a2f8c04d01491636227845307224252239c04f03b510c607080ba860b194c0ed42fd8a96178213bc27923721ae2115c51d0319060e28d8161002e02920c0c041014903a614786210c0d024604180bb003e0582038c60d0aee17c2033c0c5007a117404840338066019c7d880711aaa03a47ad813d026208aa074c0711aaa0dec13b8fe880e33e147ad80db22b639fc84c8129002e0494771406780e2019c0388033060a03a46878f1b00ba03048998dd881d30c1403887b7006603a417e80bd22b634840608cc50092060c8ad8c490302365405142fd835a0bf421886e91c0910c602e9133015e0dbc89840e9860a01c43db803301d210c42c684731a41163605e878488e703346c744319ede06b437482fc860b0c14218916d1a1d10c618287cf0f6e00cc1b9858c860b1f3c3db8033060a343c79c91a11c1d0c16297803306e601c401987b71c3603143e78305234210c437b81f71be110c63db87cf0dd20c12117c43100e503a6038803301d2066c0668f6f233e363a074c22f00e200cc29680e8845f01c43db8033045e11cc07446f7a0620314705458da2da0c12239d15b1892363c0628f71198908be0748e1b018a08bc239812f1b22469470e44739b8a33ea117ccdf234a36da074cd21233e3dba038c07101d208bc78d813d02621f32117c0e900661edc038822f0f8611cc2c6814902620dbc779458d9d8e04dc1b78f5e88e711cc11745558b1a164c32744738f863ff47b181311df108be0d6827d08e60dbc117447388e6050c09e8f5e88e7397c0a48e8e845f364c7e8822e86a31cb41a8422f9d2a04f47b140e980e200cc074822f1c960dec79c81370f9508be0a2852d1e8d03a601987b700e203a41b9822e869f1554327422f84fa06b41bd87d1203a04dc3e18ef881d30dcc1bd81ad08e646ac1bd8473035a09f4193822f0df21cb40cb8379069e0cec16a82d723523a3c09180e9002e1bda239d01d02863a52038c7b7035a00cc23980711a1e348417e8d7d1a1d37ae29086889b2b099c3444d7d9b2a35a40998d7c9b2b36541b78d729b2b3b446bec7c319f50bf66908cdf20d204fc6ca82fc80e300cc06d87b7228e09f403891a11e36392c790919f1bb205c46be4071a34209f40d680710dd202bc6f58d7d1cd23d3c09f8f949bd736dc705813f1bd501c68d0805d226602bc038836f1ce936561b78d6888e700cc3db827d035a11cc8b68d951a1d0c166b4827d035a0c146b94d9586e61f446b9447380660dec2398cdf1ad2051c7ed447380661edc1bd91a108e63652707c1f71e4111ce01987b706f64684374837304fa42b476d8e0f08e63e6276dc1ad1f6a07dc8004e759c1e35f47cc407180e240040748d7d1b6d386e0d68d8f1e8a3a9c8d283731c36450c82347b78f6e351476d8f57027a04c48a58e749efb0e6c1cc864e9db71edc6a28edb1cea1f3c8a88fc09ee344ac133908a9db705148de4df980fa09fc89b47b78066036c8a3803323423df40d580db1e5639d407487b71eae04fc094816b1f823b6c0388f711f951ede01991a11efa39d479581ab0dd237e48a187b69f0b468c7fc8f84a357080c7da5193872a0f428c7c3790d113a1608a85210311381674280c11c093dbe7b780c1019a386a7b7cdeb018a3dba8bec77f229f1dd42875131a26203a40388e0f01823d8a898ce5f018236da17ecd7305fa337a856ce6903ee3a3a834ccdf02d63482813c28f0d25408e63182529ff307ec7fc5015805a0fba809c025024540461ba86889ffb364c7fe500b8eb2125a7dacfb51c1540066f891431cd13ff613e81ad1fa30c9c11786f90e5a0c9c1a84fb5a2863a3a7c6c2db1e713dc68988f5d802e4262799c01521313a167428f5e9dd715142b54e85840a3dc2702ce051c15387e2fc85e49c0b081470f4dc5a34a37126cacf2103ee3ce23e8c327045e1be439687d09b27065c0c78f62860b0c9c0cb82d706091f461bd912105aa3fbc8d547cf86f600ca3dbc3731f951cc6146919c8deb152c2f346b38e6217d2035c05307a100ce0198fb500d63ff4102901488e705bc6be4277826e050c115c7cf1cfd00ce01986f500d607f47f440938a8a179a019c6f500d611cc37a81ad04ee024c126822b2306030c03e805900d63f440c7816d23261ae43598033007a07f46b49023224640c4241902708461eaa239c1fd1e71024e37a806b08e607f4705406b80d6364c0498fb51fc60dc43e88e051f6a09f47998f5d02da03046be8f8d00f601640228d9522fa3bac84c87ab01ba404409a9013085e10a4802900b007a1eda6cace051f6a09f47998f5d02da03046be8f8d008a01ec02c8e850072050484c87ab2026037421784292022) (ReplayFast.packedGroup 6 0x46fe0438085044e47026e6c14f101e465c04380850a36373411391bf0fde1f9c8e0c44506263fa28dfc227010a020c75c8e55237b0c4c7964eb98102021404583131bf9373640791970a363ae26e0cdd11b820b6c6e64eb9810e02040148015010a020c34a8eb90ffa250c474891b1192024c0ad808b07ae24ac1d48dd49d733ae48ddd00110b13ae60a79001118e0c4c75c47b58f6a46e63b184c69e771d8c3da4f398a4611ea79bce571c8605b46d74eb9810e020401480150106374479c845b08b23cdc79d84a707a1203e402814f2026203c0418315232e1f5c0ad8eb9023e2032759c47d08f6126c1ea4de59bc237941938eb2a367141426d51ab8ac246a63c3870ea26f0d1c0408085055e09b2823c2b902060b32799c2b905993c462f9877d0d71372e0e68dca9d9f02c47994eb58b6e170c4924eb38102020c89b8de49d2f05c47594e59869a0e0272ac7e702b622f2729c0870102128423d4e31839238b629f8560829f053c1904de1810a3c446f0816d02de394a6f0cf11010202146d5816b1bc1336634a892a90b3411c3fb414fa32e053a410c4450ba5207e2df85608cf314fc11385d485c31114287414f816e009c0f59013029e0b8442c86790206207a33cc0150162426408188211066056c33c811f105d19e60418eb519ce078c034883b0cf2209242cc025002a043c05b802703d602c484c87df0fb6141c3f6811f0a3243f43f289350cf21fc40ed87f50396078c76742e1804a005408783092026021404188590fbe1f843ed82bd059a1c2438a87ed057a0b8242cce2d029e009400a810f01624264184901301020214041884f103e336415d82cd0e221b5c42c8e310262141c6714859826a38c20a7c3091056053c427881f10ae0aec16687110ec6469442c4e3182e6056c42d4cd9a36646dc1b88e30905733640828103105533663ed81070fd5053e0a78025002a043c43f91a90fd50b86331811f23660b820a7c025002a043c05b802703d602c484c8309202602140418e2d0fc21f6c15e82cd0e121c4438a8763029e336472a8cc9023e1fb272ac2bd0262052c8d982e10c5e132266cce51199a389c16e81ff1cb20dbc72a414f857a0c243ed82cd0e221b140128015021e02c484c80850106066c1b8814f00d21f942858cd9235538b60128015021e02dc01381eb0162426418490132372208415c82cd0e221b148dd819b06f60dc40a7806910f2142c66c8e2903fe38b266cce9702720b7473b414f829e336416e8cd0a377020404191b7023e22028dcc025002a043c8d451b79c4a36840b68e26a353404c18480b7004e07ac8d451aba36638c274bccd902723a5a8d4c2bd010a020c8d582cd0e1246a48d9811f05ba23d40ad8e3ca36738ac1938e24a357020c419882f02b6047c71251a9857a1c5438e832d02b623d4885c6632215469625984f50991467e0ad891ea1c3198c08f84f5020a13a487084c8a32f14741a480810106068c0c451718a7e089c8b4c4450bb14546264914b859a450e38987649d0b0204012801501063a140c251379e1e0b747128eb302e23702787c08101063c3c71e81711b9944ce1a38081002a021401390af22630c1413750cf844e0cbc2ea879b0e4542b63c3855ea0fb072472f4f31844e056c7984f11810202140418dcf1e2205c471f5069816e02c415a504782b62452800c087010a387a6f2c0810106374e6f28dd29e2b0c4c18c881e9bcb400472c816f1bc9374e6e98f14a06302040418f131ba205c4721501d8cba0af418782cd034e0b826edc17102d6376a722c6951129374e72281711ba540060b5816d1b613ff614881b703d93fe61458fca9fb7013405341bd837a06fc3274fd180fa09d435c4fcb835e07b27dac2191f0a3f1a7d8c0d504be029a7ccc0df01753e560d8823e9f0b3e146b082031f713e1610b81fd042a352a7b8c5c10b762eaa7b7c5af0b6a16a45d24f638a7e15927afc45908ae36ca7adcdbb027236827abc459011d3d1e1268f469e9f013c08a4f47811a45a48b84f45832a03ac0ae4f21810a0a4c05d4ef981f6447a779c05300613b8e337864e8dcf09fc0d682dd03ca1b9c1a94edb855a0d1c04e826c9da3122c2bb83e09d8f03d40914e9586ae0afc19b4e7f8a4602840c64e759cea17242df8ac09ceb2b342e18abe9cd30e1439885389cbf14f42b04e1d8a321a2208cc0ef02c9044e08c80170225386e88281749c1f19242b54e0b852a41f2702c39707d537c62af8dc58e661e621ecc54903a215b21e7c3cf00360f626cac39107a1364e38982ca9b1f1ddc3a7846292731d743c1855f0c66131a49ac3c109c1248e2538538872719242b6856b00a60e4c1e84911878e15ba46ec5450bc123160d1837e90bf0f042b548398a9200c23e9c07b00fe1edc25a87cd8eea1d7c2644737875a1cdc3aa47cb8a92151c01843318f9a1f2c19889388f9b24443bb879b0e9e01fc03c85eb0bae24d43e988c508c60e843e6851911ba0ea477589228f9b24443e589390ef61c9c3e647d38f9624e4488877b0e4e146c3e6c07b00fa1f3441c86888f9b194442f45d780fe01f42eb47cb8f961f32154c2a9232d1f3648887d30f9a1dda3e9c7d300ee149c3f947cb92221ddc3cd87ca9aab0d0c34441a1834202ea488cd55122135f608481749aab01ec03f85129a430abc1c04d0f8472))) (q (q (ReplayFast.packedGroup 6 0x51471451e980c2017409c812f19a1479615c81cb0a7a397c3309134a3c3395c8f091e519ae479e0998cc8a3cb017c02e813f23c704a467951e180be395c02e8ce9199a04b468d51df803e004c08a4e579cae0524098813d1c5d395e7618e57026e389a761c12b02863b0a8eec1e50d7e04828edccfd025233828ecc1f51ac139fe1a58e7ea3af44541664e35826204f471a51d580c601842fe85a2a3a7101478551d1840234b28e7c35b239b0d041c051cb820e457c3888763234933567458cd5040e39c28e4d14322bd471e030805f06c60afc18351c58cc239528e1c1ff03f23e2a8e0c5430b4146f6030805f06be08b2898c685226146ee1238241057e460e1a18338a2a30e241fa83de9e3f010478f512d808e44b289ec54b0bd13d1e1c8844c8d9b19b43494003837207aa000c327049a000c0ae8001001a3d1a001c6cd227a460c35582290006023288ec34521013d1e13a8f46a1c306540758120a0630e7c3274f2d84fa0792792c19902413c7e068806e9e2b0f34027856e9e1f0d2c0c4822b1dff03bc88f4ef18f361dda770c58d213d3ae63ca870890af0494183462f8cb2196c32e86570c5e18b434a8eb90f3a1de458489011206302c1af869317fa181430085110a1e02ec6078157087e11145df88571386056c5a882bf06820ce275ccb091202240c605835f0d262ff42f586050c0202ec60785d30baa11141128bbf1db628f41138b511d6f0d0474a45598e121c4c34c87c90ab219da4d9ceb70206041c4d94eb792e2041454e4e9780c207b401380ba9cab0af40ad90e69ca70d043444e4587de10e2719c0430f5538ae1d384cf0ec21d943c387130aca383631a82ce9c170e9c6fec53f0abd37c6317863122a137962a280931c1617826cac5430ad5364e2d5853d0abe245622f88f58ea21e2246ac56d0ad6014c6ca48bd8a7e37c42e9488b8a7e1e043ca85d290b317b42a085d290af146c251809b08f5213e1d983c50061203602680aa900f021c04286f48d03053c340867b0cca1a0634080b7004e07ac0199137029e201c437893b1016252a403c695100d202e18981e31f8d201e34080b7004e07ac0a7893f10ea078c1888fc6900b16cc49f4681900a00cc89b814f100e24ec2db85b912961a0445948078b9220140a785cb0b6624fc34088ac900b19ac0138033226e053c01480250cf6201c4a585cd0b8622cc402892a900f1a540a7867b004e00a401285bf0b9624c445c88058ca6150c164856b0c9e0f0426047e18a7e15840dacd930f1500ce01981b51136391401981b51136213c189814f100e02048cb87ef0fc221ec0458e0d0b6e173444588790fef129c2fe8622836b00cc0da47e78eb61d9c27441b5909e465c3f08881036a141c3f6887e836b053c8494033829e06d48cb87e70066203484987d70a0e202c3f6c4b321c100ce0a79197202600cc3f688050fee089c84980b1004a005404285070a160444037811f1c563b840a18cee900b1fb405880870052009400a8085012619943f8867d0a0e142c3f581110fca01bc1ea811f074e38cc67b81431de100ce0a78805232e404c019815b2126009400a8507022214b442c480f810e020484f4033829e20148cb9013010e0214041880f1bca089c01989150cca19f4283850b010e02140499013010200a400a83d511aa146c29888f5117a047c42b48d59d66404c0408025002a044447a88d5117a022c082811f1b41203e1a68805232e1994407852d0cf9379615e832b0e421d7c332867d11ea141c46a8dc1820a46923f3d197036a1f9c0a79013103a200c6e0891f103a465c40180b7010a009c041815b1bca251c1138f2d1d6e0b6c0f58f249bcb20740438081002a02140138083012624c484f85e70936152c45c893f0b5621340ee81cd1e45370680980b7010e020404280270106233c0458de5044e251c48f815b1b821bd40f94de581020214041919f1b9d37361a68dc78cd644726e1c34d0d25231e0e4856690b704042644859810602046e08f0f20620b6c74b8e2490af215c6e384571b85215e22c845b1dfd214e333867a901f009400a810f1bc9201605b87df804e07aa0dac7e710ea053c809885b036a141c84941b590ae465c3ef815b100a02c40128015010606d4332867d0a1604440378105199604dc71247e7901e465c3f387df10b6056c040808501061a54437900110d2089c6e7808b10a61fbe28d8e52836b021c0408015010a020c7968dd1044e093c43481b51e3d1f9e0a7880f0fde465c42c85190fcd216628c919710b21a5404080831b9a37f472988c7011646ec78a8dd0918f40044634dfd810e020400a80850106246c423894302b60c3c0da8dd1049e3c7a6e6c695010a020c6e6891b108e056c1878f2c9b9b394c6e6830f200220fa6e6c081010a020c7968dfd0116395242cc695010a020c1138eb910b20c3c796815b1caa394c48d4859908e394c41347ef901e465c6e687ef029e404c42c8695010a020c7298eb31236250c0ad82272379216634a80b7010e0204042802701062164464891b0116056c6e78dc1044e07cc37a894290b340048e191c110b2089c75c51c3810a020c72a8313118e089c79651c1816e02040138083011607ac6e051bf893614e2759c087010a024c0408029002a3aca3f7c14f0fcf1a543fe8e530fce1fbc8df90010fed) (ReplayFast.packedGroup 6 0x4a6e0df81b10ad94a66123802f08a54a5e28d90aea52b0ef46ca529381ea0582948c7bf222a1d74166928f8c6e13226adc5431ab51f9e3f384c8a51b14fc40f4d5b8cce166a3d1cd5b0f4543c625a87b721e2131a945c0cf23154a2638687748ee31dc46be52878c761a22942c93d221e45622c3c3dd0b0d4a0e3bf87990bb14a061d390c4a4ff0ef42b7527d893e0efc23f527b8e263cca93cc3cb24ef074c2b75275893a0ef421b52738efe1e62938c727065d49be3f384cea4db06dc1488246a4d710942cf526986420dfa933c0ef022d39660cd8e58a4cb1f0436952638b4e47aa787c51d1e1d000613c80009f6b01947da4df9832e37e2930c0d900e5202e2db880a9b270e946c946e783321b9a038c48b00e11a76064869ca457123491551c38406470a761c13d1d85476620291d89ee316a47b846ad818a1ab292fc28d1f31060e28e8182845309fc11451b38a3246ca12fc0d504bd481e01c92069d67146c75950c981ea04923d3c5a71cbd02fe05f87a6a17b0d0485e45dd8bba4322839c29120e54976443925b80f601f449e5259852a02ea92bc1cd04b1495633d90eb0b3a166c14b82e90c4215bc929c1af03d5494628590fea49f0afc17f524d820e469240fc1cb103d492e3ce87790a2d49261ad8692a48f0d7c3665245869a1b3283ec5ad20f9490e14581f0a4831e0c376523f8056005c0ed417f81a605fa91ec1af03dd48ee2268092a47315142b6523781ae02a2796c1ad1e5948d60278116a46716ec2d78b5aa07f40d481f85d11fd548c61d48f62a45f146426e4147828e3322916c5bd0b62171c613522b87fe477a914c66f0a86166a85ac5c90b662eb26adcd5b21691e8e6ad8d990f46366a751ca83170204244cf4d5b9ab63a8a913c5cb0b922e9a912cbf107522f3a911c5a70b7a16ec5d64f6f974e3dbc5d0522181fa447a0c0c0d10301425e0219096a43f0d0419e50bf836e42fa90ec55108961782842c51d2109486e2cf859b05f6048a90cc28b03d9423e13c80cf0c36423a12fc25f242f013405151f799c604dc71b51d38eae12427aac7ab00360f9a011c05f1eaa008c8e991f70806101478651f780be017467f84011a0147d6291818ca3a714ac02f805d0046474c8fb8cfca3a73d54011805f07fe474a26cc4b5098d008e8fa84d90046017490b812b0a5a14ac69152178252008a8fac023025247d290ad0110c5547d67aa84d907fe14b48fa45318a624042909c3f920b9480e260864e89b3008c0958023025e3d54011805d0252349429784d89eab484c7aa920300c614bc75152138a5a3d528efd1df08161044832520f8822326a7aad203241e018c0308f55040e3db2908c51d0d11483e901813d0045482e2988688a41304a467c520782e20304047520380ba018c9018d87240e1e8c6c4520780ba018c011805f19f204a42968d1ea4070174031805f19f2008c29781291a3d480632484dea3b30ff48ec51dfa40e4132781c3fd19c937a69008ea09ac3447c68bc34502c11f9e3b2871305a51e96317867689b3018c02e8d5b09b1008e3f38f030f4a345c8ef83f107fe0fe420180231ac2018c34483751bd1008e011852720b5477e78187a51a2e100c20280611fc207fc80c4fd7a352159a6b0d1df193d356e201840507fe41aa68bcf030f4a018c7518f030f4a018c0308d171fae081c8334d179e061e940318de90f4a10642938063195201847ec81ff2022403a3d2cf0300c601743d290b51b16018c02e84d9a16a366c031805d216a0fec6cc40238046004c26c851b07a11e96781805f00ba14bc3d28cf31ada04d468d47a59e061e94031805d1a2e480c6c44d1780c6017468b8d7b081a362a68bc05d07ea10046c147a58fce0fc48ef8f030a5e356c68b8527004242bc3d24d5b80c6017484683751ac2356c2008d5e9a2f017402f920919d634d409a8d16a413018402f805d03ea352468c813519d948163008692a3bf008c00986550ca60f52781c52b0fce3c0c8ef920924160fcc902520d803e004c906520580ba48146c1520d8caa0452905c7e71e06477c904805d1b31482602e83fd07ee48146bf51df9e061f9c031805d1b0e477c20492051af5471e33691c6a3bf3c0c02e80631b153c0e031805f23be102c1fc852b1e0614b40988f68a3bf1f9c29591df09ae018c904904d080a4172904c06307fe481e20b9050a40b135c8ef52039b020fdc6cd4ea39d46105420b90669d47418c20c90648fcf1f9c0318ea31d42018c02e920199ba105c7524ea38fce01740318cdd1d4a10642958ea28fcf1f9c1ff840508063abc2958eac8fcf01743f3840119c91f9e02e8ce30a561f9c67051ff8cee1a643de46a18d4219da8fec01f00261a241a4810ea3b30fdc6bf51d58a8615b278cd1d91a95168e88a82d28b3f168c321859e9bd337a420c8403205937a681584052075375e6eb8f1902de37a26ebc17102d6375a682c6370c62139a65dc66b23a932e665c8cbb02de341265cc17102d632e28fdc1cd0acd1f9e031805d19ca0ff466e44cb8cc612cc3f384caa3f31a4418351f780c6017c02e8d0107fa33e28fac06300ba349c1fe8d1ea3e714f42af51f1868e0abc1c251e180be01748f051ef8cd20c7c33d4ec180c2017c09c814b1d813f767ee82caa3db07d40fc8d5ea3d706d472f51e980c2017c02e91e919da)) (q (ReplayFast.packedGroup 6 0x2a8c5f38bdf039a4f52010c34503460d6c1c0934702ae4c8c2658695232e0cdc1448241004200bc811935927fe43c499793f915e6114c5008477039a0e84990532f94ca4cbc55753ff95724fe4589502394662bfc55182b9039a408a9acc4b509662ff20afc15f03460d1475b835707020a2412093590032045411553fda32e068c1a2835b066e0e0415582410042435a9fdc11f1de94fe629f8558a7ef19bc2ce53f58d2a2fca9f6c3a927d9132e265864127e714749f8c3450d114f8e1a293b58a3a46b2715c1071c55161e2f68586a763294c0e68acca6434ed426c485b8966198c08f932f09d2055c3b481870eba216a8fac66725cd46fe29f81cd05724ec27d8c50b237d132e0af8345264214740d1934706b64c8c1c083370512090400c8021005e13049f184cb1f6204540c644cb82ae068c05d8453013611dc8fa83a10202132c9f285110eea1d7c26c8be1265e2c02265cbe917fe132c58a53efa26a1e9a9f6c3a716f54fae263937fa6fe1d6a463c3a70b8a231a9f3c3a927cd4f8e328866527c54fa60d08538a7cf0e9c5b853e5896a12dc5f053e38bba1a4a9a2c365268a0cda23bc51d27c211dc04d80baa7c3128c05d4ef19de241da9efc319062a297a0ecc1b103b14f7631b933aa76f4edc16553dba1ae0e129ecc5d327af3bc428953d5896e3f729e9c32106f906d60da85608ab319742ac53d1876a137a9e7c6370a214f3621f850ea0470894199837f07020c2414e902305954f2e2d491351cbd204e2fe88128ab30ae418786990f6a15643de82cb0aba19da7eec2b9061e3f72997c663265d4f268a184cca78f4dfc384532f823e4cba9e2c5ff21ae4f0e0cf80baa7830ea41d38b78a77f0ae418692eea4634a8c91853bd834e0b329ddc4b7265d4ee687f878909de1d8c26c53b7a3523d8a997d32f0a214ed69518f628d4b1a943c05331859a4cc427453b380d2088a0afc3450056057a9d8c6990f0238b29d7c11f09f20f7478244cb823e132a9d6c2b9061a041c16653ab8572198c3bf474d82ae061a008c01109121d3422347b9809e1ee29d4c52323594e9e15b8338a74b14fc2ea53a3839a096471687050f154e860e687e0a73f0c4452b539da22a1b0a9cdc5410cc217b49ccc1e30b114cbe99784e8a72f3bc42e95395805e13029c9c4cd254637f222fc44508bd4bf60e692f4a1e311141d484d921e21d840ab879b25fa0cf29c8cf7d07dd4e3e1d484d92546159a30fc2a30c3d4e360c3818900920452937c10724dd4e2e14c8002a71315ac02981d4a70f197c25987b4a70b0f7483352558a8649529c1c66b0d254e0621f83a108e94dfe8778510a6170ae40e3930aa6fb213c2b5537ba17e4de61748336a5df041c977534786b64d1a9bbc3a321894dd60d89348a6e7150c2b7537185120e029b7c1870316034c053536d896a41da9b5c019005e0f42771c6530a863b8a9b4c5b70b9a2e0a57dc65d0cb22bea9b3c2a304a54d962db8a849047008c4115363858a0cda9b0c4a508f54c86041802726414d7e092822ca6bb15042f685d4a6b7197432d8a5aa6b30cdc1c0828926af035415a53558b9216dc562535386720cec04282c4a6a3020c042833a82bf057c9905323868a4b5c0af8345024a4c8a162c2c5058e00c29a7c0830102062a9a3c33b067202143239346a69b0d6c1bf534b88a611f29a4c28904814d1e1ad90df06764d1614a8692a6470afc1b1866d26460c1a2eec3370bba193a9a1c64d0c8a0d8c18053418ca61a2299fc2b70595067e0cf8380a67b13bc270533b838e0b2a99cc1e7266f0f9c2d053358ca64472999d0a703a94bc675b835725e14cc688a8768a65f1dac3ba532da65a16ec2e38ba2a65b30a42e08bae836b18c40da529fa53e1142995d1a91cbd4ca604590dca64f0a2c3125325805a006c0875323a17e0cda990c33d06720a4c120504d8caa147c729440188261034200904ca63f192c19b50dd8572040c18690dd02e94c769798f62a637014c02784dea483490410f5319857e0cfa705c3a71c1646e68dc8788a62f12d498ac4b317fd439633090e4a237148c88d53138efa1d0a988c1eb0b494c3e1d483a716ed4c3608384c8a6170c2c165530980a60f52983c3a912714c16250844ea60700ac120530181a6028a97fc63b0c7a166a97ec2250fa1452e8a584cea5934b243c452fb83860e8493752f989de43fa97bc2b90cc21a6241cc5710ada0f2c41c489f8046227a97ac2b905954bce8d482d2a5e342fc92752efa2964932976c6750ac1127624e8622a5d717ac31152e986124402973c50b21d54b96184867aa5c70ae418782caa0630e7481852e1a3aa167c3149229224d4b7e1a091aca5bb022c23152db894e188a96cc34125af0afc1ab8338a5ab008c3f152d380960292968c2df034e3cca967c26904da012c05280d70c554b3631b84cca597123431152c98ec6133a963c1cb1cbd49ee084927aa58b0ea486152c3872e1142960c16121614a6e94d82469a430d1c69047718ee21eda95fc39d08a54af633385a4a577457c16682b915a94ae62dd85bd17614ade1a391aca56b03bc08752b3a1ea0cba958c15b12794abe016801b02294ab600d81da893f127c05d52ab873e114a954c0e103114a9e1548626a54b443c36552a38ec61e2294cc29525314a8633585a4a53f0e7c94ec3910ad5) (q (ReplayFast.packedGroup 6 0x8941344b07855e1892578c34319892b5e900856e930b343c11c931e90d30f046ca458da60a1632432c51b1f611db62ef929884ef064c13b467d8cce495220dc2ad054e02ea08ec11d068219f420d8b25023a21a4432869516460d6c86c411d8cfa0474588841b164a2b5c3b68afd0a3214e458384ef0a0a12dc5748af10eea12dc32d851102ae056c4c28349030e040453183190d2a457c591871328f250ca578c86910ca1dac34a911316462c742fe87f28edb2c4458384b30eda4934531476d88362c9456b867d10d221943ad90ef0a22055c0ad898506921db41c090d728cd1db633e83490a3a062420d8b25023a21a4432869128be035434a86291645106e20d876d0a0e2bf4583867d16222bc456b92e92396298a578c4b306823bd41ad830914c6493408393a690cf17f4314476d823a19f443488650a721a1c28c851d16222bf44c28b07017612dc27a810509921d6c877851102ae056c56b835b07020ab49a3441b823a19f420d8691051e1db4431c5390d0e0e023b6c41b0c0a2c745838b11096e0474277850b0a0e2ba457e946b0ed2444a20dc0b510d22194a2f9102823b106c332811d15e2126c5748b0709f2128c434886528be1a4c29580bb0c0a2c741f6807307ba01a46c4441b823a2bc42509468823b21a4432811d095a129c8da841a823b0474591876d16462c1c22a848d15d212bc27c8695016a2c9430388630a0e2bf41d193770ec21d242e580690839218e5918695208a2c923b6d2512699106e08e852b15d219f458384f90d662c94a3c865b091a049c4318dc7163a0fb458883dd096e3dac78284e702621db43a4841a90c712b4434886528bd1ace332852b21d50476434886528d2440c08e84a928bd0476093852b160e115433e8ae909f204742b98b0715d212bc1f683dd01ba3dac6c481311e090476332852b024e11542278b1110d221948818731160e219c43192e715d212bc05e80dd00d243f46ce8d5f1b22047413d84410d661aeaa3ec66b0c0a1a4aa3dc4b702b61442a3cc86910ca16d458e94779026371aa37c10922bd4e9e3ad876521de1c4c288915f059a055c9d38ad6a8d71d743b9946b1622136428783a1074610fc23a8af0a8d7146c26383a315e119f6a378b23269a2c44296946b033621a4432867d061206940d1837106ee02ec4c28a63020651cc56b9475a232436c8af54738d260a549a2833b28e303ec0b0546fa8d621a4432946f0d2606948da546f90d22194a36c1a528bd51ae3328b25034a21a4432852f0d1602ec34a8b23055618a2a34cb2528cf1a545915105896a0414264910522315196a2f94638d260dfc1be9461851e3e62a2fc361017551760d28380a69b1a545924ef586824d326b6c1431d2235b40958ef4a8b7178c83985a4a8b350bc15a54578102021c23e54558c8a191c07f545381a2029aa28c547077215aaa27c2270d9500060618000a837506c2b8544d827a04a4678544b89f6140c45254498b2a193aa23c349034608aaa22c66f0b41510e0c6818901de3d3aa20c2c3223d50fe2a4856ca87b3eac6cd81f91fc150ee178864ea3c7089c1294d1b9cae346c8f18cd6a873089ca0694379d721752a1ac71328671f2433b4fe5877212f426f4f878bee178a703c083010a0cf2700c069101137ce6f98fe51c0e093c7c74df39be6092c1288e009be737cc1268f86a8630a24121542f85120a3c2f1542d851208faa15c227065550a602387aa8d5b00f43565389836209120d9c64b03664e228fbc31714cd33fe96c8320828747dc0a1812d19fd509e1c9864ea84b089c942542380a615aaa10c64b0ad93b2e7658e6319c604c471b541f855e09c2765cd2519fe04f47654d25825204ac692541d864247c2a0dc3d10a8e15b2a0cc2af04d20e04a0bc293048d505681989f2a8270e742265411852e07b298ad3e5262a2fa28e1c66f203e193a6accd591a5e470c7bc540f838e087aa06c1c722b140f6181903781f2193a819ca79044e2b2a6b3c3fd082e359a815c5e70bf608fa80fc2c1203d3566a068d58a03f0b0c0184f3d853207b234ed03720663f1480f902b1ada40f479e82850b0a065c34e540d841607d469f540b9ade3ffc0ff8fc69ab33ecc8e18d58a8130b24327540780a204527c2cf850436085c1028d3ca80b19a4a0140f181e203cc327540385860bfa99ad3351f66081c6ac53fd834202ec04c8f0ea66b080410c8d3ea53b4cd42a282390bce4a74226532186b202ea265c34b01320ab4136415f8a024ff2010c02109de14740d193210a7212840af84caa8030a2415a44cb804213bc87f84caa7ff2abc27b8a8897bb14045ee53fd89f62f5a997d32f09fe13d45ca53f597ee13d460953f18b1a11ea9eac50109f628a25eec4fb17b94d669ac84fd09e62e429accb8509ee2f72997cbe109f22e22991ca3509ea28fa934cfd70595008628e926900414c8628e92698caa4fc2878c5a90b762b12873c3370d2608942f593a495931a5456450238c8a136a60fca4d039a2b1a500c53f0ba522d62d58c328483008c45a40218482057c01044cb868a068c1ad92688043008426581a30a3a0d149fa8695181e307c42d8b228043090401044778f7e19da120c51d068a4ff4320868882bf0afc0af402189961a5429f8345268e18bc991815700420adc120935921ce4ffa120ca3315fe) (ReplayFast.packedGroup 6 0x19541a58dea9ca3072c18582b90fc1393e2d28e4f05e6193a727c29700050c0e181903d024939261ad837c9b8717ac6e14de78372379a723d0730b3938f6300859a9bcf0a5c17981ea9bc70a5c17480029bab1804923467d8cfa440a6e8c51f078e136a6c4c66b0c0216726bbc1e3057a0b7a2c3c5b10b0d35d66ba8f191a6d35d66ba81ff03f23e426bacf8104163ee26b9c3d70a0a0f4a239c1af08e527362dd89cc9ad31cc48814d658a3a05826afc68704d9010602094528d4b12d429f83a90abe11143524d5180a2136a689d0c30966438a688c4b705c1342e11c833b1a1351c419b4cdf8a963e1a24accdf092a05bc7894cf58a42137a673c5f705f9337e0b8849499bb303427a8bf099930a5412341fd999233740fe8fff03ea3f1a66eccdd041a07ec7d94cdd9f1608047bc4cc99992085c10882051eed33260fe81f704123ee20fecf911f0207f47cb49ff8a3e13823efc3a50abd1f5e28390ea8fab1f540b7816b1bcd1f566ea81711e2d1b863708db48dbb1b746d4476f803601ba396cdbb1c9e05b473146e59c8e05b472d46e19cba05b472446dd9c7a05b472844959bc605ac6e84119826604620cec1c703922b020aec15d14be071c4ff415d839607244ef41338b6e170c2e48c248233046461685b3184d04662d685bf186503062e28c2c80771f7c05d40358a32195486685190caa42bca42803509ae125401d86dd19b900ee0998119092a14640cd803509ae14e4396948502ba00ec06081c712cd0576a42872d006a135c0cd85190a721254099803b0182093c071892302ba04c409a94011aad05760ae940119dd05760a582131e19030606087d50fae023439886ab0dc206740c9819119ea052c77d4133892a00d426b94850266057436e8cdd0416083468046dd999200d20aec0c1290a00d426b849500a21cb40c8819d0dba1aa48d3876f19b90466a42803509ae125428c872d0caa0fc408c91b10dc904ce099814b02623bb2099cce719e1046602880c10d1240447818341021e046401580e71a26063c0ce86dd0d920574034942d02660c9c6b28cf5027635da099cd51026633ba372ccdf0dc933ae077816099bb33740a58ed299bf01440608e530232043c689818f033a1b7435491a719bd1b96372813119cf04d46af4cdf80d245bc66ecd35026a33aa664c0510edf45bc08742ef83e207b417781b88dcb3bb467884031dd11b8e28c865521991b7e1a493b48d2f03c408744958f8600d209fc1bd047d00d6a42819b0a3200d40a0813f0a72524c765413f806a04fc06094850e5a00e409486df00f219542958621092a4324093812525b200ac34b818f033a1b7437186a90e56023c046845504923d1c3728d6b08b235a2372c2d505d60bb43b786e51ae91dbe22c8d730dcb44841a98273050608fc69d46979a1a3424688805b09060bac1768d0b1a0e064c1418696892b04fc0608089033633f467c8d1b09061b940c9818f19ea339c1b4836f01060394a26876f19f6116490386af0eb2124424a80230c2a3fcc681476fa0f23d1a372c0390182067436e86a9011e115422c8f4719f51b7e09e8034888713dc32d85cd063219dc88b933a806b066ca42872d0a32525c29c85050a0e00d4034844289d33ab41ff8ea488871464a42872d0336525c29c85050a0e00d43108d88806b066c29c862109de0224a2380c11336269c01a8ce119ba120c2218cc9032206743728759092e172467244438c42337424180c12192332c0c7819d0dca1d64248845508b23d1c66f40358cb6030401a813102924eec0ce86df0dba1cfc354808f133a12dc27487690ede1dcc3e3906d0cee116422084430b6e0f8475053bb8cb6063c9dd899ca92f5214a4b81310a56524c0a58e36a92f14aca499496a93304c471c549799c6525609a8cc8a927146429584dd097e0492a48c1bd21213c0e1b586889ba70a0c358472d8a321cb426b805102d2521432a8e53023205b40b4810f01da344e6e98d129d7b0e3424383e09ba7052c09a8ce69a27344c0988ebc8e5b1cb46e9852b245d390632e865b15c1374ea42817102da05a4268906f1996052c7274d8999ba3c0c670472da90a05c40cd85190a72135c283862102da195472986891b12332c0a4872c9b1305a40b1472d82e205b4060808900f2066c7248e4d1c86016c241837506d239046e9827903261adc3968d8906a5523e15e832ca91b466475b8320a91700b40b051e7827e479a712ce250262332a8f3c19b1cae479c68d548583361464023948501ba14e428287aaa91300bc01682c90729521e09481331b5d52160cd851929053e367c68f2aa907011c891806f085e14e2117c0dd045d5206022856b03b551fe0db829103d551e6929804528d702d484c546980860452a33c39707dd50ce1fd8490a7ab0a640f851d7820e475a9dec1091e6506d631681b4a74f0ae418792eea69b1204249532383ce075298fd3d5264543d687a8510a60b020c21851518906138c8a8529981b214e292ac487071a0f7a121c41f236106fe121823f037e17821b6c36d0d1145761c483f5098a0eaa86cc5450bc541162fc86249f6317e42f147478eba1d1a769c1311da53dae0e593b69e0b072c9314d9d8a96343a6c8c15722b9362616a8320998b04ac0948d2696470aec34c4b1d85724ef41714b118f061e5c72f93a50386))))) (q (q (q (ReplayFast.packedGroup 6 0x1bae3b588c10dd624aa460c6950039219e00e85c31181204600a802703b5201e282922e8ed71ca400e876b0b9a00742e188a88ed71ca4403876b094e219a403c015004a068c08791370e521fbc00e808106f6170c41b87f11182204418d8103011636ba3b5ceb500391ca632985290a5e463c31546eb8b860072373c01d0b923612316c445272e143a276c08701020ef423c4229882e104474e414f840e086473840e9802a02c40378081010a09ac0748e01007608a2074c085010209ac0418ccb199a1ca43758cb48077093c1268e66803b03a4014801d07ce47d41f7401d803a32f407480290bfa188c25383e6803b32f42b980e907b6021c04280831296007475b91971136200c4038947248e0d7c01d8cbf0bd6165c48f8909119e527c0ad8d11096e3cbc7a08f2b1e321dd4373862d0ed613b201dc0e9010e020428d847d213e107c65f401d997a201c07480b7003a02c40148025128e0f9c4848123232e200c48f8cc1069a350c01d949f029d33068cb8803096e21d4660835b1136056ca47949f1891053e43a80870106226c0a7815b1f1a3aea660c0b7003a02c40418d430076226c0a7815b1e6a08147944cbf8b9622e265ec0e900520fba65bc087010a44f249bc6470c96166a492c347068200ca47fc4b725ed23e620291de90c314b487f40e990c203a2456c081010a09b2430d1ef0f42053c4298680900b081c10c82131eed03a68cb80e911361e861ad8d4281d3200c074821b042621348ac870921de467c48490d5123d1cbea068c6323c509f615f8e0681d309f48f780e8867b0d2c742421d810a020c39740e984fa0874074833c8e5f0afc85840e9843a24fc0749497128e009c05b81ed04fa02c400a808501064b6489b889b103a089c84c8860867b47bc402421d84fa03a40418543245251140f0833d053a47bc96c91d5109a226c0e18317043a45848ac433d8bfa3b3ca4b808503560cf48f789471296226c40e82a3044e353a19ec081010a357c899427d81d21e8413e80e90e5e0cf2430cd530af634ea19ec0b701620054042802701060ad46c6868106d60cf40ea94208e5f1a041ad872e900b20144a546e19bae1b8213ec27d10c20d6c340486181d21e8605b802703d619ac8e04729810202146608729197a092c6614729849a093c696427d810202146a18033068e09b2114c081010a36ac6d3824b1b5903a676780e8835702140418363263103a60748d2b1a1a09f42bb857b05aa02dc0408015010a009c04181ed03b634a469d8d07197e35340d5824f0d2235048908729045109f63368925127e171497388ac81d7474469440e99a56343405b802703e6021c04280e901d634ec6a2913f1a9a121c1c68577050217d449289370f42387c39f893b0b7a0f82075c087004a02142bd892510c203ac09185c5023e33bc67d8d0304fa121c1c685d10bea4c4c76840eb8af623fa074c0eb0af6249447f857b10c2021c04080250246171408f8cb719f6121c1c683e10e7e1d5c2df8201127633c480080e919fa031422c849281d702dc01381f3004a03ac43088ff0246047c67640eb816e009c0f980eb202633b2075c0b7004e07cc0438d45090e020465f80831a0e021469d805b01d61a446a088f909c63524295852d1a8e3464062816d1bf123e60428d3b0106341c6a0832704fe06540438d4511f20fc492a83510e8123e645285ab11f144fe69d85d11a9938f639f83e09b1b51346a1c085010635c2695cd431b8e3634695472f810a020c3974d8d810a020c880831f029e35c61a0833a9a5734ac4984d439ae244044988d2b0b8a350c45c4d859032250c11388949ae302dc013913f0d22167a695c5bf129533066608d2b04a2353a698c66b0a9638f2686c087010a36146a98d31243e3434343880726a6251c2e886911b1934360418d0d010a354c623866b29421a446b883271ca6226a9a9c0831a1a02146a9801d005200546b89353064e226aa50c0851aa6021c6c28d8d0b3617442a58946a93f021c040891f088a233c24d909ea43f199c33d91ef0cce02dc0428027010607ac2d0864b243e053a6a1c029002a129c3f7843b1ae610da698c0b7002a009c0f68d4303f6076c69842c9805e00b4164549d8a420d249a052018a3e0f1c9008910a76b0d2c9da549b805a08e491d5497810a021c0495277879a49daa42c26f01aa0292a38c54903a224429ecc65327b150066279401195d23d647a8aa4a8a70364504516587fe102c8b24c7987fe31e2a26d137006545968b28ca8a8030ffc6544abda1e22af42d78abe91eb0ea454b446588ca23d42b353d984ca075a3c9c63505951c2e38587168d471a8c3c953c38ca601140ed81b103ae1a1478f8ff704d94eee0d18186a76b106c9e1539981ae12ba9a7c53d226b44d42af51659942014c8b2473b970e1a545c447358e761cd2925c53d25ed471629e91c4a34f04244d351658ca619548b2515d9376041c4bc503d82021a0c34286552079445e255862aa1c7041c563503da69e20aa7dcc03f22b93e2e33783069f0f3c64222907b0c66492a78cc44527b13c5e15d8f13844e0cba781c54b0bc53beea3092469ddb19849cc4d698c4635a43124ee9a7aa490c3124ed39f8e3bdc16e90209d434584a07478d866a41bc2ee4589857219840f1830b267616243c687089cc7152c30085e29cbb) (ReplayFast.packedGroup 6 0x36940368cb49a83146426f4d3d843232d2697c25d0569282616a81ea8efb426465a421b85d2086c6d7474381b60a2c6de801d00c202ea307c06105ee193c1ca80f920e21302108c38d07c101b60368db50d7e36f400e805d2346369c10687431b5a36e4145843080db36f403691a31b4e08341bd8dac80db01b435f860f1b7a007406c805d1b5e084410b8da71b5a01147fc91271412166418083e5203d01b635f8dbd00da468c1768da7042236ba3b7d1951b590fa6213876f07d11afe6d48dbd03f70a940fd8dac8c1f426c14b805d01b2005405d45f3810a4962006c573052236ac1458dad053236fc02b82731fa21df42f9860f1b7900261488dab00fa0a2c6d682991b7e015c13980cf090a185478840078332015c16e80070d6a1af48aa800d03c9001e003800923b906b6139828b051a36a46d881ad05ba079435f90e09a5b18549454d2b8322064c6d082f91b6134a66de80b5016234a465a8cff199d34a61098dbc9a3703dc81b4d1985aa0be48708da09a1b32d4683c2191b79340e06d8dad1b7a080410b820d1b5236bc8a08da699ff017406d80ba99fb0ba417c94871b4108ae949822b068a059a67dc19304f21ac2678c07d04fe1ad2383c483090212146da8db71b7e021ca3394610e0e36b2677c3951de533561748dae99a7033c1f9875711be186c6de4cd19b4e333e1068dac9997036c6d6820d1b791d0e109820d196a36b43a1805d003a51823a1cdbf001636b48d08da704220dec6d747078b2e36a4152c2011b7901c607c91c28017120c02d83fd0432085c100820d196a36bc6d48da7234645046d28db1032601c4768800b211d01c6383820d1b4e086465a82171b5e468c6d282011b5245046d881930c2a033c13d82a50492120c02d87430e7e1df435a807100fa173c85f8daa8e0f0ff430a80cf0906402c3834cc38d2236fa660cdbd03f707ec8d08da6892b125479b4cbf8432082c7d54cbd827205140a58e2688d711ac8084cb999722554083894c9973040c08289e6995712dc3164c879ebe3a72641cc831d4e116c6dc4c8388ba115c6db49738ca6252e0d781da892f120c1fd84969277006c1f5444988ae237c2e887550e961122491c051022d237e22b934c91930204408826e918323042bc857b195523066438577190521be25083ce83f321bc7cb8fc703f235ba437c86f040e07ec697486f9ef2084c69f420f841e3e0410d8d28841f083c1088d4a90cf26d40838972906f3e1499a940a900b06cc0eb47cd896a1f34287414f99aa053c67281ff1cf1059607d8164829f053c1008cd081d735d441b880501d520ee0a28cb8906f35d4106821303f634f2415c15b21ed209e1a48112825b395c68d91e7199a04b4674482187fe0fcc6c148198812418a3f5c0db00e51f6e02880ed02291e862a088208ed7056c867472d8a7e03a632e8fdc815f12cc27984c8803b007407480af197906ae40c8d8503562322276c4b5020a1322057c4ed015e0d2474240af8e5a1fbc07484ed003a009400a8085021e20dc05785a919be20ea396c7ef01d213b40128015292e043c05741ab810e02040428083011637fc6e7844502b6223a057c8330fb6209c41f8445015d03a6276801501621dac04181ab004a1e840b4810f0fd60204081872d0a0a01bc00e831b024a346c28c8de10caa009c89b81d5202203a23f5c4ed003a13bc28c8923289502be0438081010602bc3f58f1b02e23762412c081010641223d0c76b09da007404080830f4220940c289350b9a1f92412c76b09da020401280150106412408747a18ed613b4040808320921e823fac50512451e863fa801c8ed713b400e8081004a00540418115030a1dac3d087f58b861fc23d0c01d0ce6020c2768081002a009408a818510561cb43b581ab09da005401281150102020c0c2882b0fd6007433880290fde35cc28684a70f423d7c43347a18102020c7308e4d02da36e23b5c4ed0102020c00a8025022a0614415801d0ce20c6c3fa876b07e216d43d0850d0e591fd6339801c8ed700742db876a8fd7021c0408083015e392a3b5c4ed0102020c00a8025022a061441581ab003a02c418c90990f420204041872d0ed6237c4508d95085610842fe92e08ed7007418c8081002a009c041876b0dba44dc0fd820703aa333a3b5c0b7004e1dac0f647a18fea1fac3b5cd9525f647520d5c01d0d2a06aa375c3c11c1e46ca373c51f078e515a0d5c01d0ce613b40d58081010604040c2894a8357007427686e70102020c0d587110dae1e8444a9049123602c40408025002a020c08787fd0e5a056c88c8505024a01bc71241ab863606aa373c31b11d21404083891b096a13243b287130357457c7998895035621ba276c01d0ed61b9c41288c106361bac27688b30b6a140c49d854323aa15ac0e183a1078e49bc47447e7896a041c3f344ed893613b2412c01d108e16ec2e385af106e209494a883a8dcf1dac00e86e7197b172442346e7803a068c3758cbd06361b9a65ec015004a043c3b5801d105624d44a585c702061f924a5c1030ff924d628c850512691b9ea4b8015004a068c087876b003a19c40588085010642644a58cff06ee0dec45686e71cf60864669494b8162005484c80250346043c66b894b06e60864741494b810e3a3c0428e7d0106390c6a18e8d064e221443d8445111d)) (q (ReplayFast.packedGroup 6 0x9fc6d0821b015a03ec6df8585000e36c41468d4c815b003c0068da9001236d413f8da101ce02b46a78d471b7236b46a9828f051204846df8dab0d8216146af40fb801e00346d4827f1b42086c073829b052a36c46d5819905ba4632007c0091b6a09fc6d084e31b7607940048db504fe36842718dbb042a09fc6d0800d1b52003c16d8daf01f636c41528d0281f709fc6d0800d1b520b74007c00f00af0034694400f801e36b405a800d1b52005c1a8400f801a36a40048db504fe368402b821b051e0a246df8dab0b0a01f48978f2c801b003c07d828b1b5a351c13f8da1052e36c40cc800c81f7003c1488dab00fa086c1458dad1a8e09fc6d08057052e36c40cc86b90e56039c0158de10332047c1a9400f801e368c07e80fb04fe368410d80e70056314469e8283035a36fc6fc81a903e60b5435e81991ae506b614181ad001236d413f8da101ce00ac13b8cb507fe38042b983e30e8242a40f582d51e4a36c409b8cd4850706b40048db504fe36842718dbb050636fc13b8cb502620d52141c00f1b4603f407d802b18a237fa13bc0091b6a36f43a1800b1b5908560c88354835b09fc6d0801f004a36e42188da5017603740988cb4835300b403e807f1b5636dc2ef8452801f06a40078dbf04fe368400f8025051e389a0d4c27f1b4208546d481a905ba06b20d4cdad035206b66d8800f198506a60d48d47042a36a413f8da1032a01ec02b821b035a1ae43958352835b00246da801f004a120c05d8db901ba0bea0d4cd47001e36fc10a8da904fe36840048db5005a0a6c14a8db11b560b7413b84871b6e180c229400f842a36a46a681a9001236d410a8da90b0a09fc6d08289051a36ac6d881ad05ba138c0078dbb03cb353c2958db8835334f410a8da91a9a09fc6d082151b52003c16d8daf05ba0dbc6d8400f801236d4245827f1b42065410d807b00ae1aec3a286b90d3608546d4858503ca0a9400781a91b5a0f846d383f100d23fdc65a4215805608541418d47243236b2141c215050600ac1748291052e0a2c6d58db11b5a1df413b42e9842a3802141c0091b6a007c012848b090636fc6dc8299233a02ec06e8d07196908560158283052e0e346d681eb05d236bc13f8da1042a521c6a2438d8056432c03d827f1b42065410d8283052e34f402b80091b6a0e346dc84830d6e42a468c8cfd09c636942968dba871b055c004827f003e009407190a30e0d0a0e1418dbc84ef00246da827f1b4201ec0ca80e704361af42718dbb00ae0c9c13b83558a5a3692141cdb102ae00246da827f003e0094383829906aa120c14180ba86ab09fc00481570e0e0a6469e85731b42065403d8db500ae086c00f80250d721aec3958745141202ec14183fd07c20e346db912106aa36ac19185df24d91c1ea2a89370b36192407f442781f603f42cc4009884e36a413f8da10e0e0b746d882db1b5e0024681c36f1b59002600482fa884f002465a870705aa00ac8658d06801340542b9870705aa09fc6d0802b00da36940c88d031b620b746d48e3d03d6109c0048db89a07007c0128d031b7a02ec14682971b5a390e1008da89c7b005c3d54e0fa32a36a26a9c27f1b42007c012873101c636c48ca82dd1b511c1e01683e704fe368400f8d53196a3d6c09884251b4a36e46de87071c1e08646d64d5380da10a46a98da49c1f09fc6d08057043600b471e828b051a0a246d48db11b56066403e8e0f0d6a353c6dc83e7084a109c7ad8cb49c7b09fc6d0801f004a389e05d8cff01be32d4712c1311b4928260158a089c1f45548b58f2c9bc31af43bec2d503dd0d460ff877c84ff09fc1a88dbf053236a41478d4d854a36b21a8c27f06a236b41458da91982353465a435181f203dc0168c51054a36a41a88db50b320fba1a8c0f51b4609fc1528da9052e36c41488dab064e37846a3807b0436383c65a805509160d4435b4e0f84fe02d47ae4de184fe03d46d1801f004a063c0cb8da51b6201b492f8297196a36b40ff8da884ff09fc694cda9004a36f42c8c201040e36b467f8cb485f707fc65a427f81ea368c03d80f901ee086c6288d2905aa0bec17c864f1b62065c2c88db500b638046fc854b1b7e09fc936848b1b5634f435c872b224134f600f8025017a02ea2c8cd2901ee03e462882fb0c9e00ac2c881ec8b3316442cc864e850736e407180dd1a7a36b210dcde11b7e086c300828304e6380601581ec9bc30a1c6d88273050600ac0f5802504f636b400f925f1aea0a0c17c82e9025934a601581ea84370a0c139802b03d60a0c10d8dbf050236ac936828706c636c2162c1212156495213fc2c301ea0be4142421b850609cc00f8025005602ec16282471b5609d413f8dad1b6233fc65a8d291b7a369c10d9126858b0094139801f050600b400b802b18a20b146f08dff83da37e62c794489bc300b4012801f002e0b1414180fd0d220a168c190bf067d0a0e6d482831b620a146614d079a0e36b26eccdb31b6a0e24241805b010e0fc46a78dd91b7e37846d28df900ba036c67f919523320a346d48dab1b6216140c98e3d19e137e624684369bc31234036852d08693766246828f19fe10da6ebc2c301f250ea6e7c4810921361606e80729aeb09cc13d8cff1b5935ce3488db09abf1a6c7964d53826a36ea6a7c0c9019a35126a6c2071b79351e06580c71a8b) (q (ReplayFast.packedGroup 6 0xa5c0f84a638a7a16a42798a629a27447c9c64acb8cc235da564c1ed1ff250fa561c2b3222d2ab62fe92469543199c6ad91c123aa2a1e14c925294c7351486149758e02096a41ec43d230210ea0e0c1e703811c1e41e8acb1a9a2a1c3838ac914c51c1e5568d1307e2354c4ba883d15961fb408f8aa10a32141c56190fd0e0e50a42704a87a5ce2a1a6a9c83d0dbe2b2a6a6c83d0cca2b2a561ca8715862ab468983ed275d351e15e910a9a7b141c26e4d13824e2b2641e91ef15952ade28e83491cd20ba2549c51d21d11d3625a910d0a2204043a64a758a86244241ec83d159127be27d93fa907f195470e483d907e351c41e84a1152627bc55084a7150e0e8c6a68d3d15962ab432d8d1307ba51dc56149ef9a9a351c2508a930a56149c32a8d5312ea357c4f79237011638741a08ab712ea29d40b1815b1bb9357e32a90ae9aa719546a38d4f8a4e43326a6cd47094e2a1c69e8acb09ee2ab26a3c83d107e435c3154d45a15a1d8269ec83d107e51dc55690ff0a0e2a84259850b150e14ac2778ac322261da43ae93771526188c292852b107a20fc31591b501aa4fc2697c5b903c63f62695d0d70d2246d40d2838285bb0d1c16e4d298212133a68cc10902e501361e783d5009a427a68bc56123523352686c1c703922afa683c60105f9340e1de856a99fb140c27d850116f933be8b7923499af16cc9cd4cd585760b423d3d2f30f4d334e0e592f3103d33460e585ad26560b4a667cf531dae04c469f4ccb852e07ca661c4451de2174a660c53d086132d60dc8f3c98a30d6ca314a098682392249dc2bd0f61231624184928f2707343c191150f2615820fcd0d7035907de0fc81f6916b4f045c383a51771219e1d4876e90bf192c16182c126f91df629e865f0c711dbe15d92688edb0ef42b847458b5247aa3a1d4610d251d067be83e68e572a0c53d83a914f91c1e8fa8e328d83219c0828103153d1afe06980a88d7b114c23c46bb8bf2491a0c5c04f0096062a35cc22726b91a8e1d493928d3708e4a4d929d2581083e6bb86a31dd9081602480a48407040c1868151273a3cca0fcc1f9040a083a006c00d245a080c2e085b51849080e916869b185907de0fc820f040607dc69b46b78c7642ba34dc557245a22d22fdc02f047e091414a921c87c7072c1f182d28b231e0c88a8e0d0ac1158e1c38676895f0ea47b544978bf21a4a245d2d91d6e0d5c07a8ffd060d121e157862a889317ec05d44318752157a1f4c22506550e1e1c3865b0cba195c349835f16050f8e8d4856287c340847f583271e7d0e1e1c385fd0c5d0e7613582710d0e0d0c3b6847a87370e442294397a17e3e2a1c6cd17066d0e1e32d865917f50d561aa8105020e25da1aac9b902062a8a125c24b1362040c54d424b820a041c4b741a9835238246fa824b1c050d4e4ee810315990d4624d909485f70afca20413b9ada04ec17d8e2f028a33ca17dc139025e335a174c34911890b76157837c854b018403642918576073478b822724ae05bc168428382124724267427f877627fa13bc64310bd08ae27992c484370ae4977421581ae028a0a3c6551bd5050e325864305fd04ee0a1813b029a051a0fdc0d50096029c8419166835b0d241c041a983523f9c1278f90835309441268f88801b3dbc7b892231765001e0038cb5001a341a036c1af19dd00360368007196a00346d080df1c4901b603680071a1901b66d6806d1b79003e00790ae82430a24697406d803a001c65a82071c1d002e0dc81ec800f001c0d48dac800f001c005806d1b7d001e0908573035a36d40058dbf1b7a007402e800718a202d406d80dd1b5a36e424183fd03f636a42ca820d042e369c6d7804524a606bc17380311bf233bc1c3839d1b660f846db873f19a507ee6de80b5003a1642090cdbd024207ec6d441e5808e4262090c00b1b7e0a6479e8fcb0032369c665909880db36f400e805d01760a64721400b9b7a007402e8007001615cc2bc85771b5236d47fe8dab00da36e46a784850c1a07946d38045035e3f2c01880b5070e0e3c1cb81211b6636dc1f8844883cb332c6de800b0af236a400e9195199d048649d806e80db03741f4400b8d7e048419881ad1b6a122c6de800b1b72448c6d983f707120f843a280dd00b600740368da51ffa36ac14081e51a561aec6a3876e83cb36f4921923d19a104860d68db5091636f40058db9224636cc1fb838907c21cfc02d85eb003a01b46d2805d000e167c0908045035e00c42a6859b243619bc6d0912728fe44a40c88dad1b5636c46a38cf0824317ac0d6859f1b7a002c6dc80dd003a4654668400b835a36d46de800b1b5a1fac0908dbb035a36d46de800b1b5a0ff43068d4f085e36cc056873f0eae37640f24121842a0cc40d68db51b7a0ff43068d4f0916016c00e806d092e1d5c3ac873f07c6138c6d081211aea1aea10ac1ad1b6a36f40058dad01b617ac00e91950b3d079646f8db6835b36f400e805d000e06a46d68201041a36a46d38045035e00c41c7839b290106a66de801d01b646546608da8824336940c7822b1b4503ee02287aa815b120c1f98fd480af15142b7400f8a3612ba006c00702490026147919c800f009400f802d001236d4003848b090e120c6df8db71b7211349f0849b05320a3c6d48dad1b0a0bea003c057001e00346d480091b6a) (ReplayFast.packedGroup 6 0x239427987f9122e12cc27687ed0eb621ac87791c70a22056c4484509a1a23482120c21b017232ec1208509066a1a843eb85b7121d1f5e253805d00c610dc1d08cbb096e16dc46d85c3022224843ad927521de230c31185f905c224ca350c21b0172129c02e8063086e0e8465d82410a12196c19a8efd0cee1efc3c1875d0f2e430c46d88d323e6235c93a88bb0c4617ac2fc87a111c1142619a8efd094e018c02e88d111f623c432c8437074213642db86a08483129c031805d0a5a10ea053d079014d086e120821b00be017400f8013022a3bcc8f0421b8482008c18f92511146227c428821b10450906284802300c2017c02e801f0026228c3eb88ab0a0e4444428811f03c63b7467691e904823b023ebc6670fad142628490fe8483068c08740b9848202e4282883a909316b48f2483b920a23ac41d87650e26212408382cd23960ae444b91c710e120ee92688488fff0d7c18340b981722412088c4f5218502e612087ff0172068c475805f00ba007c00984f5022a3b2a05cc8eb017202cc048811125b2225c8e588488fff1b8c030805f003e004c3ff887106be19b4183810f0c9a48ba3ffc0b9016602443ff805f00ba004c08f8f03093614bc0528f1b236e20ec7654f1b803e004c08741118ffe21c447584f500be007c009811f020a044471b4f11a59a0b32784c5ed0e0d3c0e031805d08753bf628084fb11a13bce296813a9ddf129c31342d98752298a16bc2d905ae3b7a16dc2db1f993b9e08084e09da313cc8614d49841635223fac53d0b4e157a19ac5190fe90a463c0878b0e3a1c143898290827f193c19a813e98a30d041ad935118a120ae25b882a9d9f3b3c61385c517593b3e2dc85ad174d20864108d992426419249bc64b0c8e19342d0938b126d3b362f085e7052a04fa410d22b1042362a75fc663023e07841714e399bda07ba0d3c1a705c537b62a481af0ad937266e4816f02da39826e4c00702d637b24a5d32d18564ae461a48638c7e190407f4819816201ba39ec70523c5030606085c3244e17345d240c18e7a03045d9473d8b7e489a39ac08b000d1ad68ea83d48c1f2a2c34a8a888b2b0fdc40c43ada0be419c1f9906a871b34a4084812280db01b407d42f788ba00f41f98389015a1cd41d642c585f60e3488f42c397aa16fc5e5427589da056c9bf42639c5a1e1c3e287a48423141428c84e083d741c426f4071853207aa036c045213202d47e5806d035e076c2a1948080db51e40229099016a3f2c3378071003a01740d78211084601b4131894b06021a449144263a342468c21791232282218a108c2c31da106560ca82c480db0114a3c866f12e606bc02e82f700da03e478140cf868e0e02038c42f2246011477980711d5a41ac84d81411ee501c602281af03b63b3414c9253035e3cf42c785730b2a468476783f1084610bc7798f111e52120c022897300ba0ef403880851e36183c71c8f091dde3afc10880cf0e7a1aa413a8dc904c6010213ac03902de3d5a038c071008a02c484c407187663b3414c9253035e3cf42c791a11d9e108c2178ef31e223ca4022897300ba213c0388f3d0b1e15cc241805b07e23c247778ee71e3601fc10880cf04ea3afc39f86b5032e1a4477e4ecd808a06bca3c8ecd1e493b3e7a383bd1d9d3ca602290671d4a426c0a08f6c9e4b51ac0f64f119e223bcc21791a31cca04bc7ba4f1b8766020c42780fd23853c46779842f025204d47574ef3a8f23bcc07982c3035e011484c80b51f963c0e77181da9de7011484c8045035e01740588ed1909e076a766cecd1d9d0b1627182c49d9f01144a54ecda452108c6ca4ebb868e0e1275ac5410bda18b2491d235124615ba753c4ad0c4d3a7626b81129d1f154c11b85e29d1b0d0c11c826c871b0e3419f4e85a2f219da741c65522c539f61ad8e7b86820cda16dc2db1df939c673884f50a022c2a738caf709f62c02696c4851a5900ee01d800682cf059c0c24e69944a2a545ea8bc9179a07343a24e6786b606b272bd1610445392e28d84a10c5611ec06a8e4288630ea496484309c93191c325859c9c8711ec90b84749c7b12dc0ad8cc29c5f43bc6884e278b5614f43ef4e2586ce51f26e8c4bf021d36e66e88649122119ee87584ef1b7219ea70ec5ad1a2d383e8a1910c9c1b1a1c9f84e09820e36da701d43522bd38062a08eec9bff0ef402b4deb804a043a6f0c2251e0534660ad946f21b634626eec3d926f9376625a8dbfa1ea523a52aca5512f60424569400182de00026dec103020a29b26ddc1730da61b3c38690ef279e0b326dcc3091b6f47248864db5a2ba04140818aa49b6739946628ecc9b630aec3f04daf8d0e3c7ca14822f845e11fa4c9cb491326042453b4dad9fea07cc14c90d89b57133c6d4d14319a9048e8a182d081ef03dc0914da78c96191c32681bd24da33242ce4da5a6a2437a6d1c0e11fe5122e161848a90430ff44104d0b8686342a0cfc349033d204e4098dc68003065c0004d7783fe35da69ec5191a791ade28d86b683b3098c0ec4da18a3e4f426c4c54b1b111bee15786fa90b713d442d436586ca51ca409ccbb1025361690691fc9aef0a747da4d25825e34926bac347283d35ce67e932e9adb0d049a34d5f812e49f26adc38f0732137a2f8c0d30be1354e13281fa9a9b146c29c4d458a36126c1de847483e3)))) (q (q (ReplayFast.packedGroup 6 0x1d8c87f84ef258a2e2a31fc5f5075200640888157096a43fc27793ea8beb0444231858580320444192885116510c9633286510a96488477c864e8223006408886010a96447c0168117889a1782088c86b0e76006400681571046045c1d48b9d175604448f941178cf60ea40ab87f5108604463c090ef096a144200cc1112826341c0888325096200645b98b75015747bc56e884914f5006619288b5064a214408894130c7e17d408b8b7f17024adc43b8a150c063e5411f868900320d2453e80ab0b0a266208bc325022212c408b83a9112e4adc45190ff173213bc8dc87f4912f045c1928b9d256e228a08bc111064a504c2fa863f256e045c43bd103212221c60159394822f180c11f80190056045a428cb3110ee2caa192c39f06491fe644b8b368b072cac2798b2c873f34c485c8d06864b21ac192873a8653056c0458174864b0444006864909620f3c1cf882307523d0ca0983290bc20c943489042873f0444006839f09620f3c41183a91e86160c5d98bab064a196429e9043226a0d7c15e8aea8b0719ec7a187f50d2a1e245cf876302b6133444f89a702024eea1cfcb3110e22caa088c39f0222152c68390b910a104461cf866502222dc45948b6d088229ea088c39f02222cac140cb8717022e0c880830923de2b7c53e82bd1e0904461cf8583075204443fc8b9c8223160c1d4828102222e62140c5830b7e0a041cf858310ee0ea41e790ff1e8613bc0ad84d90ec21e1c3fa851d134122d629290fe90ef0ea45978b3716664ee43fa4583873e2cc4231cb970cca160a1cfc2810d060e7c335854b0c02341c34990b91c9d0e7e43582810e7600341e7882307523d0c1948b9d166e056c28e89a48653210c1d48f4310e2056c34a851d134d0a0614090b906521944226839f10a2118c5948b7916da2dcc5ba85a70a7a4adc43b8a129163439428748778d120d2453d8997039a042468b48518ca219943278601257a379c8814463889a006c017865108c62dfc59592b7142a2e043448349133202ac53e81dd0b0b022c0ad8dca88c710fc2c28b97173a2e649f387f50f121d442318089256e2864045899d034635722c2c43f0e6a16123fccbab21fe13bc26c87610f0e16b48f94735875212d487f84ef21e51616226801b005a194495b811794361a241a4899f1d46045c0558734865321ac14090b91a620a0485c88510e76161400683cf096a1fe459b8bb317562e9445a86590a7a3d0c7f8832922691fe600683cf10460ea47a1887102b621da33dc695175916162ef873b0b0a2ecc5d58ba5116a298c5c94585801a0f3c41183a919423d0c82890610cf641cc7e985851666056c44f86888cf70ea465090ae85031fe437a8281256e17d45b88b2916f22db45098b7316ea169c29e867b0e5607340838d168beb1bd495b85f5172e2dfc5ce8b9927ce04463fa87890ec604445c545f58dea17d44518b2b170e2e0c50a853d16fa12dc32f8a7d057607349f748a3875219ec5108bab21fe13bc26c87610f0e41f233dd0ff09de13643b087870fea2ccc50e8a85039a041c6d545f58cca2cc45c0858395061106083867a85031fe443586f5079e214400688230e76173c25a83a91fe23d0c82b844110e20c9c19490430d2217a4830853b0aa20a0489a83eb20a2160c2fa8ebc90e30ea459c8b3314c62cb23fcc7f910e219443329103037a180c95b823e90e321ac3fc887110a222ac00683cf1146208c0b488b1165628540ad808b1e863d246ef8457246e3d2a458c4b50752410c7a1815b112e0c92455c66b2409228e1e7800d10461cec25a83a920863d0c1928877913e21da2fad3130be90c9659b8bb317560c9432c934e913f1a541a489a6912f1a5459c48918d2a269243bcca10d1121c64358347079e1a2431e85e10c0200346568ca108b6115c62b9399195d21ae5bd869516f121465ce88438d2a2e7a41dc695170d208e5d3869517491fe614987f90d2206fa3fcd0af0c7a1a442f047e38156203402580568dbb073493146a197124fb45d3458792ce07344cf43ab887e4b721c4c2c7021d0b3e8d38b88848318046ce423b8c061a4a10dc5510899080e009835b1a8631445048ef50c8e3e6411d8e7c817304244cb40b383ce4fda053cd1b0249018e2a0858680c30e241d5405f85761d1202ec2b9059d008e1a4914c8027004c1849101237a008c188887080470c74009401f8116096a009c023043602e434a8241114622c432d882300ba13ec053801f113e14646c28012803f008c9d391cb10a2471c43b4013804602cc0318061003e004c32a805f0fc620fc1a38d6106820ddc1b480a310ee1b8436e8dc71c0615ec455405f8166004c02f40a78166004c08081070206227c96a865500bf0d24a239085014d0176120821b0172008c4518023237a214435084ef1046017c02e801f0026047c679820323c23bd4761810f10ee0ba41a6901c8407066c0d182030fc51a8602f89ee8483086c05c86950482240435084fb0a0a018402f805d003e004c421883b03461fe40878103245e04ec71b86450c9a0dc408f830710d520ee120821b01721a5448086a109f6141428c865500be017400f80131d9614e46a7810e8faf047c15c93308d43086c05c82410d2a240400f86a1069214740d187d710d6471c68947d78482086c05c8695120223949d388428d43) (ReplayFast.packedGroup 6 0xa4488045f59c1e3352231c4b508c617d4305c107061a36da2fac9670fda29fa231c9f714ae07340838da926190a4600c80ab0bea182c231873503ae0c7c18486510a360a448d6901106d2440c30090ff27aa36bc07542918e7a472c50b899b17220a44946473d92ce278c3838a7f020a16fc0e48e2d2546469239ac34927511cc604d911f01de511a33dca5723962b82305cb31140a29a433d8b35020e44040e683090c160b4c3d3853b0e1e2ccc15187010c02094c11285e28cf714fc08391010c170c2466945f58156194494b80188883110454445d19a0e4104698455ba082516a257c73d1c590a063c38e2c81571cec060801910461fe41408b9f176612d454582bb0156288c0e685f50ba2156c25745f58cae19ac5d6853d27dd12be00988b90d26518c18484ae8ba312d42e88aed039a0d342fa89a7059e056c66a910f291d17d60098361069a068c6df81570df1174600981cd057622e4336835f248e12bc18494630ab70d244d382cf02b6156a257c1cd2742498c5d88601175902ae1a3907915162e7c05589a7059e056c0b1811318b50a0600988230ff21a545ce88b3151212d41408aeb0cda0d7c2579463068e0d2451089a5039a056c084855b8a224a2466a44af861214047044281896a197418782810ab219dc74287bf0ab624e2140c4f3172502ae05081a31e1d006600c80ab0fea0a045bb8b7116522db45b984af23de2b72257c013096a22742578b750bfa371c87d83610f9d12be33d853f0b5a1dfc330860b0bd6440c1a685d0850302ac00c87f505022dfc5958b8523de2b7c31f8013088a22843bf87b4850302ac00c87f5050247bc39885f517362b8c15e9101061212bc54045f5875217d439a91ef15d11cd600988af096a1cd4a3b8ba885032e5c1408b308eff15043bf47f58cca19442fc9001092e0d843fa82b08e7b1cf43c547f5837e004c3e792a6837f0a4c0df941329211ed6a3b8b828eff0af445847358a7a0af433092f90f691cc659785f516690ac670f821b1f6102ae00c80ab16e22dec5948b6d16e612d433d82b10bfa371c0f09247069a2ddc56e853f0cba1dfc3908b072856284a2e8c53f0efe1c842e8860a856319ec25a8b7316f62dd429e85a90cb20ac45bb86990c161ef42f592470e622b722e8c5d106551cc65b784f30cee0c3c53d467b857629ea305c77f0d321e643c093a51c5a089411381c30df6284a158cb7b16ea19645b9853d096a17e435d8add057a39548be8997087e0d242f0863d242107860098dc70bfa19ac2a58ce719be42e4a09844d1e424a84a2d8e4f00360ac44b98685230e189a088d04504ea188a055c019015604440f0866b0bfa371c92383610aea182c5cd8b7f173e4f9c571853f057a19742e1913509662e2a305c5fd248e182c5c28b8915be111429f82bd0cba18fc8be460b8bfa12d433d8bb1088a143c3bb8b070f36182a33dc5c30026371c1b085fd0d4a22bc3e7935911124e3c0e48a1e8aeb152c67390b90cf611320f0c11103c22dfc5cf93e71732298c5c541e1822207842ba8b8517122e0c2d486590e62491c56f82bd0c7e14fc222877f0f5e1e643c385d922e2397c1128a1503861bea398cb850a7e17ac31f862c8aeb12d43988bb1175a14fc35287350bd615d49238b0715da288c15e927322e11cd629f862c8e63170c35283a91752298c5c841e183c218fc35d8adf057a2e245c185a90a7a2bec2fc87af0f0e397c58381c9142914c62d4873083c31aec1d484b503c22eb4576853d057a1984767913483c31aec2fc85c3096a0ea40f08ae7057a197489a853b0bc210fc5c7822b0eb60b7e877906c83c30ea429e865914c644d415e8ae082232e5c5c08ba7096a14c45d184450e6a2e8433585fd1b8e491c088834d15ca143c15e865d0eea1f0438c877f0a761fd42ce81e10cea0b7a3fac65d0e611cd622284b5174e150432c862d0bd6491c57282bd0f5e1e6c2ec8227160e286a398c3150ced14c62fc86bb0a6219ac2a58ce71b8e113485c83610cf700bc9884531974e2e842db8ba10d762b945c085f902222e9c77490450c46078c4058c850a623f82305d1711445161622288bc8b07004c2fc8623208a40042f08731064b190c24b411182222e9a13ac0130e621b32088c4f3171902ae00c8b3116562cbc59c83a9096a02ac59a84450b0643ca055cb2b096a160c26c875b21de2cb45318b33279a339a00cc019015604445b88b2916f22ddc5b68b730a7e1b7c4cb810504ea13bc849830919a629ea13ac4b504e9044600c80ab064a04445bf8b9d173614fc36f899d0b7e041497c843082230c9400c80ab0222161429f85f50dbe26640ad860b0c7f12dc5be460b998641dc2f5877b2206491c393834d291e2b7a2fac4450e6916161928019015604445c2930f096a161436f89a3020a4dfc266458582b61b7c4d14325803202ac0888b9717020a065d1828126da1dd43af8b8d249a2a0a140c15b0dbe267a088cb3516622cac5978b370b7e1a92055c86b0e76006441180ab173a2ebc06086a48157210c0098019079e208c1d480ab003a252c222844f0c2e18643059055200a002482c40ab875202ac2228dfd117a184448a40ab8d2a2ec200cc01902220c941408b7116da2dcc5ba84b501550a062c2801902220c94140801902220c942fa83a90c7e2e745cc87f50f12)) (q (ReplayFast.packedGroup 6 0x295c4be8ae10576073425b8b9715ce14f49e549339c82278c4a88a1713ee0aec25b830f172e287429e85a912664bdc2778a04856314fc11382b094d314f42d491fe940b1ef433b499f844e4a0a31cc15b096e18e243ccb2f14d2006459688790caa1f5c28c90af115212dc502899f166b491c598c5ff0e6a2a0e3e7862a940b28140e685f90d762b3c15c830f01d21d1429d8b6f1665267e5968a05165e29a459a8acf096e073439648a995062cc40a3899f0fae2e3432d88a912960c6c0818e0310262e862db8ba09747111425b815b256614525cbc15b1b8e0d3487b49338cb60aec29e85a912652dce6e68b8e82ff05fc83c46399de245c2158d2710c7106fe24b81bf05611f5e00c87d71047141c87f47d7828e006432a8823176626945c984fb0c1e0c6c0818b7315d61f5c25b8b9c96e726940818b9316e62cdc5ce8b85a2be12dc595c15b278d208e411814700321a544d38b950c1e2e14576830d0572198c59587090e261c54885834d173e12dc34c877d0a7e2eb44558bb0970b269c0818b950caa2e7c25b8b7316720aec5b885110eea1c345bbc31705992dce923835f0cda0d0496b82bf091643248378df9060d2dc60ad8b9e96df341c335855a96db0e84080933c96572a2c08181cb05a52ca6303869295d31e043ca93a495cb19ac4824add86b6350c20d4ab7a8fa02ea53dc2bb27411d0e1b9874294c70d7c01988ba943f1a4c50dc28f070128561af8320828f0d240a380188a632ce429891529427447c6ae49ef870226761b08876932f0c84011498b951613ec53f494b974e13ec5c64939839a1dba499c77d226a1c4c1d08ee722bd1f5e33187d68f6b180483f45318a622a2a39dc2c90e8114c60e68a2281731cd4a2e88b08033006405c834121fe14948d640b981722e2400c835b0e76371c5c18659170214f43da848b16fa35cc5bf8a7d15be14c425b92f70f791cee39d80b9803202e4499835b1b8e1ed4245832092670d6c6a187351411248615580ba891719b496c848b02c114d66908535090d1ed61ad8d430682068c1c082ab0f69245e34a8aea817335cc05c48918d2a2e4a395c9a709e6266a05cc01901721cac060850d022622440828eae922b069429c45dda0de058416385dc8e574474060850d196102e64118019018224541e7850d0226417c75783a901721caa48ac35b1a86068c1748e670a3a068c28683210a72002492347b58a1a13b63da84ec912322444d344ed8a3a13b2154c0d5015107ae154862a8027004c0f545f3802617ca487c01328c924160098c508e87004c3a149018026377247dc0131b4523c60098ab691d7004c69548e58026518a42fc01310bd07e600981f88893004c224400980260022470c0132145236e00993b491af004c8e147cb80261f2a469c013291923460098efa9187004c6b448bd80264d8a20dc013083522ee009945e916b004ca3648b380264c123f9c0130fe522c600991b49147004ca3048a180264c8244fc01327c1225e009901e90ef004c9fe486b80264f1224fc013093d214600993da9073004c41c484f8026213a405c0131f311fe60098f208553004c154478580261e120d0c01303411be600986f88f9f004c3e747f580263fca3dac01323391cd600990d68cf7004c85240bb802602ea31fc01320e900c600980308beb004c83845a58f1e3bb22acc7970f1d13b600993e888ef1d8c0574463a46e02a406a8626864b41042d242cfa60e11da055c71f1b22061a00cc013003202ac167873523de5134a3b84ed064a2dfc5c0899915be2e0c31f91c4864b13b400c80ab059e47bc231832489db13b4595446380261cd4a26947708c626745408b990396042429e8e1c88c7004c25a87350ca2146c3f790af28ee15642fa8463061621240848db709ea2e3a231ca7f09ea118a2fac967109226822acca57062e19ea192ca83062e0c92276c01301560b3c43c8b31165e51dc25a8b3314d221248f78ace864b472c5c642cf803202ac3da82cf16fe2cac5c08b89142a0c944cc8a7d02b6073418c82bb0e8a454c6e68b82859f35cc16744698a7608947d842cf803202ac3da846910160b3c5cb8b9f1432267454081cd021233543888763015e2e2a167c0190156202c3da846909da2e9c5118a8b059e07342fa44ed896a006405587b508d2202c428886b09da1fe42ac830f0a7614f46db81090fea26842fc921d0cd60f9ca2d44ed89421aec1af84ed13463b846e38951044e02244d085a927451fe64fb87f912f921ae28d84a112ce44140cd850d0a7113b60ad84a10d763b8404484ec90a32a0c75183191b6d202e00c80ab064b1fbc192446996622cbc59c8a0508d2262c53487f9839a042488687610eca1e1c38982d105a618d4976446990f20c9600984a10346435c0fc86910c4d0a4e0099137055e17e41498627215e1294234945f064a17823fac9a312ce4fe44be47b5803202ac3bfc4a1090d0a4e00990010bf218ec31e82af092e3ec431382932311091e1238cc905261a4a0bfc51b094214e477080d302fe390c00d845289db13b40828e1a865b152ca2d4291894217e431140ab803202ac1488b2b170229f45bf8441142a073415d8b7d096e1b7c4cc815b02060b4438487130e3a1df478b832d17062e1439ec34d115511063289296852302ac1488b9d166e199422042918156) (q (ReplayFast.packedGroup 6 0x2ac0fd80ed0a861f9c1ec801d24ee17d4a2886550cd6193c1f38936975f195448bc519215d183e069826c8157173407681110fce245c29086750d2a19ac338860f175e2e4c0d18aeb069219c459b80ab1a630d346c34baf8642241248bc7e70b9a044400c8d6b0caa245c34a8baf16f226946bd8b931a622cdc5ce82bd174536a615e822721d9245e2e680ed0222245a6c3c32105d135ee1a0866b06b635b42ee86929ad7150c6b44d6781ae09b268dc51f26c123e647c91d91af610246c3483b9ace35ac20290288fcf04443f385cd10752f6632990788fcf19cc3f381fb1663194c6b047e78222173407686710c1e1a5457589a5061e04249de87110ec644345ce46eb86aa15a6089800688ef136455c4275a8de042423b871083f7173400c41eb89ee13f45ec4111803a204a076c7e702221bac07641b3878215c2076c1110cda1f9c329801d03d606cc1ec81d328a209d444b80310bea34ac3278c5b0ad207ec0768d4083671f9c3368111036634ac13ac543003a51442b5933703ce0ee20d9c1eb0fce19b48b781b306ce0074409812506be09d20f5c7e70222346c69581eb003a2cc26d1c7350c550bee86482fb060d36761a593409557196c32c8aaa974f0edc2b5458d8b6e2fba088c35f0b1a19b43f38653003a2e9c0888d85068e42bc20d8d918a520e026c2d16f224a075426090a69a2719b442b4111822234ac00d8053008a39141f7852b086d2e9e2c687e70ca600742a18e2501762e9c68980cf883606940674d13a2de449426088d6974f16343f3854328452e5e07c83008b1b0d7c3f381110b1a34ac2b883c5247219b49238b29053202d41478b73a13203aa2c6d1d50fcd14d62a191c1071e4cda237d16f098109d67e58306822300745b987e7022216320f5c01d0c4609d4312411186ce044400e88130cda194c1af81eb0726429c62d8535174e11bc89245358ca6192c42b916f08df0d1c29a41eb803a07ac02983b708de225c5cb916f10ad07ae329856b0a8e07aa2c6c01d0b1a2dce1b38ac301751ffe2e693648b1b1f9c00e85710ada0d9c08880bb095a18ac06a858d213e43040928367003a19b405d84ad0fce188c409854918b6192c8fc46bd8cda2ca435e86928b9317244bb46bd85320c1a0fdc66d0ffd07ae00e8b7303d618ac0fd86bc86cf0d9c2ff86cc87730ee46894d69878e15aa2daca890b6a2b126b0c51d2199354654a8707088a2ae26a7d16d0a7212a48a34d318b9217345d78b37044e2882695c5cd0ce242d42db8baa9a37150c337801d26e60f341dc93391409344e2a183cd140933ce2db8b7499db16dc4d04cdf880a0ff46704cbb9ffa3cf42f14cad803a213c3e5856a98b707b479e932698a3108c03691c0974f15ac035856c97434b4c1364b818c962e025cdc0fb285215c25cbcded1e7a2c1c0ea4b81836615b247dcb07090e23ec16e4b73894a02ea237c487068e11bc9a0433f8cda3a5485f833e96e315043164b6fa1a603c259ac4fb169929a627d850117b120364068041087923ae28084fb17b5044600e85f9022107ae00e81ea8fcf0d7c3f38a69165e129c00e924711d602e41ba862a965f170c2e68ba096570afc1ab839694d32ab43f34397a5b23adc9498396940b19542fa88d693ef0f0c21e804309c1278e1d090c28b330f94260859893470d9c05d498b84d206fc1364985971a13cc5c04933a322035477049159aa21372478c50109f62a623f3c5c30fcd22be31f891501751f9e0998695180a1f9c4e7801d0cde38941af9247157e180418d8103017630540d284b711522d7c15f8e7d06820cfc85f841b070122a6595915e867f0afc1b183072192049419f802b23751f9e33881190ce2007434a8c051c4a0d7c55f81ad05d20304276841b061213ec60a8505148a2fac68687e6914f4324183489d83ce511243cc605017520266af8896824712cc084812309911f961a189848faf2b9c1878a848f1b12dc87b472d896a4f248af472b83361caa0b9c173006a05d2395c4a11a9902ae15e811f2216407438b81010155161e11286fa835b068c0d6455b8346465c47843258e56266217ec32505f914c61138ba2837f012c0ed40e98bf206fa00cc019104603a2234c35b068219b4234924681d3006418a80e8828f0acc88340e981d22ce45d388b90fae006459a8b9515da051c4d38b710a622e7c6e38bad0a7a198c25b8e548a632a2c32a8519215e0d34186853088d31e3475b40e9803203a418ac341107d03a645487d710f203a418a88a716690c5600c87d7062a2b8c2348a81057a073418782cb0e8a1c2438e8b991b8e0d34a278b9a88d3195428c90af08d22a0415e81cd061e1d145cc44698bf219ac2a5855b19cd0c5632a8519215e2862158c1031c0503a643c8147003219543eb8519215e22a407486bb166a1f943f78809114a227431c88ae81d322a40a38879003219543eb8519215e390449989e301d20c540ad82b1096e29fc5c881cd061e5092158c15b057a2e5c1588707175207341878744862b259c4cd8587134612dc39640e990f21f5c4548019028e146432a90af1266278c15e8e4113ee056c07484b714fe0734187874516e6454a074c15b057a1f5c5cb8315057a262c0e680e908d24a124c5c98b14d22a124fbc7d70bf2259c4cd8587061e12dc07487450a762dbc4d049e39c82) (ReplayFast.packedGroup 6 0x36042f04db387460e9c5e54d9b874a0e9c5dd481d903a089c44d4d97a05617826c1c5671cbe0ea45e6458d8a021632225c44b0bcd1e8e7ef87a28fdb3abc3f68d9a9aff3dcc1ff8f6c9a0336cc09e9498990f360c6808419081a104c6bf4001a0323d347fd904b1d5e00047114c839906321c74d4d839a02360c20784071b31360e6c1841520b9352623a8e0510410f5601683d49a03352468084090816366a680cd97082241aa662ccc51a01387e2fb832c9c3b4b641ab822da19208b2707ce0f1a7d386e02983d291f70fb44104579a082208223ec8fb23e1053628f847c826f04dc7e281391dad04de0a681371db915de2bb85790af640ba2bbcfbf0aee3f22707cfbf07fe3f0a704c0df28b1360614a823e9a93417c82d84171b0134d66a491ed1a6a07fc7c74d499f6e35247bf4dfd80a20f526f3c59707d92bce0d288b091f744dc47d48f98d2a2bca12ec25d26e9222e4458e2c904323e44104dcd89f228fa41dc83b1ade40e41ff902c9b9701a40a94ab7852e14e41b88ab69b7f0a3c30348b58cd60a5c47288b50a711d1e24780690e8d10c62d3853d08611d1e1d18105083a1d1c26740d789f62202009d2010dce0f1c28f8fe52696012c00994710146035c22990c69b5f1e0c3cb8dfd270228025dac3bb1769369e4e7815b182936860e1825895ef2bdc27b8ade9abb0a643494d2d846618fa67dc63309990b3e27982ce99db0214040826e919302144644cdda4f61e2a56bc68715ad26165ef84f7170d07ae0f58984886b519c21a467b926619ea664c3bb176a3a0a612c1cb25e9043632990848217043408587ca978f04140838966976b126c8d992bf0ded2e9e045822504b12cbe0128b2e94c70d6c5314b438c82369a525c3f1149527de06689f690730bd441c40b38a9e02ca58ec30d208d0bd62a38ba681ef0bd407b44d5897a36820bec17d09aa044a107c661041d21ae1a4886a961309ec6964ac9868e5062145c28b1591032e0658cfa9497105c8b248eb91d633724fbc483286522f69a888bc80c7197c03149cd8a0213ec5a1490f8d2a18122cfccc90b3d216e27d84b723fd1fb60958f0c8faf0d6c59445c983461474a2380ef1ab9170e5b185a916bd166e4dc91a5138502ae34a80aa8b330d140c6458d89f62ed213bc2bd1e25090e1469356815719c407680ab048609dc28283210ab5109e4a088fd125109de3eb842704ee1f5c6e586711cea4e9c2e14427848616342a18653015603b43388321003a1474335834903460ba4011890f06c21a4406a8ced0b3616746ae84270b3116363eb858d0a3a068c1a487d71b7e2c2442d85b71835170e2e18c048867140457f42778b862faa121c4330fae4d5421982430fae02ac3388e750a86172432985050a3224d413b89f70d2d17263eb84330b9203b434a8a6515461fb455746399da2296a2d7ca4b0b5e2732219c6390156141412187d70ce22c7408c893507824c941f78432963b18e405585050486146400e86750a712ade0d28ab68ceb069445a8ab68c731a5431c87d70cea163418c8dbf06aa4ef43888763015e2c262db8c0a8ceb03b43eb89b91612261a31cc69501da0c6433883210fae18e433a89b916134e9c4e1467581da1f5c3388321063218e4317867506aa411c38886730d8a2f7c08f8153040e2c7233ac0ed0fae19c419083190c720d549de87110ec602bc339910d17f918e657f89870cd62414584827515b1181627d850117bd090e33a87d70156090c9aa8695015619d412184a90c0a0f0449a85711b5e013c84c46058fae181405586750486146424d86550ce2379c5e382b91ca6292c31c8c290b5230ba525c9d50b52273a31cc6390b5230145228c150a622d7a31cca4b1816306c612863916c519d6055849b0d2a1f5c055801d1b9a19d414b93549b9b1f5c055801d052e163233ac0ab0fae181400e8675246e382470782971b99383e9de81090e221d8c0578a3d177e022c3754e098fae02ac00e82971b7d379e0768b190b522c7a6efc109015d377627989c28c0b0d1c3028653211937362db89d49b7f03b46df460581561f5c338801d0c09372e07685c316312ea627d8aae8c0b046414bc4a9117651f431f42438a32007431f860528fa0a5c5d4859f0c92090c8d94dbf8b6e2c7a6d7c5051c8a12f48d94dab85722b626d1c3bb08fd33b63268647000639225d4c59f24d61674121902297430f0c02784e0962f197432c8b1696670d1c5d086fa965f0d0c0168017117a08cc05d4a1d855e466a49bc641126d267e0819474901b150422281fa8fff0af486747d78156129c00e8da281731a4405c42e1896a0b822e6d237101907ee15e899e815702ac69580ab0ffe173459781fa8b9b07ec32a89170b6e173405589a1143a33b45ba808b01da07ec5d48ae705721f5c32a85191ca62ccc0e3933b044e3fb2676c1fb0b9a33b400c4b2fa93a2cba676c4a1078e464484a91670ae107ee0fd8ced015636bc6d593689b5f02ac3ff4dab8b6e173405580ed15ce1f5c4d093bd0e221d8c3398109221a2e62679cba104d133be084914a99db0d2c28e9341165f02ac59741fb8ce602ac5978b3101561ffc2e681fb05720c3c5978d2b26d200746768109277a452c38883a10ec615c42b5910d22de33bc3e5804b000e1f9c679808b14311f9e250909483f703b42db8ae68157)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc4b489839b7e491a4b4c1ef055607b4a108d1292b347544ac41c1858207024acd23903de25641af866d248e2ca405a829900e603aa4acc1ef06ce18ac25680731d2e03aa3c8d40326bd18e60d1858b8a3a14262e48a1289fb0d7c92380cf1de113661af866d11c90b865278a2514660b84520447786423e5a231c47715450e8e34a8a9483df2cc40f742098d2a2a8a0f7c31d03dd07de104825883df07dc78d8b3b23aa50fc0f783a315f6118c52c8aef2472142427e8347055e35d49a084d9030214cc69a45098a122bda27ec9f9038e2bf433b8e850f7e2b4c88a87731ada4cec0ab8af90c6e41da231c4630a122cea231c46303ee33f2267c1e31bdd118e59d84631aea06048ea943f055e07bc3388d5888c7118c91c91d503ee0e8c57d8f1b0cee0ae43de87150f8a1e447a18a2f1462078c2a082e325ee162c2728a2888c748e478d8b3b23aa07dc1d18afb0cee1f143c8943f03de2a7c38381e31c0217ac2318d750302133a231ca8d12d6279c231808b1bf50e8e31c84f309fa0e8c59d850915c118e659d91d5287e07bc3388639055e35d40c08d588d8304244a846398c720e8c8ea8f1b0d820e842b849519be24a4433b46c18d821efc33b86310cb233bc4c146c1a22a1d7469484c727ba253a31cc3a3167618e427e850914ad18e61d18f1b23aa298432c86770f7e1d742b883a10c711366564835b1a41133e15791d503de03aa1d1c4d91676133c4b4865d1e36254433b87bf0eba14244b383a3218a25b2267d2391e362cec26c81f712a2197433b87bf0eba1f143c885090e0e475432984cf1c0217ac4ac88890a4e42ba267ca91150a0e8c36084ce92b338042f58959074215bc321869314c60acc7534959820a133a4a8c4fd09e629fc284c4a723362b0c2438a631b1a1cd226cd239167647540fb943f03de2f7c26c8f1b0cba19dc3df9115277a1d74a1f86531e8625441a382af215e35d437d8f1f1a6a482c29985090c4d136678d865d0cee1efc88a93bd0eba129c2b88487074213644ac4bdf99fa129c8cd856d090e4d243258e7d00661cd259dc1f71e361a5459d8aff14ca261c5dcc1090c5e10cc33b87bf222a1d7479a4b3b83ee1a5491c8b3b15462f9c5dc8bdf23aa2fba5efc2b917e619742a08bdf1bbb12dc8be4b3b8d2a2cec91c865d1e36140433b8f2f0f7d2cee91c869516763c6c32e93bd0e261f242808676967727644bb8f1b139212d48ea89d50a824bdc3de8ddd0f4926a65db8b3b256226a24acd30b12b13d2e7a38d069e930c841c24d59864235624bac9750e1d3d0e32e9435261507de0d981f69e6f0d1c9a041f7863a3cdc3f591d51e6e19c4921832103ed3d06553815b12d93cde78d867106423cdc7a04ad985762b62224c6270a7206942244f419f2e3ffc1058d6e9e6f50a40398e3301b22b5c1c24f359e660b349478afe8be32a8c8868ab88307194c72983470be206941b8856f0306192c19c4f2f8ee62ae45578d5120d93cb634a8f2b8a0613ec5c9432f927a0cbc15e8a649e533ff49bc4f25a6920dbc19b4f218d22237278dd2390155082610482569e2717dc96d4f0f81324aa2786c66d16513c0e410843700313bf66038c17185634445e54b73816202dc74b8b729dd33cf40dcc871037123a648180af11d109161138ee8845f44b4117423b8476091221ac4350ded3bee30090d892af525c778422f8d0e1ba411749558dd2468413646bf8d7e48dc29c42fd8a960bf24a8c95512a6255c9bb89509b132f2c60b8445185504ce6c4813295d32ba47164ef3876e15c21a7d0a7069d062e0c5936e9de3180c05d473183461cc2776c5bf18451cc637c873101750b665af8b51167e2d2416c8b62907720ec00c4ee982b63e1a0dec1bd048d3b9e1b0947c8ab311142ac4edd865e1edc55bc225012710fc04949af9dba26bc25b89b0898300ac26048b5956e22d22acc8590ab2335a588c6950f7e18143d245a58b5a14fc58885a48c7f18fc29c4edd896a12cc4de4ed58d2a2bfa768c69516bd3b3e7678b0b0cbe2c82767c6610cc63032761c69517d53b0651f808b17813a8e2fc92da9d373d4476a81311a6d395627d8a369c93056c79141bb83de51fc0dd8fb09c8f3bac0554bb997e611145dc4e45a1160e02720cf471dd538d624d819b1a99366e44f909e9abb4c5c2664ccb823e3c02350cd9b0d4110062008c2a998b179c2f086031f293006336812506012f6e91d839101251f5651a8bbb011626ea372c7d50dca001a2c1ce3523b507ce0f98ccb1ab908fe2c180e9198a190c7d841dfa0fe077c349423b847e424411d41178c86045a2f2c44d0bcd086e2f1821b0bc908569a58049042a4aac23a4395872a480a08bc68b022d2ef632d8659070e2f6c5de938f180108b61168338929719c4281894a9c6f13ec4814985930a13cc27e8b929c0b2f34605822b17dd365e32d8659180135e61d4934e9a03056c28a45c3a466170a662d045285a00bc22645fb8cd617ea274c4e919c90146028804906a1167e936859e8bf7152c72385e28b2b18149fa45518a363522225cd01198a3392203cd791eca04f474c43f59c0a0fac01783f488032d841138a4687f715442fd844a87eb15446cb43ad875a10041fa905d07f641421d6c3ad0b2a416c1fe904e87eb101c1fa90649b6752141344d9b9b3636cc5f64d818bce) (ReplayFast.packedGroup 6 0x303c15c84f70e8a006445a8c2e8c7f072c7288ad90fc10e5e0e58783222a38b41cb4591839611dc3df87a5086639445f98bd110ce2d9a19cc05f015208fc0d582ff0d2a072c5d784770f7e1e94101860106720aec8ac87450e221d8c7024203975e19c4101834d06720aec8ac87450e121c4438e87630d9637847024477839644542c89159184a29521cbcc2502390d7655182cf155d0bfe11f80a900be4d6c34a8aaf152a0b3c5d78aa284074e0c3408202835706ac02f42d988363d22122c0cf017508fe01d805f015217c40d586710d2a3b444958c050576080c1a68da70f1a3052101c34708364f4a0d5c67115ba1baa054c05f1aea06ac1af8367015106ae02f815d8ce2035e89b8b0715e65072054c7851a41017e122815d06be491c02f80d70cda058c10181cb0d2a18bc16c823f03be02a41ae87fd0356246a054cb291b7e06a405a80a8847f017c122815d06be491c06b81630406072c34a862f05b21e4c3df87a509de22ac301823f0a323cac71b88ae85b328f4520895f141e0b6425b88a90ede3a1428c8b6c84070bfc0e4820285ff3c8c34a8ab912ee056c53b40d7a48e122c300839680bf057492385eb048a19c435d87db08ee072c1b38aad0d76491c2f5805f0f261efc17f87e10c620aec33b84ef139a256406b87f085ff0bfc15d87451812274c60c85cd82062e1217fcb4f05fe196c33b405f80be1f8444582bb140d017e506805f149111de383853f08ee0724574888b044e29ac2228a7088ef27944a689e913d638f44f0435d9dce00ec12281cb0d2a18bc1ae851908ee1e4c3df87a509de1afc457801909ee37d45df808b138511de5078a3d09f63a121aec2450ce21a540e582d90f261efc2ca87a486732d442798b4885b328945078867146505760ae8671048a072c23b423f89de00ec33889850b9a0b646fa82bb1cd21d1404589d482bb19c40ae82450406072423b42038d2a27c20aec203048a00ec19c86310cba057411f811d0fc24d6a19cc2450672072c3388476847f08fc822836f1f2d0ce619c8707040609141ae8e310f0e1f1431f86768fe31464457463f89de00cc47885190d7e166c83f873503510d764ef89e1057a1c1c29f89e910b627aa19cc20300660ce211fc4970c7608fa101c67104060ac2122c03b0c7e09142f8835d072e3b4415d8695148a30a45e489cf180a14c460a439786be0afc1cb848a86bb00ec12285f10c7e19c41588ed10d2a29146148bc9139e2c64686930b044e022c7f642b186820d6c6b686eb02c200ac00b802d269222f2122c03b0c7e19c43ed8951248e2ab42f5824506ba25c46cb851906ce491c15881c71d0a13bc4ac8335115e066c486899f0fe125c65ae8b3d16b62d345aa895b8a8232aa1aec03b0ce218fc3ed8951248e17ac1228aad06ba256c0e3803b136629a45de8e0292b7260c4ad424593da2a3c4b8870714e6091455949518ce21f6c01988130ce200ec31f87db12a22c5c4c882b1038e503474287090e3a13ec4df8c03160a36a45fc42b192b63954158499194162b5459a8f42930728dc13a8a2c92a319c401d863f0fb627b454789710e0e297c5398227057a2aa45d18ab2914f13cc25991fe8fb70d6c6e38d4309161cd4375c321141118fe31f803b068a17c40b18ed10d2a29146d381c71e4518fe1ad88ab091619c4101c321040517c634a8abe8b371cd4312458da002204a1aec991168e2d3427986c0868b400419cc73520890bfe27d8b4e85c3072c4f842c9874a006214dc3a90acd0a2e14d838084fb0b24818424f8d2a0d520fac2bf26863b8a0f7c3451d2906ce15f88a70671060e2598b2282cf504c2f0415f82123c4201dd1d50075050e282863e80770a2c0d9803a821719240858cf4807700ec08681ef06be00ec145923903de057c3369247051e36fc1bc856d158615c4a1f814318b6192c7ed837b060e1f6c0b3415f835a00ea0a1c56d287e316c0a1403b851606cc8ea803b247207bc3389247091617ac5ee815f11d616344e685410c5a3c640ad89ae80770a2c0d981ef06be060c8ea803b054e0abc91c8f0d03dd060e0f7835f007648e40f78183248e0a3c8ea86068307060c01d81ef0ca647542b6943f0c96190c62d82ff0a4a40420c1c03b05520a2c91c81ef1e36060ca18824e83070d0413e8eb725b24d24144802b1aca22ba01dd23903de194c0fa803b068e060c13482e106ba4a6a170c347070214cc857403b851607d4089919b247207bc78d835f0cda14b41c0838306820c248ea87a516521efc05a871f0eba1dcc34a80a906aa1bac17085f10b3600ec4a8808b135107d6145923903de194c1af81f5068e25a66c890ae83eb466c8ea835f0226491c336848b1652077c05a8299015237cc65c8e891cda07d473b428b83de0a2c796924706ce256627786711ae6512c28c8af30f9e14e2469d22f122a4ad20c1c34704e20d5c1be81830701134e33688d312090de61a4833e8517475414542ab81e2248a145c959247207bc1458982845b0afc1a083571d6e42fc116428b855625640f78f1b0ca60acc039835f0ae215b414581432022134ca1e424f82263fec7d58e231d5e093c65c42ab8ae20aac4ac83790ca6422a155c2ab247225644c181ee855725a49b5895903de0aac0f68a1306d6050c2b64a1383de0d7c1bf4969a1824dac4ac923903de)) (q (ReplayFast.packedGroup 6 0x74751825f012243c460d8b6313aa173460540918c0217ea008c0d70caa245c04885cf0ce200440da82b102fd06d632d865d036a27ea0bfc69501ae024405480110a3e19540bf863e802302442e78671056202a404880d70aae173c66480190d2a08ac9ad851f0caa14fc22a817f108a27c455793ff108229dc3d28263044e0af43df81cf038a1ec43cb84b9097612dc2ea80110fa105fe2e784a102fe13bc33b87bf25d636ba115d35b13be296c27b829081af035c1a080a906b64d4411580d7015208241ae80a901ae0824167422b8d6e0d94122420986820d6c9a890790c7602e434940d781ae0244104822b1ca202a43bf8ed50d821a54219422b8412035c0488e5101521dfc34a89868413035c05480910a7e09d43bf82090cba1a5453b822b155d09d6054877f0d2a299206bc27506ba09d404882931ca202a406b93a1039a0aec7168a5525e5035e4fe89f501ae27e468c84ef0e550a4e728894f14f625ea13ac0910a7e09d49ad83a30526279c5368a9915360af40ad84b708ed0a4e29f8587057a27841498a6e8b0f229c53789e9154e3d0425a8477a2f609da1d1d35b13be296452d829389e60a4633b87bf0f0638c213ad35b12ca258c4b5896d04570af44534091815208ac04882418caa147c8574091845609041a380a90a361adc729864106b64d1485e80cf012109061158241052202a434a877f17e627645b38275181d0a4614880a90526243c3d284770f7d057628d8eb3215e19040ae432f8386161a120c22b04821c1a148c35b1a1509061678293015108ae11580a90482155c148832f199200641d18695149d0e8e3c986950f7e303c27b87a4865f02a428f86551d06394c492832f0d2a283c4af86bf14790cbe3c981cd0d2a1efc0af87a50e8a13bc1978b6313aa1afc60542918456090438382910d2a2ea2197c6010cd63b9c683832d115e4102148c6550152147c729935b0f4a1efc38f87730d2a0a4453b8a65155e2ae425b815b12761454197831b8a761f6a115c22b0152090482680330aae20fc1018bb5023a006432e85030cee1efc88a87931e66040c4ae41b5839a06d2115c2410e0e02a4826822a84bf0d0428d86890c7619041ad90bd1cfa4d1434980910bbe227c0d28d9b08ea097c1c0424184820c6c1aec35d121e1a5451986c112bd0d763c98b1086370904167c90f0d2a0a6e3d28aa315721efc25a875d06aa1322148c69512ed09061208291023a0a6c4ae8a310d8213cc51d429b8cba1e4c3df8bdd0ced0a4614880a8848302a43f782030e0d08ae0198203894217e431581471241057611c8af11db6228206bc94f0d8227e2054c55701ae02ac05485910ce205741cf90b682bb17042d480ab03ae2c1c50e85f716e9035e0ae80a901ae080c1158591038623e415c86950fc22f42101c0d702ba02a4101822b0b22070c34a89ab11560d341ad8bc322ae2cfa101c0d702ba02a4101822b861e23e2101c591038623e415c87450d2a2f320aec0a90746035e2c8867101ae075a054c0a9063a08ac14d85910fe205720afc2bb1b5505762c881c30d2a075c0ae862f02be0b3c18d82b925ea1f8438787130f0e1f242b3867707522fcc300824104050c6e5dc8afe859f2fbc58f8cdd1b05057e34a87451cbe0ae43c4878b15fe1d8c38983a902bd0b2689b8812853716440eb8baf0d2a0574317835c845708ac05585f1073e16ba115c2cf0ffa0c6c2c881c3059208ac15c92f50fc21c3c4db878705350b262c881c304560ae43a292f50d2a1c3c3c3856707520b244da8f13137108ae4bf83a90ace1e243b1822b13010b3e16785bb0be225da167c9630626258c32e85910fe20b3a3fec5910fe32ebc0eb42cf92d60b3c4b641678c92059a3edc43f044a179a3c6cef113461b32266c3a909991bae0e482588d7f040c27d865b1c0517c61a280aa8bc70d6c4554591863a017a2bad13711123a9c45d852f1a410b262ab82c889db0c2c61241c18a9e0702269c5f70ae9033e05880ce894b12944994469855e2cca1bcc35f1a250cf623492d884df465c276424b82d2092a135d3d91aa506061fc8c9e80bf09ac2c8803b0152017c0c0826f067a0ab4923828f0ce2134c8cb8876867b491c300828f056a0de406a863884df09ac9238591051e060401d80a900be0d246df85e3067a23443c2808504dd0cf619e84fc8bc709ac2c88181248e00ec147835f0152017c3368349056a41a406a88e50c720d7c336834905f70afc96c8f2905f51646135835f007602a40d6805e872f00545b9426b807602a402f826b072e0dbc64a8d60872f00ec054805f0ce2265a19cceff031909ae01d80a900be19c46c3423f86921a4c31d9210835722c45834181807602a402f919703020d7c4359246830300ec054805f0ce2465c0d1834902670c8442840a98ce203b40558345023204cc300854b28fe178a02fc3390356491c1af80a900be08fc34a8397039616440c088951b62250a0c0d24706be033c20d85f3017609ac14c818101d516461a384fd010a00546d9439786be491c11f85eb108e2a544bb8a77157213f40ad87070a7e3c6219cc1ab0152017c01d85f1248e0d7c11f8695139e2d7c60a85cd18090bfe08188a8847f087475b80cf0be506ae054805f068e00ec11f81ab05fe072c34a83390b2214641cb87bf0f4a13bc31f811d1286) (ReplayFast.packedGroup 6 0x17ac38581470386017a29ac32105b90ee61a380e105de2e3445283b906c214d435a8b93055e230c33388b08d6b0a145c785351722150407083b9069a2cb449d85ed0b66083a333c62b2536359a29ac0e107720d341a382ef171a2cb415c893b050a2e3c5658717222a1c7c16586cb0386089486c8269055a255a1dcc3b9019e229444a43b985de2e341dc82af0a690ee61a38d91268103861778b8d06b60d0407083b9142e4d041ec8d910a6b2e4c14282a716521a543328b9487b34a7468543b9850a2e3c49d80e117260ace2d982a303c63a8498540e186b622941598d21160e121c07088b0856724ec1428b8f114a285c0f1930b0e1e1bc41dc829d0566503c2db8b951162230a1dcc34106b641143158625070235b42ff88b2876f089ca1b915e85df155c00c4285803229fc333866f0a86194c4998601076e0bbc1dc82bf06c61d0477185a1217e0a140f7906e8773285c4998601172217f45c9866702922cb41c9c2a30e5d0bbe49986670cde150c32988a507b215ac29a83b91bce0e4c17785fa876f29fc333866f0292150c32988a505ea35ac2b583b707964cdc46b8b7d0d6a0e84152885301fa2e2c1ae8b2d0e5a0424844899a90a719bc2a182f51ad615ac1e5933726461ad2333c94d142e250c5c9894f172a29fc0e38ae126161c3c3809367044a214c184866721d60a8c2a189330c022e443978b2d1cfa24dc1f38621224a15ba4a7c943112125364a18b930a8624cc2b583d90d2a2e5433380710a69207e0e593670dfe1c34399933b0c6a207a499c93312872294409493b82920c2c57049339726006433e892b8d2a2e52397c1c70e5d249671280ba9033005440c48df9afe349a39bce41253d115e06992d28717115c46f838b0e6d0bbe14c82ef1bf20b9c49b418d845e0e020c4c18d031203bca34492198a23652486c081010e11ea47ccc1d03c62c52472c10902b6335494487b68e771cec1f348d18a0a09fa462c49b1b45229e1f988c490e321c485341419d9632f44538d25028233a2453ccbd292a333244acef12205222e7408d5702563b9217ec60105f91e8e3d18c8687ab005c1ea487780e6037494c486b851a440a433c1f127aa440a42dc1e3023e38a2428ce611a4604ac76447918cda0d7c3c84841a40200ea413c24f1b692076015801703b9112640e8946829305248f7831d089120163ca85f5236508d611a81c08ffb194c94b414982920c242fd46e58ca64202370c6e50dc20fcc6e48f1d1b92376c72647dba8223cf488147d19ffa504419b47958a9207442b745f58c9249dc2fa460f8c1e33ca334cbad09e22fc218ccb970c9d0c0634a831882930c740a48309248e0d7c336865305821e4479e858f014e15b440283008c73028c00b804b1071050e28c81428b53161c334924706be3ba42d44149829247bc31c431986322afa3bfc66f1b2a475429a805326451d161a484d88e370c5c54b4639862e2b022e6c1af1975002e0f6887100150ede1db83cb112d156e2508e0c8293173418e814908930c5c42643bf82323e421aec34325ad0b3e38e85eb248a1b2a116d0db02ed07de5f8810913ad05262e6831d0ab60c5c0a485ad155a2b1a0a4c55b061211f418b855b061207dc0a486bb0459052618e85cd13e607242ab81d7059e068c6b0863918da1ba40a48c3c859f173418e89f30392155c0eb877e83ef0c742e6831713e60724184831514f20b3c0fb83bf0e0d07de2e6831d062e25e428c89f30ab60b3c38390330a7e38c43c0878b0f2a1c142ec81f7087e02240458a970942346c72142cf862e156c1fa82cf063a17344f981c90aae2b1c1ae8ab087eb146432a83f486bb075c1ae871a877f0efc01143f5894e141419a918f08910b3e33782ce86bb0fd41ae455b861217ec2e6831d062e1d14184855b12f2155c73a81d713e6072433689051576058c7248a788eff044c6da8e6e8e8b0c242fd83170e8a173418e85570612075c4f981c90cda13644828abb0692209c53c89791b6a058c0ad8e3a8e8b0c742e6872b0612141438d831700d217ec2df855703ae27cc0e482a31a6e1fac7c8472b862e2b3238dc31715150cb6300832c8c7f027407245fb868e1362170c1c905c117de0e581c913d5173633492e48b934c946ad42c180560b0460045c1820625822ddc15b157516be05390d30249135699284d48b5350149af45878a0e4442266d231099913de2d5847689972b342d38ac6897713c49c34477896613c470544338f0a09b21dfc29d095d0e8e044863886bb0f747d342cf99ce410470f42b181ba11fa04fc09f077e0d42149c357249d0a4638d8dd104fd08fe050834b0a4639fc11f818884eb126c6a6426f885640ea010c31d00421b8c008426586920d6c9a288da847f03bca0341c588363a320c0c181194d008600881c5004202840da852b1dc2057431c4021802219c411f80210c72026c5318d86847f465c11f809b0946446ca2385c9280d08fe5318ef1047d071600886e30022155c06b805f0ce207120dac1b5054e09ba115c02f2559073e26588a0838b068c28e83490642510c1328022836b068c8cb81ad1cce267206bc1d700bd004618e80110b8216ec05486710aae035c0da83470a362ebc344811306aa0c8463041b5855e1eec00c40d78152035c008417f8bf2127206bc5570b82006405585a90b76))) (q (q (ReplayFast.packedGroup 6 0x1a0b9cc27030e30c40b98bf104ee2b1c1498ecf05050a4e25a8c1c850730cc29f8b230f024a3213bcac7184e30c40b98bf104ee1e640c38b21057a0a0c0e58007055e061c59082bd05261eec9124293830e2c8418693b68507309c0038bad074e11f458383090bd64edc19793a484ef2b1c386818709da2c820b9cc27186214fc0c38b21057a001c1a38e83179e30742228c0d1d9e37720a6c2a32616071c4ba4007983a0a4c52689d7158e061c5908007179e022c13b8b6502b64372003c27716ca001c6138c1f030e2c8456382b90526275c1418c1d02b605cc429814c82e7040c4eb414d85a21c2438890ef0dae14540ba8173087e02240a64283800e309c60f818716422b1c15c829317e207dc16887110ec63074475910c84ef001c6138c1f030e2c84563834104ee2f3c28d868903ae0c2c1908c7684ef2b1c14989d702060a4c52689d7158e061c59082b9000e309c60f808b06820b4438787110e021b5c92b8175044a055c1ad833a845b1d8c67d4007958e0a4c4eb8a4d0ca608b4618854504ee0d047298bd90a322f3c3f181f70116001c49182c701de42f213bcc1d0526275c0c38b21158e29345b2815b0aca0a4c1168c31181a061c5908ac7061a0a0a116cc1d030e2c84563829313ae29342f38b6502b609dc11687208bcf29346068c1d158e061c590834117b22f3c9858e2f0e1115969948bce8a434efc6064293958e2cc46068c27030e2c8415c8a4d061a4bf438487151a62442a116c70d2615061e5638c1d0292061c1498b65045a2fc44758db6845b19546b0822c830f04048718bf10aca307411685210692068c0c3815721aa30322b2d0e317e208b4290834905262d9456382bb02921dd438682cb03964d04613422d93ae2b1c081814905262d941168ac70aca29344eb8bcf0116457c38886d70fa205d22b2c29316ca2b1c1168bcf13ae052449f810322be1c2487784fd186214ee60e8d11181908b61498b6513ae30740ad8ac70cd2309c0a481cb250a089460e829316ca05248ac870921de08b44eb815b0a76179c21f85128a7705241498b6513ae456438886d70e1e1e1c3348c270a7615842b283a105262d940ad810302ea02243f381188cd308b41498b6502922b1c606828393ae22441d083bd078e2fc433482829123275c02b81c3183a45640ad84b70e124a148778093844a024c28a4853896e3032116c29316ca30c41168a4d044e275c5638149038e1f44942422d93ae0d7c563885318620d1c1168c3305262d940a4810322be1c3c3c3928d17b2309a116c34705262d940a482af0df6348413681c3033602248ac81030459214e1498ac7044a275c5b281490206457c384871d127a1f460ad8c1c8e8b0d9c12381df036234843c28d74852719b4149417982f23552149ceb706ae3ff409c82928e7726cc0108db48e5b4a5494f470b8e16259c0828a7c8e172f1c08189988de326240848b008dcb192432580fe8d6b135ca03467385aa047c1f883ed024e3c1a333c50b093620f2265c4cb15811986076802085b7237c16d840507fa348a16dcf69082e347a16bced305ae0b6a306c01500520f422dbc60d092516a65938021163108f61ab8dd506823adc11e82bf0fa238743368138833b161c0ce81cb13e5161e0ce8a4687571a540d5438d86921b92177c149062e4e7a0d5c1ab134a0886598801883572a241c6822103562ecc17787130f923cac3d242ef835608845d982ef0b22070c08182d2871b06ac5d982ef0b22070c0768aeb25c61c3c3a7801901563bac1d08545071a19545bc8519215e394c51083ab19890e360d58bb305de16440e18221170e042416987110ec6377c07042ef8b52161c0d58bb30b522e1c1778ba501da3c6c1c680aa8b530bbc5d281ab17660f1c72382ef174a05a428f8653044206ac5d9862f0b12394c0098b3702023cac7014589878e3baa1c6ceeb15d6070c1d082b90ce60e322c3c22103562ecc5c389850d8115d611382dda54a457a110c1ab176605241878aea834f0ae40f181a7261506ae54481ab166e199400c822115d60ae4482830921fe15d4510930b0e121c542c382dd1755161e1108535803214d487f45758cca19441dc85359b2a188455043b986b60d041ec86931b7e3912110c1ab166e199418f8904835706ac5758a890cca0c3415d83230032194411087090e2a0b745d5873b01c23afc8e042dd83c61984171811f01c1088618693ad04422e1a142c31f0e890886a06915f1442040c72e89a4835706ac2c38b8683572a240838149173a36dc27a80e194fe06ac5c980e115c2088418f892a844306ac5c9828501c22b841778b8d0ca61a542d48b948357038457092470bd60d7c336893b050a2e3c35d8b910a8206ac16e8905142e50e459641ab914a03845708285171e1aec5c88541248e17ac1af866d127604e45969439142e0d1c05c413986820bea070c3b9172a06ac50b80e1165a0a145c78661057224ec0f181c7261616dc385870f1d0a0b8c378813904410ee61778b8d07722e4c0d58a1701c22cb416a893b050a2e3c45288c30bd617e42ff93d525362e440f18541044e1cbc5cd8589043234ea1dcc1ab142e24ec14282b3171d06ae1dc8b9511220abc0d5820f8bf215d20d5c3b9172a0384596893b050a2e3c4528b91015615040d582b905aa14d41a6820f1596) (ReplayFast.packedGroup 6 0x1e0c55f91f3158903ce1e380f3108e042c6b440f3955e0f1c0798ab9096e015c4bb862f1c8e1954423831d175219dc3df877320f2097c07acde514ee10fc68040f3975218bc1e38e47063a03cc932867681e72ae40098101078e25dc28f865509aa4d2c044817502b6394c53b40e389661d743b991a5098e143c1aa83a1087e1bdc3a640dd9e963baa056c1e3000901c6332867d0a8647bc05682f500e24cda068c5431df63e542b640c5938a0f744d340bd957a132a056cd9523aa2a8402991ae811f0d8c0d9408d855e0d1c1af866d06ce1aec69087450865019e28d859080cb0ad445d902680c3065c678400391ae000a021c0eb196a010c0308d9f04163eb2030c219041a34e2021d01b1ac6084c7c9403d85761daa002c0051f8601842978f528073044c08780f309b5001601c80050dd234fa002c043007a00e40308f53000a14cc28d8fc5040a179a021c03d007201847a98c81008634fc032912b260239cc00b812b011d019664090ae808742bc8a2403d807201847a9817b1ce600f469f81450a5a3f1201ec6e90073001401c8fbd03ca01847a9852d015a34fa01cc00500720fc420580731a7d00e66fb845d074212340308f53007200f40328373008501960308f53011a34fc22e80650492019c35787590f6501960308f5306e63eec0468d3f00aa11740628079000a01940b486ad0d4e1abc3ac84930c120ad413982890d6206640cb8ed71e4e03d41628ec680cb01847a983731f76023469f805508ba031403c80050f661d4c39a82b504e61ac40cc81971dae4a4c79340439f76020c04280871a863c9c7d78479064e21ea01ec565007337dc0328015008a010c7bc8e731f8e157401c81fd08ba00f40308f53011a02f40688fbf0e7210a41d784c51f89034622e80c523a502f60308f5307b60bdc4518576811f049476b408d890a228c7e44061800a148469f80611dae04a48a38e7280cb001484c40618a4234fc0028f5d024900e603980058c16019409b8f53000a03446fb803902da05c47938e7302ca010c1c4403980723ef406e8fc301a201846fb406580723ef400281371ea603dc06e8fc3017a05a430580d11bee1ab485986aa8073001409b8f5301ee03747e180bd00ca34fc06d80d1008e3ecc6fb8079026a3f143108fbf00b6120c09f8191032639cc0c2803901c6023435385550d623eec13d808e832710bc7194191826e3d4c0328d3f008e03446fb81351f8a04fc217862101b60014325864708260e0c7e385a10f02268209fc16902da05c47938e7309ae499a07bc19303223eec07b8ed6826b04dc7a980050c96191c6408135014e3b5a032c0650c1504de002864b0c8e320406c8d3f014e14b409b40e3800a192c323864d016a3204124824d027e3eba047c6911f91001605880b5011e3d4c4058fb3000a11f2056cfc5026e0514197408f800a34fc056814b1f89001606880d91bee3d4c002816902e205b40718e72800b03446fb80dd1f8600147de806188ba036c7d98413017a1ab435787590cd21262002c0051f7e0e3c21183e6800b03446fb80ad1f8a03747e180611f7a16dc06e8fc3090603647a980d11bee02b47e2841313ee1d5c3aa873f0d52481c739808f000a0f7c271853a811f03446fb80d9095e3d4a030c0d91ea603446fb841301ba3f0c05e845d007a27dc3ab87550e7e1ce4354915100c23ee40478ed7098639cc0b49096815b03747e180bd06363efc02d84830b2637dc30580db1f6618a47de845d04f23eec7e3861b114e1d5c39f80ad0f031a442bb427981b23d4c06d8fb300f2104c06e8fc3017a09e40c98669231518a6896860b816202d43058f5310161592305c5211a7d16de22a84591e8e3f02257c0bd240e12bc047459381a203542b24555869a0e0a18dc31b1bee034406a8836863732047e386211f7a104c06e8fc3017a11742c98fb301be036c69f831b0b6e3f242aa868b272116de24285b68aab3ef406e8fc308ba022420980bd190215543148dcf1f810c6e7a987550d52182c18d4629a12a504a2c9c0dd1f8602246408fc708260a7430d8593085214b4072459387da1d040d585930c511486032819b0a4119a630d8fc68c1701943e18cce8bcf0514739441381ba3f0c2f38fc508263f1a2f3c0dd1f86179c7e384090c423ef22f3c3f101ba3f0c7078fbf07e650a47de456588fa3eca29dc7c31dad1486667813d065d12be739816902da038e6758f2681bb038c7d980dd08fb35dc69f432f8f8639ca18dd2071ce501c66f68070847f319434440a18346028428d88c5047e0d42149d1a922b10a0e0a4802127bd09de15181c90622078c920907c841f0a8c0e485bf095d07de3fc85f30d2506d60659138830f148c6ce4173a8de1c24877871d0f6e2adc49e415d965e02ec0b082331ae1001e0fb81b502e62d9400383470a361adc0c38bd91d0635543878c2702ba19043cd90e7186107de0fb81b502e62d940038bcf1a1630c40c3870921de14ea0c3c1f713ae2b1c0c38b1d164107de0da800703ee0a9c0d641f7836a001c49f88da836b05cc1ad8b6482e7001c0b98653122e2fc456381870a422c820b9cac702e63074003818716421b8c5f8860b09de06d20b9c173000e07dc157820e83ef275c13b8ac703ee30745f88173030e2c84613815b02320c2c0e58d1711ca0c6c9424277975e)) (q (ReplayFast.packedGroup 6 0x5fc07b811909b206d4172818d016e2ca20c6c64106420b9c0da90af03ae01940c680ea85cb03dc05a8b2909b206d6172832081cb03940bfc49b0a36243425d817f09490396973851b093613143429391121a23441f880f70232138c2658351104e3ab47528e9300b6120c808836906ee491c7458e991cca136c0da85391de208bc07241b588aa1ba42368ce51d52032403f81b486a3126c1a886e91e05132e07b84ca89c71a146b044db823203dc24d84c50d0a38342d786e9107a14b426d832109b11316262907889b70d7c35e44d99dee3d840948e9289970c8439d8e92898b146c24d890d25ce131426584d902fe146c24d92e7121a131426584a509b302d407b8119047e3254190835f034a31c41c08cff027a313a265c0f7097602ec08c8c9506420d7c923852d1435131624d84c39a9a036606c883c897722c405d8693051a189a06cc6e901b2079484a44b5851e21aa188c3110159054e361815289673b1468e812b1cb512be38380ab1c5910d615c92d0877714641dd8e8313fe126c6a7843487c714f427681cb0b5a46aa01cc03909c108b608481cb05a60f8c1168710893336e401d42c7955a0b1a244c8650eda468c244449385721b72203c5cb080d0ace18582b2891347d433344859242475223ec3c110090d2e1a58f0e88d308f497844638a9e227222dc051159910ce2ee8162885f0fc42a8441386ea3c92203c4ff0e8d0f7e11e8b2a87b7042425a88a8879b070c74243b781460062143c31f0bf50346300866b249203420cbc3b31b2905be222815b22be1c2487785128187151400d83cd24ee015c2268cc4807f073429f82bb044e456494293b70e1e1c2401f87010f361c7492b91e30baa176436580c302de116c1438489032e4522167c2270292457c1db82cf0e110f66185872e879319e46e1942a876b1a5402843af88960bac203438f9d5a102c74f42b19e3e01cca1482b087130a8c0e38e5726750d8e1d285c503963f5c2764337811a075a197c825152600240d643279d82271218ecc4f19520fe465042978cea0a5c29c42679576099c558431b85a633540a48ada861b3c24566426784ce2a5a17ed24706410bee4f98a3f05f6280a09fc13f14050bee15c830d023e0b3438487110e2a1b148858e5902a10bde4248c06858f0d1c89b84d90cda0d7c17d808c858b244401d429b8782391a13dd2812546389a13cc79105823cf2139c51b1aa909ae11e8020809f0f0428c89350a0a013c01c42679a221c1a131c54323aa05a46c2424d937e25b44c78db113810926332850c83cf05240f38706840b482468f414f8e16053a0fecbe909fe2e7a0c9c2b9097505a6a11856c8147028c058c7350c5618942ff87ce814702c404280830326028c0b4919708d2491c6b6944c82d307f401380b1002a1ca40b486911a4207520fec65321fe4404292852b2429079e1858b24832712843f780a30cf506463788a6682f71a1c19b833b058e35920b9c541287105a68ea80a30bd622c43f7803b000e251c467891f12b62422051c1692322028c0b4851b0ca6463a051c1730a8a05a4329851b0d1205ec133826b01aa43342b783cb014505ee0b484a11a9a1f9c1e385451a06525c2fc88c30a1905ce8c8816882e344948bb923a82d31cdc0b4416d82b605ca0b4c5f911b905960ce8f96827f072458d4137887e12346c941359e763702085cdb50ad103de18892e902920c748fb40e38812336a06ec10502062962020c041031102be3ba87211db9014605780dd01c6042c068854500a22a8c55c84b5063a4d5491c8cc5087e143c07b877481a33b9c068410b815e038c2a280dd14ee2ae43298671108e0d1c9a08d6109fa019c4bb8a6503a2056c18e8135069a22ac5628cbb021504d606e8a7700a22a8c6ec8ab88217299419080ac81c70c7407140f78f8214043d240e38156037453b805115462ae425a80af155e13cc3d287bf0ee61444287815b1aa20e344bb40dd81c602bc06e870701eb0d6c1ec40e3815e194c9f9831d01c503ce6ff803a81c70144551850112ee27c406e8707015e014442380e31e36391c0e183a108c61d84380825f152a2e9c5ed40e380a20a6a06ec5cf015602bc329834120f235440288aa3157212d42878aaf0eea13cc3e080f4815f2afc0548aaf00a22a8c27980dd0f7e1d749628a95250202bc28d81ab1572126c1aa81a301c5037632d86610ced01465d48051157102a60a4802080a30144371859112ee2abc25b85190caa02a455f80f30eea1f0406e80f5863a1e9206ec0510156391c06e83c10b6903ce0798d510a1d03ce3448e5301e902a62c881c30152052407687a504c61efc38387831baa397c56240518dc603cc55f851f0caa004407680510e0e42bc19e924713e229dc2f5822705c22ba2028c05101ee135408540f787764ffc07b4051908e03cc55f80110792014409a8ac5026e025c4924137908e4254251892480a31414028827e826b03cc55f853d0022052455c8aaf096e18bc0768136821703cc55f801102922ae455784b70c5e03b40858ac50a7a04d409bca8927fe0f7433b87bf0f7a1ec43b38d04826b147c09a410b908e03cc55f80110a3e152c50281e7021604d6282803904fd042e33782fc81ef03cc55f8011108e0eec1da83c901ee152c502866f03ce0bf207bc3a101da052431786770f7e) (q (ReplayFast.packedGroup 6 0x221c1a0883f11b223dc2f884f30ced01fe0e48179011e01fc010885d0cba041403c80ab03b300e433b41c982f2023c03f8021020a070c0c380770406017a03fc18700f601fc03e81b7039620c492386bb0bd61c1c9eb93a4836f061c0bc807b00fe01f448592470d762ab42f58927066215049eb85da830f05e40f78929108a072c0f7808f02f224a4010884501da052403d807d039e4a144a0823d112505e6051807901ee023c0bc8f1b00be07bc48c8845071a1e943fd84ef03921264473417981ee194c0f7807b00fa070c051891902f221141a09285112505e6422883f2422239c0e487fa820b023c189885c80f31efc38f879703de061c0db87bf0ee6023c03d807f04d608e412a807900420414485407980fe01e411e8eb725b20d5c0ec825d03ae48fc11591cd08a631540bc816084731efc38f87730f2e023c209826504720082132c07b00fa242c1328927209a22fc83b863322d108e60a4808f015609ac0e187970e3e1e0c47e84af04721e4c96c8815247e39740b044138f7e09ac0e191150d76023c010885d25c620d2135c7970ee61c7c047826b04ca23f411c83338d760082132d25d106909563b9871f00f601fc12a833324b60992199c7730e3e21f492d825484d7023c03d807f06820ccc01088fd04d60524489805f0f6e3a0c47143338682023c03d807f12161edc46c8e830b2106de04786711252109c135889324b6116a0c3c1b70f7e1e5c88a86d10666028c422886d030e4c2c40b4187811e0c3c03d807925c63ccc0e181010076061c90087fb1afa239a199c149047a028c42289410666070c03f807d059618d42ec43338682023c5ec803a836f0ccc3df871f24b606da199c0a3112509963db888284ab01ec03f88290f6e20c211cc70724b622320f7c695011d073e7168dc511f906de2ab81b6839301ec03f80790ee106de42280a3106904163db88d8811f023c87f850700f601e408288290dbe1fa48f790dd10a9041687f84ef0ca204140db8d610fb106de87f84ef020a06dc3b28713275a1b7c8f787dc836f43fc27781070fa646944794105820a1b4c386875f036e0424264863716ed06de6e0882c820b01ec03c8104811f01ec03f891d011e1de4289408f836e24bc0518949011e251403e87250f3a07242eb935d113217ac198835b270506de047894511fa1e740e7881b036e2ebc47641cf91fa1e7c382807900fa1baa047c84b011e20040e7881b00f601e403e81ef0682226492d87230e4a1c043a786d724ae35f449788ed0976368402b41ef839e206c0f7808f100201ec03f80790d12146448e877111d907be03c807d0caa194c42588ed125e06dc3819256839f023c5d788ed100201ec03f8079123a1edc3bd86d91afa212a0e4d25b109506de03d807f03dd023e03b807b00fe023c0db884b039225145d788ed039e226492d872503df1de43db891c839f08e40e741c99096023c0f7892f11fa1e7c393925b039107be08681b7811e206c0db8945109601e403e81c703de1bf412c41ef80f61c7478b81c986b622620dbc81b166224bc047851d069207240db8023061201ec03e86891096075c639928518d60ccc44c41b7966224bc40d81c9069201e403e829d04aa1bfc399907d066206dc78988b7107e231c47641b780fa01e440d81c9053a095437e90ef0dfe1ccc03d807f129216fc2b086330a2e2472047c84b00f601fc48e8907096e023c44c8c4924b5023e17481ad069201dc26188730cda07bc15f808f047a06dc1328412898706b403b8735129214741a4807700f2053440d92872422190413244bb874201fc03c807d24ae24bc96e83c7119904160828174894b075c737448b802a37aa244ca0915b511b62c1885083b700540ed43b1917a522c19d43ad8b7629e21b4d17f04e108de017823683b7009ca4b81da846f154c11b85e485f30be41b9812c86bb0b2c22d41db83b633b21a8c9b3039232e21a7c5c113e506fe0d781be865f41bc46942e7950a2e0c9df8ae68563146c24482b08313044c374916d03110b960898f4f210e45ba02cc0591ba5037606e897f020e258a163cbaf02250a5ea148e3309c109363d1942907da0eb210ac2251cf906d691f8f4e831b078c185800480bb0c2c02e401f8546007a0bfc1f124860df2054c5c907cd00e601c80a90d2a05fa054c1b50a32195485780a9036a33240eb8590815306d427784990dc6013a01cc4fb042a140c0c681b51992146401084ef049a1c1c05480ab0b2227040e18ba1020600e416983a11fad085634a81b50a320084277821528963cac1b387cf248e2bcc29c4215804206d428c855709de33241268591058e08544088296858f13bc338845b09f60d9c41788ae849b13bc1af924703460cba10ac0210cda155c0da8655015213bc055859103862e843f08039056e0e841d8931d069e41bc0eb835d09f6040c12641b589de02ac3388bdd1ae606d410a8a69004223c434a8595094e0b1c5568a93263e122c9d082bb13990856051890e836b19c40a483131ce1063627d80e082ff3cac051894a8273135410a40e58a663cda06cc0e50cda199419080f701b2049c345849d0232136206cc49b0a5a0362072c49b098605fc28d80e50c82192c05388d10a1614b407b811909b20c840da90af027206341fd8eb310121e320c6c0e50a16146c320864b014e) (ReplayFast.packedGroup 6 0x19bca4b8eeb02d2065c001884f032b03e40788ef701fb04ac74940e78a865114132806d03d205248168463252a0fc4329866f05aa13bc01c8439292e0ecc1e28003109e039c07c80fd089a3bdc79f8195206900de0ec854302924a54329866f07ca165c0d49039006e00e4a4b885f060500de1f88557029240ec21084291dd640946b78451006e032481a8695071507662a19295029248a40ec903b084215aa0ecc039039f42e446e41a9884a107c81d8eeb0071054e0d4800100723732049c71d21de056c049893c8267071ca1240578f2a015ca0b401f838e007a050c1530142017c1f890ff0a0e04cc5598aa700e22ad42e583dd04f219cc52e4133a1fe141c0a980a1039e2f8c08380a117f203dc87f84ef00be47bc0348b0d0572047c09941cfa1fe017c1f8807107da073c13c83f115f22c3c58181070b9601a41ee8d8b1c663a920e7c05f07e20fb407b84ef05aa049c43381cf17ae2fec2e58069020e078c73c8e331a95073e15c811f039e041c8eb86c31b95073e5f281e307ba3b620a9c05f157203dc8f78b13057243fc277850700d22ff45f3811f020e04ce8eb81528143208c2ab80a1026607642fb805f0b7a0e9c2b3878b0de6073c4f582a301ee4eca0e7c05f21fe13bc2fb817981ee38aa099c0a11046017c55c891b17ce29041d390ff0b8a47ec27787890f161d8c3898d2913920a149858b128143208c02f80a11572246c5f3828721fe2c4c27781cb061638aa050c05f0b7a208c2ab83f1014220cc54d8287074e29740938441154e0f3c66540a18aae073c07b805f039643fc2778e2a80bf05e402f80a1184649440d540a182f2017c051801924a2466c48f873480bf017c33880a3003202841a481a3232e02e492381328143028c05085910fde204c101812381b2332408940a18146070c09180a1066e0082091c1c30142028c5aa8ab3138e2fe415d829b17c613cc091429b81461fc2050c0a306b6350c2f881c900422c3455989c717f20c3c97187110e261d8c3e48ddf0ac62f8c1fa803880bf2ae40d5805f068202840108b13182a2f6401d81c317fa2cc44e492e30e221d8c6ef883f17cd02860e4805f853603b455c83cd00be2d5c1c38bfd09f61afc74289c9038e0284520429b95720f340108c15053603ca1e6c149061e2c4a02fcb5700be008460a803b05372ff45ab8ab90386456438987c90e221d8c27d85630536391c4f18be680bf0e1c55c80ed17fa017c27d83cc81e703cc132803b0a8e114c6a241798d2a05e21ced23f02c10c7e1ce859082f30f6418f817d173e13145ac81c9162a0ae40bc44c582fa0c7c5cf82bb02f305e42628be882f309741a3891f08fa14642828c17116a05e2262c25d098902661ad80991a15132e2b981e30b9a12ee190800487b30c7c0be884307b212ea262d2ef17fd0f6634a83d88987194c434826287b3247c521825d07b2491c0e48b59281a0e4c3888c210ec6180c3c68bff034a49340a18be887b3290c1518609162a0cc400380d118420f645ac832115c912ee34a8a4304ba305c151881f0b7e08943c986ed281e12ec58a88f91ca2398c61044bb903e089475b8b5905760e4c7828c211baa001a18fc17d0d2a2aea0bed2510032208c0388b9902fa09e61af9247063e09e20bed0ff00322b8c540882316fe041c2b985b30566078c4338e79143238cc7f78f371a963b7c0be81311eb112be2e58388844703dc111449984fa113221ac7b91e9d109e6da80ed0e75104e37483470fd603ec138436b86d60ab40ed88ba856b19b433581f105690fbe38381cb18550ea661089db16d251ec60843178cca19b4593866b000e078c18b8657067e0d341a98434867f0d1c15a43339312258415989dc8663308c58a82b314850b5e50882b315b50ad63368665064207ba149d2f503220c6a144c15f06b909ae0038b1b14ce2b6c0e5807d852601f20f7c66b0cda05fc1be837f03de199407b81a3024e1cd4135811905ae16a434a80071636299c4c4853d0206334a135c37d0cd619b40f7837f0e6a068c07b817f000a037c0cd86650c8e09ac00388f90622299c4c480dd02060ad4a3a82891cf62b6a135cbd906fa19ac33681ef06fe1cd40d180df02fe03dc02f81212346071413583138a523cda135c0df0cd6190c07b82b5224a0a3ca17844f07de00e4297852d0d3903760d180e51e6e1464738811301ba3a42132d27f007509760a48b1506162aea12ac14915b60c2c53c42399a6e3ea41ff8fa683df350c34041d99536073e5f181cf168a07640a4830b15f1076615d81cb0b7e1dbc34a8be90ca207645bf83a5176e146c34480690b7e0e241a38a2a839f073c34a8be8839f2f8c0e581cf23de2be415c830b03b347d49318be4839f073c8f78af8839f2dfc3288be306c62edc28d8e528393491c1af866d06823adc11e82bf268a17cc067833e82bb4d440ae41c59a12058a0dbc3a91b1e4db20c3c7e3021505e67828006820b0acc003409986b607143f280991de1023e190818c80ff456475c917080fb16b4963407b952e25e404589f280f31a5422d862f286a0b4a03bc08f00f205e40e480ab00ee06dc42e81050cba076203bc08f039202ac03f818700ee01ec03e8021039e05249238707250a22341a080b88393061c0478333011e05e40db885d0cba04140c3807f00f201ec03e8835250a))))) (q (q (q (ReplayFast.packedGroup 6 0x25e04b9247004200241a381dd1d0607ac141800903ba0d1c7418097248e008401a86710086003411ac6950413273c02886c117d5077604b92470042002401a8671008600340ee8283010d07765d781ea838300e4180808682bf514c11583eb1c363c0a04bc0970a5e025c01a801924c2027629687a2812f00d40218009068e02c43038009012e164404e88110835027600483470d220e0204bc009012e0d1c0588e8302be106c05d83810c7e3b6c04e835f0d1a177c18f847926124f0ca44415f868e232204bc009068e025c058c28f0515025e004803504ca1a04004826500422ebc01a86710086003444f828303d6021e2c881c30439010e0048347090e23240218d21095a22ea021c009160e0d1c4648af280130a0c02180090412035a004c043001200cc05840438012008400c86710d2a16a452280510572110c6024009806a00240138015010e07742c88e4b20d20e5a004c03507da491c07681490032010c4708009051e035406d80d7085e366c41d940108d5010e01a92470292006406b81d70a36010c1268877113e0a6407540438292035c28d81d706be00d433692470bd60064338852b0a5a14341c08655045e35242688042806b19c4335823502be05249238dd507be077c01a89250cea035c0eb81d903823b846a68097228a035428684d5140a163c0754035806a1a1c0af80cb0f8a1d246ea8039046a2ab40768019004e0054040808703ba164484f945720d2123429583a1083a32fc80c40358cd608d40af83df02c637540ef8aad06be03b400c8671006a005404090690702122c2968153004e077201ac03502be08d41af80ed02923b9c338867501ae04941c0851b03b2353467f850d089602a426b8f02806b057c11a835f01da00643388025002e00b440e89250cea1eac1f38591070207646a680d51e060b6c2868e9d006a13a409e8cc682bf08d4773815f0c0209bc1a0835b016702cc6d2426f8042057c30080ab046a17f40b187b50d2a273c60a8b5f18523cc4522415f804208d43358693069a0d6c019859b0d2a01440af89cf182a2d7c4158c04846b3b9c11a8265868e0d7c06788c9017508f6773835b1a86091211ac021059233641a386710cea0b6210ec6710f4a1efc34a9115039d051e33585fd0fde051a0facdc706b6513414185fd1dce19ac2c884d301ae44ec1a382af1112359c45d41d99dce227a0e8c48b016a2a0a0a3c693028e22ea0e7c28900a1071697a915915a106ce00d912528a20bd4a0d41838cbe060a0cbc1e314cd065625b8092807f00fc167418b81ee442207cc6531e2a1a5a072c0cb0f7e1d7434a835511d219d2020c0410ca6150c33782bf0c9e062c072821d01f217d20c5c00301cb19bc02080e508d1000e020834317b2000a07cc1d10469000e33785430082194c15f8003284d01060c5838d01f2052406587bf222a00ec0e182cb0082000c33782b70a86194c6ca81692325062e0c581c323a9062e02080f90292032c3df911522b20b4c34a80a313250106001877f01f2052406587bf222a150c16281c322b20104329866f03a217d499f864e8083032c3df8773292e1b9c440888f110a344443d400381f2150c06587bf222a0524001826503860b4c08089348007000c2a18265252a03e402082bf1dc6039e892846e81cb0afc11e835706820652020c14901961efc88a81c322b227340a480cb0f7e44540e1875d01da45bc1658f4f0c6e4c340e1915905a636f44c6851d0692068c020818b2192112a001c0f90292032c3df91150a8609940e191590eba21a42b583a1036600e4001821d1102430c43f4003836600e433784850a86065c07388690006194c46b89012142375c07680e483674a541cf40e58fda039422541a981f650a42b74195a6f606ca07cc0a30769039e0e992790075032e06580e70d2a03b40a4862f0cee13bc01c86051e56375492385190776180c06b9497115d032e073869501da052407c80cb120503e607380ed029218bc33b84fd0071039e0e480ed02921aec556808d007219dc318865b0cb22aac51c8c0901464e846cb40cb8cb613ec33b40b382c24c0c0e240778ca60aaa02cc07700b100fe03b803e80db01dc065406180ee2c2202dc07722e900de5e98a27044e2d02001c5430ad619bc2618003003a00dc1d983c5112e3b8c2318cad01f207d41d98003003a0f1444b866f0ca6150c01b846323aa3144914944503d23b8c65680f9063203c494a860125360be4096810d068e183a01bc66f23aa31441d98003003a0f1444b8ee30a86194c21080e7054a0c0a001d1d5029200dc02d8d95078210ac137867f0006242427a88ee800705240018d95078a0ecc2a1944500da35bc23186530cde213c0ca88d680b7150c001944500da01840a4902d0876016c21b4061800606a491c40038006165c3c84003806e05242a1866f0b3a48a405981e900c2000c20f856a80c34a540e7400387ca4a549618d950842108c2a1859d0ca619fc21e83c500c2000c42780e781f203c409d4061810a40fc4a34037806e150c1328149288a40b4073903b035215ac02dc14900da35bc215903900b61cb481a405b8192120c02d83f10ae6052475e873f03b20afc42f8b4305e6020c7f5902100c23cfa0ecc3c10a86194c3378ee3072a06560a48194835305242a1944500da35bc0f484630ca6) (ReplayFast.packedGroup 6 0x1f549a4807b064e13d49df82fb15ea022c4c4400599d614b491740038006180465b8674800703dc0018861000a0d1408c800906b60d7c0f88001000e02b413540098042000407b837d006200240ed87428063075c0b2402180020d1c0eb819d01ee3e5a002c86105fa14bc301878506ee0dec001852d00420e5c002402183ae2044115923f02be468c1b4803100a610f2002c1a51de1000ea4b85450ca6066c00080a31ac206943c68e3900060fc4928805f000e0c8407b80050622065c4c480dd02063824a3a8488800706944ab88dd0a8a194c0018f3706da1a4c0d981168007146446a40018042000479b806703a604341a380a30076000c01c835b239a0ab409083b0800700d401d800100423cdc28c8347014619b41af9247000602c45944039806a00e4055800100423cdc03381c30146013a01dc0210626000201ac02100023cdc033810d0ffa0d1c338949709fa00ec0d28457006a0c8445d81ee80770084000949709fa19c41908021068e0dfc1b58384806b0004a4b802109fa03d43fe83470ca6106c24c826d11ba0a54348824480430004020856d00a20004010838d0076010402580350086077c0b180ab0ce215242a1806506be491c0518b291b7e3cf407980b7016a15c40f286390a1a054c0a740658002192c324805100420e34020804302c600cc41c812701fd01460008021071a00ec020811300970b1428f8841078e04e2020c03b000200841c6916f008246140094041a24a00ec0008021006a194c43881d50796012c28d934a8077000433880d1014600ec0a480cb248e1efc3019239222a070c8b78fcb012e0de201dc00100420e3401a865300760d041ad869308662e0485e403b800248e401080010a8a35a400085450081008601a80010ca600ec021802100a21514662941304fa429c11d923a80a300e400080a3008602ac010803b0386013e07b821c808300d4329804e80430004051803b038619c40a480ed06be491c0208065004200e46df81ad00a1008602180350002194c01d806510e208ec0104065800201041af80a3008600ec01a80651652030c0b840658a32491c1af80b7053244948b788570c9a4c6c44b404fa2de21c40739408808700d448281c922e500d601a8b31000100d60008035007644940008035007619b433586470c8a019428c931b010e01bc91d8163024e00e4055803b009e070c05186430ce203dc03c810128aa2e6c021406f800200d4037803a80cb000401a803b0c8605a407b917700c9021e8bb8e7c80df045c9c440658076070c0518671247602ac01c8051849e01e2021c671064203dc69581691dee35bc08780fc806b00043368643071a2f6401a81a506ee049c2b583c707960ef4089806f049204ea01ac0010c8615ac0008bd90682146c3218043006a13bc01c853908ce331201ac00117b2010c07b83410386028c336866b0cae190c01a86770f7e445434a8671039d010e00086430ad900d66818d2a8043449491d400986f607ba000c0010692465c0d180090836473c4f740098002465c14180d700120d841ad8730801319c40008d8700020d240a4866d06be491c8cb81a3035a072405c80b10836035c291834900ca1be404d8338800300240008021006a375405940358042000492386030b2209940eb40218042000401a80090506010c04886010c060364043803300a2146c4574051804219c434a80510b52273c5af8da7148a4ca45e44087801200d4010828300860004048860101b2180c1f8805f175e027c5348086813f146c75988ae81230a0c0218021000200d400483f100be02441a38baf1d1e044c5348087243a3acc04f907902c6049c4318030810f19c439d8087073e3b0c55e8db70b8503661f8805f0ce213bc282873b1d8644343b287630e261f1c95d8abd0f4902461418001006a002406b80910167036408985050775010e0008009094e17e480088890406035a000c043015600241f8805f000200e40598021162e048c2c881c30536008433882830e7619dc3df91150eba0b4c8868a9c816700d4004833706ce16443f780d901761cd40e84001808602ac01a800902c602cc0a4866d06be491c5948dbf0072048c14a80b50b22035c96987ad068e000429680b0816700d401080e5004202ac0048cc9050600e411a4043815600d4004804306be0084059803901ca3324141823481cb02ac0e040b3801217f424e81f4812f0adc34a835c808719ac3498043068e232406788788087010c34380090506035c04b849b1219025e14180d700861a1c6e3866b0d263b9c0048879093e357c7069301050602ac04b80088087371c01a8ee70156002414180d7008619d404bc03902861e943df869500a208241aa82e10b45010e6e3803320d20e04245852d04fe039201ac34106b600d4021866b1dce1a4c30080b2808700d400480431ada025c18480d719d6036204bc35b0682025a021c35b0682010c04bc1ef1209010e184803506b6350c12f80d6806b08f41a0835b1a16002401a85910086025c0ee8647073a42f204bc35b1a8622245798d2080870d6c1a0804309560572021c35b0682342c6a181dd0c8e34b473e40358012126c1a0835b1a16121c35b81dc801300d400483470086025c1ad8d0b03ba1adc04b803500120d1c021835b1a16077432390bd073a16420eec3650fad)) (q (ReplayFast.packedGroup 6 0xf5c2388368807703dc6218c95002a086464440278832103c6504025863a00949078c46804b0fdc2028c44802b00ec01280150caa009c1bd903d2176049408a8c5d187204c462c4027802a0214013808122621a143208e070066052400e8c94808700046da403b807602ec328865301b6037c156804f000206746368c3d008604f43e18c5e80a3194c32882c2809f194c408841b03ad010e3298655027a04c462c81b518cd00f6000819c807718ec14690268033067462f40098012006401d803d0085006601e85350075002601d91ef007643fc07085070032028c17781ab0ae6194433281271ac200240be870b0226216c52b8adf12fa0f6c567852525bd012e2b9817f0319010e87f850705ce038201ed1ef0077006405183ab076e0bbc0d58a8b0442269c01d8a23007a2e2400c8653173e0f6c59c8341067a2f645768b7b0116053201ec019007a151418a8b39151608844d382ef173e010c48881c322b21c2404984b701c1010e18a8b390076288c11089a715160edc17781ab16f65034020cc63003d00f65458315167200ec51183b705de06ac1c98bb0807708841db88b900762ce41a380191e6e026411e8519001a077201dc3470442269c54582ef00762ec400c8f3717b22e7c28c8b7b02de04245c4403b975e2e2411089a715160bbc00c816d173d00ae1a6942a804313a466f8de8801b000401e800d005600ec336866b0cca195c0039315152e000c020802100860d1405e4043952e2b045338cc11af21e2c15e86f314f200d48e78309053a065c0ce821e80431994335800715622b0413d8a8b0cda299c32b804b004202f453c82bd1af1010601e8665001a19b433580070056010411b8dad032e03dc25d40418cca003401e802b166201ec0c3403d801a00ac01d86651d66000498a86650cd6001c01e8ac10a7a2ac43368a670c76195c6b0825f12f229e415e8134807b199455d8ab10cda299c598825f12f229e41d682bd015e1d7c6e0400d80021994020802b001a4c543358007007619b432186471c7200f41f68eeb247205a41d08bdb038645dc086869b01ee0a4c38887631aba131c08486f1064a0314697403d8056003491c83f100be0104015800d0c86191c775816917b645dc01e869b01ee18ec015800d2422070c332803b0cda0a4c3888763008649345a940438c764844332866b000e19b4321816d09962622020c00d0c86340c006802b0cca19b4321863b0492049c91c81a906420b9409d403d84c245da006c02b001a17e487c802b001a3a8c332866b0056003432185f90bc2519c3368fb11fea00f498a80070076006435083cf07ba3f3c86290530afe1d6c97b805104f62bd2006c03d0cca19ac00380410032003401d83ed0a1a013a020c3f100be00f433293150cd6001c01d866d0cae18ec07b8107249a13d43ad804100862c6c593843115e9010e3b38715057223fc08f82e30b0213aa020c0f72396146c72993bf15b500f633293150cd6001c33682f7161500ae3358665000200f402081190076010402186650cda00043358007007a00ac98a86570c8e01940838c11180e018c35186b71781019600080f7249a472c3b0875b0f364bdc08e8b2715b608549ae40639616304460391bf147d013e27893848083013c02084a10d16188a020c66d000200f400c80430cca19ac003802b262a00ec32b86a10082014658d8193180d013e02186650cda00043358007007a00ac98a863b07e2013c02f80511636301c6c493ab229d014602586650cda000431d866b007a013c02193150076018c09f8875023a2bd426680510321018e335866500022124003404b894e18ec1a38889055e1a344b440438cca19b4000866b000e00f401593150076195c31d864714ce21345588ac115761c1c27b8a8b0096116c253804f00a2010c1a38889055e17ac2d24043952e11144f9807b03f6010c0db405183461a3c0fc404f9ac2048a025c6650cda0004383803d158219ac0038abb14ce169c2f6804b0d6e09dc4f9404b91ea161454b40418b5644d415c811d08ee2c2a01ec0a30cca19ac003803d186a150433280a308b619ac00393150cda2c9c97b870900824c2c52940418cca028c22d810d062d00f6332803d0082012c02786b713e5013e33293150cd6001c336804f0d6e280a027c5410cae0ae43d887af0f1e1e6c42c843f1a8a1adc51f80631445012e33286b714a101063328041182200ec336811d277e1c1a020c665262a19ac003866d0cae01045338abb0ab22a5a020c54100820ae43d8878f19ad010658a8eb515e900f633293150cd6001c051866d0cae191c01e8a6715760c34383854100822a5c2228cc303f6010e0ab90bd14f101062a08bd9071a0d044bc83ad0ffe29e201ec665262a19ac003866d0082047458a85ed1d6a2bd45ec86650cd6001c2a0866d071a0d044c4803d15b50106332866b020900ee332866d0cd600ec05180410002001c5528b0117ee0acc51a4041800219b43358665000e2a945808347056a023a01dc6650cda19ac0008007262a2a94580884917d900e600291ce8043190c3238020806b001477a402b8a7a1504615402195e21a346874009837207ca002c35b1a860d040d181a5000a0d9405d400583462184000800306b607240d283410c8a191c73e90bd02c200ac00b80a5000a36d4085815d0002) (q (ReplayFast.packedGroup 6 0x19e25e854d00cd005600a9332813b005413e4097802a2dba048c01504c5023e00a83b8810f0054438400b802a002a042c0150379020600a80e880fb00546bd4079802a029a039c0151d9901be00a874080db005483c4067802a393a032c0152911018e00a949080c300546f1405f802a03c202ac0151ca5014e00a864e80a30054857404991a2147c46280490a0a0a44282849b1525013e00a8688809b04fc5938b1b0f4e299a022c0151aa900ee5588103138900d63e18125097e137a012c0151ac1003e01286df001d0096000801500762aec0228b59057600d460b8a43039a00945e2805f074a013412e93b70ede30842d5858d000d01360128bc5006a305c1d2800f184616f424783a308c9011600a93f3001d00ee842800e806b2cc4007402783920c8401a4025801e1b8c00a8abb00be0fc40078be903fa421c52180251846028c60b81cd02f1009600a800f004a421c5218abb01ee2fa45ac805f004e0e3460b4027874e16f449c4025802a44740074011891e0022007c0110002003a00cc01504e500468f78010801f00540128019068e247c008835f011a017c067841b07e22494039800f013a0e02012c1c90021006600881c90032308c5ac80250146305a012c025000e290c55d80110292073403e40258032308c55680108033290c55d80110292017c0e48b59057600646ea8393184100660088abb0032052403483888023017c01280270076305c0088b151576011452180f70b7a0ae424992fd2742001c3848c210cd61c743008693069a0d6c5ac83e91cc5011601280270076305c0268b1515760d1c7418044809b004401280270076305c4e58abb17d21824776825d045a0e9c02f403b804e009455d8b150572272c00886090076290c12e8331029a001c0458bc5252a002403484ae8077004401380250ffa2f1402f89cb175e101c5f440258d2a004601380250076308c0088c1480770004012803b004e305c0138b1507c6001c0a3805f008b0d8c5e24025804e0004012403b804e000455d4027a1fe13bc92880090a0e009c4b78a5d15362a9c1258dc1023e03dc3b286c71b95009e01d90ff0a0e494400484ef004e2c0c4de8bd717fa0ae407b80a319de0e9c5fc4027804e00ec87f9251001213bc9df8b1301462c340e58178804f43fc2839251001213bc4d88af9049603dc08f8b1d004e1c4201dc6090141009e3628dca804b028c61140198b62171c0034015804a194c3428015008a075c18281b112a9005600a81010002194432a8db5004a1ba4a234015804a1a0c342865503120054342802704e2000432986510031009e3748025804a00543158053004e0134004803b0806103c20a8025009e12846524027809a009c01dc04d09de002401d8c4500ca313a01dc03b004a194c32a886e809b013402a8c4c809b013402880552362327a02ac025002a14ac315405180760024208852b1961013600486530caa01341e7806100aa013e00486530caa0f3c027404d80120134030805100ab102c1fc852b19490146004804f80c214ac028404d809a329c2958015191a1954329800900aa328c1c893090416013a02ac52d18de329401280150c4e3234063845500aa1824240909d0ea601b43488c96809b194c32a8009004a0ffc2508063009a01bc0338c7a80df194c1154067802a082c6474063802a323c329865507224c241058c7a80c3060420784031935014e253802480a3326c64e83ff188900ee01280150c550096012801500a231fc01d8c9280a300940288219010101460128c3f0076313a012c0150ca61a14328802502323ff40288c7d04d200f2028c0150ca61a140d78066809f31e463d4025809e018c02880250ca6165c6278caf1966015407b820b192a31f45258053037e45040378ca118ae32640308c68809f01440278c4e80c311740cc8060809f018c02880252802002421b8053009d018e02880151925014601280150d06194c3428063191e01e40d78053037e075c645847f18a601444c54079802a018c03c8c4080a7014c4b940638432009462580150d06194c342820d187a06bc4b981bf03ae014c23f8c3713163114028d47f08ba03b40284025802a009403180851882083461e408580c608640128063002a01e61098c7480cb10342088c4c80c7009400a8c4f1926013e1058c7c804f00248d88026804b013c012403b802a081c1008c40804b01e401d86530c7a18ec0318065004a02142d0847300de3162042c0790ca6194408c4025807601e40318065004a10e4329863d0c7619440428c47187211cc2d08087187d019600e80150ca618f431d86510caa046421385a100ca45040f4819f0175021e000857b000d02163288321023619540958131010e021408940878a6e3172042c0ed003a1a0c329863d0c761904328865508e63d3c21a85a1060e03bc1a580070fea2302031c06300f2009400a8425189a0864648406380f2007401286530ca202140318c39023204bc61d812709522492042c6530caa06d40a581450a5e317203cc0150d06194c3428c4f192601e411f8473010307fc6424079804a01e42128cb1028a313a03cc0250a5610e2037c0150ca61a140d782ed28fe019e4c581d680cb18f431d92ff150e1682031c6530caa06d2012c009004a194c11583e6809f014c00a86530d0a19540eb822b060a) (ReplayFast.packedGroup 6 0x1e643998e2700120cd428286910d1618b4655802b0962039c04b89150342043a023c4550016028c000883f008e0184800834706820fd404081e10012190c0038623026e1782023c019001e111400580a30002011c335800725b6047a023c00f00161a4c0238067066a0dcc7774067800e111409040478d2611542e7844f001e002c05187f7000200241d2844508aa075c01e8f9d1ec646c43c480671f461d441e9845f008e0ffc69941218146000408fc0092596364a00cc347009644dc1578487160e464496784ad052a02ea000c001003100ae000802a80530004014404d8002013201dc001007500c60008030823b000416b4037800200da03dc00100f5046e0008254822f00041a7411580021c6a086c0010665042e000872a82130004133410780020c6a082c001064d001e00080068207000422440ff8002505207ec001276103ce000931481e300041a940ef80024f92076c001119d03ae000884c81d3000440140e780022422072c00111dd038e0008be081c3000460940df80022d4a06ec001156103660008bba81af000457a40d38002289a065c001152d031e0008bc0818b00045ea40c38002232a05ec001135902e600089dc816f00044b040b5800229e2059c00114cd02be0008aa4815b000452940ab80022d02053c001142102960008b6a8143000456d409f80022d2a04dc001113502460008b26811b00044ca4087800228fa042c00113e5020e000897880e300044e2406b80022622032c001137501860008707004a276c03080f702060b4c38490ef07520004032806b0a323cdc528802513b61c1c1a081c91ada2f64592815726522f4a035c0010e0e00944ed80f700c2040c16987110ec62fd46e08c1080c300043838061038e2942030c00100d62da40328f370a32079c030406b8002019405180250e0e0d6c0e38a51067e028411e87d680cb000400c81e707de0004383802500ca2da40e48b2507c6001c11e807c80cb000401287070646456438490ef07510186000800f0e0e00944ed83db17e9017e87790d480b70004041801d07c2226a00ad31b0029012e28e8050808313c4004402b89ba12c43228029001d006600c802b13a2148c1a4804e8057301c00784b700562d8456080f705fd00ae0208a47005630b4560802103922f2c58d814d0116016a020c0170033016c5e580f7005630b456081030032291c0458041029a2c6a020ca47179600ac6168ac103922d84020915e80332b0408180f70096017c00c8b6080bf2b04498915f0e1243bc27e8efc80972b0458d834712620c8402580070cea106c75d405b804a2742015c02b0d762c6c02f8a47158224c42c381d7180e0ae407b933b0e121c542fc86631026001c0dd81e30316069c7c1834d092e190c2f094671ef613942be92f68057017c5238ac11856301c0308b6108020aec01289d101ee4cec02d8709000e1c740158dc680b7197c2a08ac10576291c496858726761cbc0b981330e1e1c2414f82a10bde05640ad87010f362c8c02d82590bb212e43a5808b088d018602f8a4706b600840e48dc7179600140128b1b000e473c4e882a92486022c2c381d7099d017e00c82af208a023458d8ac116c201444988c2b180e204c00385410a322fb4006818300be1c240e180f725e9017e37d82251aea0aec1238085046212c49d5872106560d3469080d30175011628e8044805f1cd48e740299b8e1a4c00385eb16e100661ad8931039208f400c800f1636001c5e580051a4230b404c8559185500861a0806c803700045fb40178a360142005d0ff0a160024359800b002e2084010801721fe142c05383e7005e006c1cc91010cca07540758de700c2440a010c01700161acc87f850b00122084010802907cd008625a80bb01aa005c00590ff0a5a1acc28580090a0e029c41083ed07ce00bc016801b255e02b40c280a503aa4dca00bd0ff0a16206400b84b519fd005e87f850b1e3e002c010852d0d66002428380a701f6019402f87ab1c66005c00d80ad089a06143708cb91906254a032d0ff0a163d5202fc05f00ca10241f98e191f4e09448074065815602bc1fe8e1504a23e8202fc05f00ca0fdc8038f9f04a2384a032d0171f520944710405f9c2e40341288fa4801743fc285850700420f3c053805f016a019489691250015019605a83cf07a201ac023800b81461994038800b016e440202fd0ff0a16141c010860d017643fc29680210a16141c29294830cca4dac25a8ee725be1f6c13c806500d603aa010c6b3014e008405a802500be485c84f805f004202d4359880f07360d8444a405f804a43fc359850b0a4a0024053909508ea45142bc40538dca1f2a010d0ff0a0e1acc285880f0a5a199405d80210136446c9f18f391dc20e4402f8185013e3be4910854500a5017e6fe86b50a8a017a010c08721fe141c08986b30a16002405381d701220294310802113660d442e28238814b075c08980a513660d442e28fa91a6e102c7d04091845e01b2043c0b322020f2c87f80a30a0e029c33282b10122002c05b808703a902de91c80eb06de2ca2059d0ff0d66142c00480a7212a36548a288fa8163073416940af9f36094470840ad9aca447c2cc8160815740241fe9002814f43fc2928050814b029411480e319c102961c78ce481430d0c1b2409f830a447c9108d3d07a9)))) (q (q (ReplayFast.packedGroup 6 0x38fa016c085001e116c01680ef0066018435c879d0ef20e34288815b010500ce00780af01de003419183fb0a8a00bc21f8d81098201ca017c00f0a1e1dd43bd875f0db20e34004808301ba132488c84ef1c6a0102016c085001e116c02480dd096e197c040809709ce1da43cb86b90b120182014c0d3018a032c03180aa804744947794019802200b41a3802304d23cdc0148ced08fa00340fb85290031008e1a3802d19da106a00cc011005200b41a382ad04d2008c0678057076609c404a87fd00963aec676847d02c6113400c82eb0226014c2b64019855a3aec18480cf005200441a3802d19da11f43fe804b0062000c00c869111ba0182011c02900220d1c0168ced08fa015401181a5114202ec119817a805b00441a3883f001a3cdc00780030386012c3fe80070012023c07b852905a6016c07780310e123ad48778061292e00b2014c007014600a40088347107e00340018f37001e012c00485290a4e00bc07a803300cd00be1a3802f08360a9c34094970c0e491a017c38507020c24348802f00b500c6001800f009603b405e80d9022a008c1ed80aa8053012c16340118022005c08c80070002002401481cb01ee01d2014c119002200f40eb808508b603dc1518031077e0dd403640118002004400380f7001233440014011823201340048001000e14f408c803d1cbe03dc02387830f52075c01c8075010a0a8c30f83bf0022456c01440758a7a1e9c023404d8bd6491c07b83210061011e056807508b500e608c803d094900a69288119001203dc01e80311cde0dec3e18e9a8007012c00140198012003c01c84450032011c384819b21de0134289802900e101d60e691ab01610136004800f239e34449448018806b003c00080f7001212dc01a806b009a22a40038037014100d600784b705723ccc33187090e2a492c34c910b000e14fc01a406f84be35b202dc0b9014a2e140704059816e029c5c28086809f01f430b86190092126c0898e868033006416640478e121c4487786d720da037c88c80708077003445d8a1f017500d639e806080670d041ac937102f500b600783470a1e106c21f8f210701008e006823d239e0d6c04c82a71651002600480250016010a008c45b0022032a004c00500120404016944700460ba40258242805b002402788230202146401680f1024e00d4296812d285203ec20987eb070a2b5c0194035852e04ea016c009009e04040e4835f248e19b40a488230a321e4405482c1053207b46ea858f0b3e01e402d867501760e0c06d812c8013013c41181010a3200240d281a306e20ddc1bd80470076025c29685f309c248bc197833b00ea1914324864d00f2222c1908307053202ec74b88ad1baa040a004c101104602cc02785190a56002409290c9024e00b4178803507ce50a4037813d00b201e40618d8a80b304f417682f1020201e40618d991a2a0ebc6a580cd090605ac0c780590db5030e05180c10a86001a037d42900de3da47b980c31a4501be03780f30212349a037cd1f01ae3db2004c101016614ac02781111a821914326806f022e11b409084b301ce002468f4121827a04a467b800919f1045e027810102223504326864500de192441180b30a5603ec78f944701e215bc08b8001025201f47808f0b00123c1a08bc56f000201f47b98f6700123db2088c04f2852040402791b1016614ac236844b01ae042410240b38a32138429c912329260502027c04f0202201c3248645042214141e180b3034a01e484c813a8167201c25f85050422146429c842d024a04b2027c101100e12fc28282110a32013c29c8125085a0502027c51906ee013a023c37110461b3419040339046000408b8101007603dc28c838300aa0d341b0835f02c600cc0938143025a3c7c03e84950106023403587930e2e351a017cead1d1618547584003801e005c065802f016a020c075815b00a21464057800d02221c1c27e811f000e03ac27e80b3005e02d4001834708360e041a6948f0e421c64023411f9a0e027604e844c82230d1c002845b005e02d4075844526da1ddc3bd879b0e4e2164003867508360e041a6835f291e02ca087c3f1092100261f9800882130ff400440f387fe0022073c40b0011035e20b800881871014004406980d20022051c5b90011025e27c800881030f74004407d8b7a0022033c0050fad018e07b8392806f08f401b404781ee2b2a01fc66b065900de2f1807c805f0d0c03680cb005e0184002845b001e08f400385ed0f421e743bc8108805f03ac04c402b809200242de8d69000100a60ad80de803b034c05580cb039a456438787090f361c7415d83c880330aec15c80a0800b001403687ef068a464487c855b01aa22c2002c0190016028c000834500c214fc00e800f0186032c06980c7000a02ac01b8029029200fa014c0ab096e073429f80d70cc64eac8df8b230dfe1c24129821703890016005801d01da0014017401d88aa00ac006801d0bf2059c24b821b00320d6c031401d8056002c0518001001e018429f844501e6143c3ba8733003a002471387df0222001a00ec00f00160184222802b01e600a428787750e66028c000801d0d4a38b40e580ae803b129c00e87f28053002c0078061005600340798691005100ae007800b0146000428c80470bd617fc2fe85f9000e018429e84451402) (ReplayFast.packedGroup 5 0x660028003018a003c22d801f0012012c00c810b017200dc0b78060800700140138061003a0d1c001883f003200a40768675006100a6002801900960024007801f005a00a40a4835f07b6033c0748924805b019407b816e8053003c00f802901ee0f6a014c04b00e24efc035401d81ee0074013801f00c2003c004802d044e00a40658033010601ec19486d50e021e6c12b861320f500ce030801f044e0c8c28e81a3054600cc3cf870504ae02242844033801e018401480cb088a007c11383230d7241ec00385eb0cd64e0c0ef844f1fd20dbc7f14029803e089c004800f064600148af82dd0e1e0d343cd86b9000e4e0c2f5907b005100b6004800f003e001404280d3005a457c222870f0e121e6c87785d30c66143a00ec01f0646009c0308005000203dc007800900220094335801d041e02140b780b6804f03dc013801f000a000c01b8018804f009c00f8323000a003c004915f0e1e1c2438887010d3e43bc36b8037000e00445988033248e17ac0208059065201c415181c70b66187c836845904b500ce598800f003e0104019803f012612dc0434041817a0654063403f8012003c1948032806f0024191866b0c0222ac2a58dd5069a0b74112809d0bd1009e00f8323000a009c008866b1baa047a013c009001e007c598808300f6056c0ba80dd00be1b3a00fc027006e001405280ab016a029c08d82a3038e007c003811d0b66003c004924705a617ac06f870f0e1212dc380869f21de143c12d84590c3d007e05380b5038e001405282a30236026c004867505a61c3c380801f04b60234044858a806f00dc04d8005068e006433a841b070a28541c04037808a001401b80188073005c01e4033800a0432017c02f001e491c004800501c2024425b86630066001c4068061166202e40ad808b01261b3c0ba4033801200149c180d1069a01840858574805f115415d92470012003c0028323000200440e6866b27060b441a6870f0e121e6c38e917106560184112809d0de900b600785eb001200b4003938301a20d34030844501ee0aec16e82cd044e1c2416f8086805b17ac2f6806121b2089446e843f001e491c598810d08aa056c308893d0e461c943a7877908c2145425b81048057155c22d8085064600ac016820f00c100b602483fb07ce00fc008402b815e155c075800f001200440ec8ee70cea353406e84ef221a1d6c87790d502ae056c37c808280470214191845b005a001c94a8543005e29d4015802303860a8c1f3803f00c2478c37f80690dde088a017c323005a001c335800f015e03bc017843f1a0e03fc0ef85430cd6003c191838d0012020c03b816302b6)) (q (ReplayFast.packedGroup 4 0x2d200bc02300560002007c01700050036002800308b6006c07b8021014a472c0704007804a0074007800701ee037c07183db00e1001e0128003001a126c00780ef000e03dc0218113002e007400f8bd900320194454809e803f000c00b800f01ee007402c800500b6000401c8011006a075c0588dd51cd61c3c03086170501007601080028033000c24d800f0a3603dc002924d0f9a4bbc3b08765087e18d43c387131a8a390c37b847b05a6000406a83a101fa013c2af400d800e143400680430226000c28d850d10ee01a4671400d800600346a684a30692465c01d400d801a001c0d1850d0086044c2978eab00324984671401981ae3aba006c1a30a5a000c24d819b001e001c002804302263aac00c800d0035006607b8455239649343e6875b0eca10fc24090ef0d8e1b643898d4521aa05440aa8001019202c408787550d921aa47a280bf02ed003600380430006126c0898eab001a03943a1861d1d11001e07b800309de35cc27a800f04ea03940cd81a300860194a3a8dbb013e055c00b806e8007001400180c5001e007c22d82bb01c212dc00c80ad000e02e4045815b0a6200bc004817500c2180436780930021001e0048b31000a000c0708019015a003c25b801f08b60aec062800101ee03f4058807f0e2601843be8037000d) (q (ReplayFast.packedGroup 2 0x34001800f000a007400040058cd6150c1c680f900250006004800f00c2000c003851f00a200f4000800500920304716878b0e26003433581df03ae3e2407f805d020d003e001800700921744006c00d000e000c6b4851f078e09043248643002a15c2006c0050021001e0068609001e001c0018017003a) (ReplayFast.packedGroup 0 0xb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32656 : (runProg 6 (evenMask 217) (s32656,get4 s32656 0) p32656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h90 h96 h111 h112 h116 h118 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s32656 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,Z7699,(R u1 Z5 1)⟩,⟨(R u20 Z977 20),Z5219,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1826,(R Z5802 u107 107),Z1826,Z1826⟩,⟨(R u127 Z2862 127),Z6978,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5355 u90 90) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6410,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7114,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4610 u107 107),Z440,Z440⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨(R u12 Z2258 12),(R Z6762 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3531,(R Z7270 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z695,(R Z4957 u107 107),Z695,Z695⟩,⟨(R (R u96 Z1656 96) u128 128),Z5666,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2629,Z6859,Z2629,Z2629⟩,⟨Z3775,(R Z7499 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4260 u90 90),(R Z7739 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z994 20),Z5255,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1846,(R Z5833 u109 109),Z1846,Z1846⟩,⟨Z2914,(R Z7029 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z293,Z4476,Z293,Z293⟩,⟨(R u20 Z1194 20),(R Z5378 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u112 Z2070 112),(R Z6622 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3337,Z7153,Z3337,Z3337⟩⟩,⟨⟨Z519,Z4674,Z519,Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5501,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6787,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,Z7314,Z3593,Z3593⟩⟩,⟨⟨(R u112 Z799 112),Z4997,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z6884,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3821,(R Z7544 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4301 u90 90),Z7770,(R u65 Z62 65)⟩,⟨Z1072,(R Z5289 u109 109),Z1072,Z1072⟩,⟨Z1873,Z5986,Z1873,Z1873⟩,⟨(R u121 Z2953 121),Z7057,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4532,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5406 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6719,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3428,Z7189,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z559 12),Z4711,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5540,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u57 Z2518 57),Z6809,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z7364,Z3647,Z3647⟩⟩,⟨⟨Z859,(R Z5025 u107 107),Z859,Z859⟩,⟨Z1752,(R Z5723 u107 107),Z1752,Z1752⟩,⟨Z2680,Z6901,Z2680,Z2680⟩,⟨Z3860,Z7591,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4352,(R Z7817 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R Z5322 u90 90),Z1107,Z1107⟩,⟨(R (R Z1948 u46 46) u54 54),Z6130,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7077,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4574,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1364,(R Z5445 u107 107),Z1364,Z1364⟩,⟨Z2188,Z6743,Z2188,Z2188⟩,⟨Z3472,Z7228,Z3472,Z3472⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4935,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5575,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6837 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3712,(R Z7451 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z917,(R Z5194 u90 90),Z917,Z917⟩,⟨Z1788,(R Z5759 u107 107),Z1788,Z1788⟩,⟨(R (R Z2766 u118 118) u125 125),Z6934,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4068,(R Z7628 u116 116),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4208,(R Z7710 u116 116),(R u1 Z13 1)⟩,⟨(R u20 Z981 20),(R Z5227 u109 109),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1830,(R Z5807 u107 107),Z1830,Z1830⟩,⟨Z2878,(R Z6990 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z247,Z4403,Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5360 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z6494,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7124,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z459,(R Z4616 u107 107),Z459,Z459⟩,⟨Z1394,(R Z5478 u107 107),Z1394,Z1394⟩,⟨Z2282,Z6769,Z2282,Z2282⟩,⟨Z3563,(R Z7281 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z702,Z4964,Z702,Z702⟩,⟨(R u1 Z1663 1),Z5670,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6865,Z2635,Z2635⟩,⟨Z3782,(R Z7510 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4275 u90 90),Z7749,(R u65 Z30 65)⟩,⟨Z1044,(R Z5268 u107 107),Z1044,Z1044⟩,⟨Z1853,Z5857,Z1853,Z1853⟩,⟨(R (R Z2929 u116 116) u128 128),Z7040,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z297,Z4492,Z297,Z297⟩,⟨Z1212,(R (R Z5384 u90 90) u107 107),Z1212,Z1212⟩,⟨(R u112 Z2074 112),(R Z6646 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3373,(R Z7161 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z547 12),Z4683,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1464,Z5521,Z1464,Z1464⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6793,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3608,Z7323,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z814 1),Z5002,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5698,Z1729,Z1729⟩,⟨Z2668,Z6888,Z2668,Z2668⟩,⟨Z3827,(R Z7559 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4306 u90 90),(R Z7785 u116 116),(R u65 Z66 65)⟩,⟨Z1076,Z5303,Z1076,Z1076⟩,⟨Z1894,Z6006,Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z7061,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4544,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),(R Z5412 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6731,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3443,Z7197,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z563 12),Z4723,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5548,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2542 121),Z6814,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,(R Z7386 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z877 20),(R Z5033 u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1756,Z5740,Z1756,Z1756⟩,⟨(R u20 Z2684 20),(R Z6915 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3864,Z7596,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4356,(R Z7838 u116 116),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1124 u118 118),(R Z5328 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1952,(R Z6226 u116 116),Z1952,Z1952⟩,⟨(R u121 Z3048 121),Z7089,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4580,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,Z5450,Z1372,Z1372⟩,⟨(R Z2212 u47 47),Z6749,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3503,Z7241,Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z4941 u90 90),Z652,Z652⟩,⟨(R u96 Z1633 96),Z5582,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2596,Z6842,Z2596,Z2596⟩,⟨Z3718,Z7469,Z3718,Z3718⟩⟩,⟨⟨Z961,(R (R Z5199 u90 90) u107 107),Z961,Z961⟩,⟨(R Z1814 u103 103),(R Z5766 u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2771 u125 125),Z6939,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4083,Z7646,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4232,Z7718,(R u1 Z18 1)⟩,⟨(R u20 Z985 20),Z5233,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1834,(R Z5812 u107 107),Z1834,Z1834⟩,⟨(R u64 Z2886 64),Z7009,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z270,Z4410,Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5368 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u48 48),Z6518,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7133,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4631 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5484 u109 109),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6774,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3569,Z7295,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),Z4973,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5676 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6870,Z2655,Z2655⟩,⟨Z3789,(R Z7520 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4283 u90 90) u109 109),Z7754,(R u65 Z34 65)⟩,⟨Z1050,Z5273,Z1050,Z1050⟩,⟨Z1862,Z5864,Z1862,Z1862⟩,⟨(R u57 Z2941 57),Z7044,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4502,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R (R Z5388 u90 90) u107 107),Z1224,Z1224⟩,⟨Z2083,(R Z6694 u116 116),Z2083,Z2083⟩,⟨Z3382,(R Z7172 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z551 12),Z4688,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1473 u61 61),Z5526,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u112 Z2491 112),Z6799,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3613,(R Z7341 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R Z5013 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z5703,Z1740,Z1740⟩,⟨Z2672,Z6892,Z2672,Z2672⟩,⟨Z3835,Z7572,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4322,(R Z7801 u116 116),(R u65 Z70 65)⟩,⟨Z1088,Z5308,Z1088,Z1088⟩,⟨(R Z1922 u109 109),Z6030,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7069,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4554 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5420,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2164,Z6735,Z2164,Z2164⟩,⟨Z3452,Z7209,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z569 12),Z4925,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5556 u107 107),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2550 121),Z6819,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3677,(R Z7409 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z897,Z5045,Z897,Z897⟩,⟨Z1760,Z5747,Z1760,Z1760⟩,⟨Z2735,Z6922,Z2735,Z2735⟩,⟨Z3881,Z7606,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4362,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1128 u118 118),(R (R Z5332 u90 90) u109 109),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1963,(R Z6342 u116 116),Z1963,Z1963⟩,⟨Z3071,Z7096,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4590 u107 107) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,Z5460,Z1377,Z1377⟩,⟨Z2244,Z6753,Z2244,Z2244⟩,⟨Z3512,Z7249,Z3512,Z3512⟩⟩,⟨⟨Z663,(R Z4946 u90 90),Z663,Z663⟩,⟨(R u96 Z1638 96),(R Z5655 u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6849,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3733,(R Z7477 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z968 u84 84),(R Z5205 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1818,Z5781,Z1818,Z1818⟩,⟨Z2848,Z6953,Z2848,Z2848⟩,⟨Z4100,(R Z7665 u116 116),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4244,(R Z7728 u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z989 20),(R Z5250 u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1838,(R Z5828 u109 109),Z1838,Z1838⟩,⟨(R u64 Z2896 64),(R Z7020 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z287,Z4415,Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u48 48),(R Z6594 u116 116),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3321,(R Z7143 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4639 u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u20 Z1409 20),Z5496,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6780,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3575,Z7300,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),Z4992,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5682 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6876 u116 116),Z2659,Z2659⟩,⟨Z3805,Z7533,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4295 u90 90),(R Z7761 u116 116),(R u1 Z40 1)⟩,⟨Z1058,(R Z5280 u107 107),Z1058,Z1058⟩,⟨(R Z1868 u116 116),Z5958,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7051 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4508,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R Z5394 u90 90) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z6715,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,Z7178,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z555 12),Z4699,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1496 u125 125),Z5530,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6805,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3635,Z7356,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),Z5018,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z5714,Z1746,Z1746⟩,⟨(R u20 Z2676 20),Z6896,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3841,(R Z7586 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4336 u107 107),Z7807,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5317 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,Z6102,Z1928,Z1928⟩,⟨(R u57 Z3020 57),Z7073,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4567,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1347,Z5428,Z1347,Z1347⟩,⟨Z2180,Z6739,Z2180,Z2180⟩,⟨Z3458,Z7220,Z3458,Z3458⟩⟩,⟨⟨Z602,(R Z4929 u109 109),Z602,Z602⟩,⟨(R u96 Z1581 96),(R Z5564 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2563,Z6829,Z2563,Z2563⟩,⟨Z3696,(R Z7421 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R Z913 u84 84),Z5051,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1764,(R Z5755 u107 107),Z1764,Z1764⟩,⟨(R (R Z2744 u54 54) u61 61),Z6926,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4059 u90 90),(R Z7616 u116 116),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4376,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5338 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1973 u118 118),Z6374,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7105 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4600 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5465 u109 109),Z1384,Z1384⟩,⟨(R u12 Z2251 12),Z6757,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3522,Z7259,Z3522,Z3522⟩⟩,⟨⟨Z682,(R Z4950 u90 90),Z682,Z682⟩,⟨(R u96 Z1646 96),Z5660,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2620,(R Z6854 u116 116),Z2620,Z2620⟩,⟨Z3739,Z7491,Z3739,Z3739⟩⟩,⟨⟨(R u20 Z973 20),Z5212,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1822,(R (R Z5790 u107 107) u109 109),Z1822,Z1822⟩,⟨(R u127 Z2853 127),Z6965,(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨Z4110,(R Z7676 u116 116),Z4110,Z4110⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,Z7705,(R u1 Z6 1)⟩,⟨(R u20 Z978 20),Z5220,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1827,(R Z5803 u107 107),Z1827,Z1827⟩,⟨(R u127 Z2866 127),(R Z6980 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4391 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5357 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6422,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3205 126),Z7118,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4612 u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1391,(R (R Z5473 u107 107) u109 109),Z1391,Z1391⟩,⟨(R u12 Z2262 12),Z6763,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3533,Z7273,Z3533,Z3533⟩⟩,⟨⟨Z696,Z4961,Z696,Z696⟩,⟨(R (R u96 Z1657 96) u128 128),Z5667,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2630,(R Z6861 u116 116),Z2630,Z2630⟩,⟨Z3776,Z7500,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4266 u90 90),Z7742,(R u65 Z27 65)⟩,⟨(R u20 Z996 20),Z5256,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1848,(R Z5835 u109 109),Z1848,Z1848⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7032 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z294,(R Z4478 u107 107),Z294,Z294⟩,⟨(R u20 Z1195 20),(R Z5379 u90 90),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u112 Z2071 112),Z6630,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3339,Z7154,Z3339,Z3339⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4675,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1447,Z5503,Z1447,Z1447⟩,⟨(R u126 Z2394 126),Z6788,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3594,(R Z7318 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u112 (R u96 Z800 96) 112),Z4998,(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1723,Z5694,Z1723,Z1723⟩,⟨(R Z2664 u116 116),Z6885,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,Z7546,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4302 u90 90),(R Z7774 u116 116),(R u65 Z63 65)⟩,⟨Z1073,(R Z5290 u109 109),Z1073,Z1073⟩,⟨Z1876,Z5990,Z1876,Z1876⟩,⟨(R u121 Z2955 121),Z7058,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4534,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5408 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6720,Z2136,Z2136⟩,⟨Z3433,Z7192,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z560 12),Z4712,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u126 Z1535 126),(R Z5542 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),Z6811,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R Z7375 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z864,(R Z5026 u107 107),Z864,Z864⟩,⟨Z1753,(R Z5729 u109 109),Z1753,Z1753⟩,⟨(R u20 Z2681 20),Z6909,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3861,Z7592,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4353,Z7823,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5323 u90 90),Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z6146,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z7078,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4575,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1365,(R Z5446 u109 109),Z1365,Z1365⟩,⟨Z2198,Z6744,Z2198,Z2198⟩,⟨Z3473,Z7232,Z3473,Z3473⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4937 u90 90),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u127 Z1592 127),Z5578,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2584 u58 58),Z6838,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3713,Z7455,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z926 20),(R Z5196 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1790,(R Z5762 u109 109),Z1790,Z1790⟩,⟨(R (R Z2767 u118 118) u125 125),Z6936,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4074,Z7637,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4216,Z7712,(R u1 Z14 1)⟩,⟨(R u20 Z982 20),Z5229,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1831,(R Z5808 u107 107),Z1831,Z1831⟩,⟨(R u64 Z2883 64),Z6995,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z267,Z4404,Z267,Z267⟩,⟨(R u71 Z1161 71),(R Z5361 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z6502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7126 u116 116),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z473,(R Z4627 u109 109),Z473,Z473⟩,⟨(R u20 Z1396 20),(R Z5479 u107 107),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u112 Z2285 112),Z6770,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3564,(R Z7285 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z703,Z4967,Z703,Z703⟩,⟨(R u1 Z1666 1),(R (R Z5672 u107 107) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,(R Z6867 u116 116),Z2637,Z2637⟩,⟨Z3783,Z7512,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4276 u90 90),Z7750,(R u65 Z31 65)⟩,⟨Z1046,(R Z5269 u109 109),Z1046,Z1046⟩,⟨Z1855,Z5858,Z1855,Z1855⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7041,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z298,Z4494,Z298,Z298⟩,⟨(R u96 Z1217 96),(R (R Z5385 u90 90) u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2075,Z6650,Z2075,Z2075⟩,⟨Z3376,Z7163,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z548 12),Z4684,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5522,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6794,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3609,Z7326,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z817 1),Z5009,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,Z5699,Z1734,Z1734⟩,⟨Z2669,Z6889,Z2669,Z2669⟩,⟨Z3829,(R Z7562 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4307 u90 90),(R Z7792 u116 116),(R u65 Z67 65)⟩,⟨Z1077,Z5304,Z1077,Z1077⟩,⟨Z1903,Z6010,Z1903,Z1903⟩,⟨(R u121 Z2962 121),Z7062,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4545,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5413 u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z6732,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3446,Z7198,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z564 12),Z4724,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1546 126),Z5549,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),(R Z6816 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,(R Z7390 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z879 20),(R Z5034 u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1757,Z5741,Z1757,Z1757⟩,⟨(R u20 Z2685 20),Z6918,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3866,Z7599,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4358,(R Z7844 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1125 u118 118),(R Z5329 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1955,Z6238,Z1955,Z1955⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7090,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4582,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z5451,Z1373,Z1373⟩,⟨Z2213,Z6750,Z2213,Z2213⟩,⟨Z3505,Z7242,Z3505,Z3505⟩⟩,⟨⟨Z653,(R Z4942 u90 90),Z653,Z653⟩,⟨(R u96 Z1634 96),Z5584,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6843,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3719,Z7470,Z3719,Z3719⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5200 u90 90) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1815 u107 107),Z5776,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,Z6940,Z2825,Z2825⟩,⟨Z4084,(R Z7650 u116 116),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4235,Z7719,(R u65 Z19 65)⟩,⟨(R u20 Z986 20),Z5247,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1835,(R Z5814 u107 107),Z1835,Z1835⟩,⟨(R u64 Z2887 64),Z7011,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z271,Z4411,Z271,Z271⟩,⟨(R u71 Z1169 71),(R Z5369 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,(R Z6526 u116 116),Z2053,Z2053⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7135 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4635 u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u20 Z1403 20),(R Z5485 u109 109),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6775,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3570,Z7297,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),Z4976,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5677 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z6872 u116 116),Z2656,Z2656⟩,⟨Z3792,Z7521,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4284 u90 90) u109 109),Z7755,Z35⟩,⟨Z1051,Z5274,Z1051,Z1051⟩,⟨(R Z1865 u116 116),Z5866,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2945 57),Z7045,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4504,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1228 96),(R (R Z5391 u90 90) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2086 57),(R Z6710 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3384,Z7173,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z552 12),Z4694,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1487,Z5527,Z1487,Z1487⟩,⟨(R u112 Z2493 112),Z6800,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3620,Z7347,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),Z5015,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z5705,Z1741,Z1741⟩,⟨(R u20 Z2673 20),Z6893,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3837,Z7578,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4328,Z7802,(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5310,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1923 u103 103) u109 109),Z6058,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7070,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4558 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5421,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2173,Z6736,Z2173,Z2173⟩,⟨Z3454,Z7211,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z570 12),Z4926,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5557 u107 107),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2551 121),Z6822,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,Z7413,Z3689,Z3689⟩⟩,⟨⟨Z909,Z5047,Z909,Z909⟩,⟨Z1761,Z5748,Z1761,Z1761⟩,⟨(R (R Z2740 u54 54) u61 61),Z6923,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3955,(R Z7610 u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4363,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R Z5334 u90 90),Z1129,Z1129⟩,⟨Z1965,Z6354,Z1965,Z1965⟩,⟨(R u64 Z3088 64),Z7097,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4591 u107 107) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z5461,Z1378,Z1378⟩,⟨Z2245,Z6754,Z2245,Z2245⟩,⟨Z3515,Z7251,Z3515,Z3515⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4947 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1640 96),Z5657,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2613,Z6850,Z2613,Z2613⟩,⟨Z3735,(R Z7481 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z969,(R Z5206 u90 90),Z969,Z969⟩,⟨Z1819,Z5783,Z1819,Z1819⟩,⟨(R Z2850 u63 63),Z6955,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4103,Z7667,Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4247,(R Z7732 u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z990 20),Z5252,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1843,(R Z5829 u109 109),Z1843,Z1843⟩,⟨Z2897,Z7022,Z2897,Z2897⟩⟩,⟨⟨Z288,Z4416,Z288,Z288⟩,⟨(R u71 Z1175 71),(R (R Z5374 u90 90) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 Z2067 112),Z6602,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z4640 u109 109),Z493,Z493⟩,⟨(R u12 Z1410 12),Z5497,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6783,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3579,Z7301,Z3579,Z3579⟩⟩,⟨⟨Z758,(R Z4993 u107 107),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5683 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),(R Z6879 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3806,Z7539,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4296 u90 90),(R Z7764 u116 116),(R u1 Z41 1)⟩,⟨Z1064,(R Z5281 u107 107),Z1064,Z1064⟩,⟨(R Z1869 u116 116),Z5962,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2949 121),Z7054,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4514,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z5395 u90 90) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z6716,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3390,Z7182,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z556 12),Z4700,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1497 u125 125),Z5532,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,Z6806,Z2507,Z2507⟩,⟨Z3642,Z7357,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,Z5715,Z1749,Z1749⟩,⟨Z2677,Z6897,Z2677,Z2677⟩,⟨Z3854,Z7588,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4340 u109 109),Z7808,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5318 u90 90) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,Z6106,Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z7074,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4570,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1349,Z5429,Z1349,Z1349⟩,⟨Z2183,Z6740,Z2183,Z2183⟩,⟨Z3469,Z7221,Z3469,Z3469⟩⟩,⟨⟨Z609,Z4931,Z609,Z609⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5572,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2570,Z6832,Z2570,Z2570⟩,⟨Z3707,Z7428,Z3707,Z3707⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5052,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1765,(R Z5756 u107 107),Z1765,Z1765⟩,⟨(R Z2745 u61 61),Z6927,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4060 u90 90),Z7618,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4380,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5352 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1974 u118 118),Z6382,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7107,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4602 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,Z5468,Z1387,Z1387⟩,⟨(R u12 Z2252 12),Z6758,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3524,Z7261,Z3524,Z3524⟩⟩,⟨⟨Z689,Z4952,Z689,Z689⟩,⟨(R u96 Z1649 96),Z5661,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2623,Z6856,Z2623,Z2623⟩,⟨Z3741,Z7494,Z3741,Z3741⟩⟩,⟨⟨(R u20 Z974 20),(R Z5213 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1823,(R (R Z5791 u107 107) u109 109),Z1823,Z1823⟩,⟨Z2855,(R Z6969 u116 116),Z2855,Z2855⟩,⟨Z4111,(R Z7683 u116 116),Z4111,Z4111⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4196,Z7706,(R u1 Z7 1)⟩,⟨(R u20 Z979 20),Z5223,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1828,(R Z5804 u107 107),Z1828,Z1828⟩,⟨(R u127 Z2869 127),Z6986,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4392 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5358 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6442 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),Z7122,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4614 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1392,(R Z5475 u107 107),Z1392,Z1392⟩,⟨(R u112 Z2279 112),Z6764,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3534,Z7274,Z3534,Z3534⟩⟩,⟨⟨Z699,Z4962,Z699,Z699⟩,⟨(R (R u96 Z1658 96) u128 128),Z5668,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2632,Z6863,Z2632,Z2632⟩,⟨Z3778,Z7506,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4268 u90 90),(R Z7746 u116 116),(R u65 Z28 65)⟩,⟨Z1023,Z5265,Z1023,Z1023⟩,⟨Z1849,Z5854,Z1849,Z1849⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7037,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z295,(R Z4480 u107 107),Z295,Z295⟩,⟨(R Z1206 u32 32),(R Z5380 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2072,Z6634,Z2072,Z2072⟩,⟨Z3341,(R Z7156 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4676,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1459,Z5504,Z1459,Z1459⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6789,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3595,Z7320,Z3595,Z3595⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4999,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1724,Z5695,Z1724,Z1724⟩,⟨Z2665,Z6886,Z2665,Z2665⟩,⟨Z3824,Z7547,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4303 u90 90),Z7776,(R u65 Z64 65)⟩,⟨Z1074,Z5300,Z1074,Z1074⟩,⟨Z1879,Z5998,Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z7059,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4535,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z5409 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6725,Z2151,Z2151⟩,⟨Z3437,Z7194,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z561 12),Z4715,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1536 126),(R Z5543 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2538 121),Z6812,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,Z7383,Z3651,Z3651⟩⟩,⟨⟨Z871,(R Z5027 u107 107),Z871,Z871⟩,⟨Z1754,(R Z5730 u109 109),Z1754,Z1754⟩,⟨(R u20 Z2682 20),Z6911,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3862,Z7593,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,Z4354,(R Z7825 u116 116),Z141⟩,⟨Z1114,(R Z5324 u90 90),Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6162 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7080 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z386,Z4578,Z386,Z386⟩,⟨Z1368,Z5448,Z1368,Z1368⟩,⟨Z2204,(R Z6746 u116 116),Z2204,Z2204⟩,⟨Z3475,Z7234,Z3475,Z3475⟩⟩,⟨⟨(R Z650 u109 109),(R Z4938 u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u127 Z1594 127),Z5579,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6839,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3715,(R Z7459 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z943,(R Z5197 u90 90),Z943,Z943⟩,⟨Z1794,(R Z5763 u109 109),Z1794,Z1794⟩,⟨(R (R Z2769 u118 118) u125 125),Z6937,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4076,Z7639,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4220 u107 107),Z7713,(R u1 Z15 1)⟩,⟨(R u20 Z983 20),Z5231,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1832,(R Z5809 u107 107),Z1832,Z1832⟩,⟨Z2884,(R Z6999 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z268,Z4407,Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5363 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u127 Z3255 127),Z7128,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z484,(R Z4628 u109 109),Z484,Z484⟩,⟨(R u12 Z1397 12),(R Z5482 u109 109),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6772,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3566,(R Z7288 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z704,Z4969,Z704,Z704⟩,⟨(R u1 Z1672 1),(R Z5674 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6868,Z2651,Z2651⟩,⟨Z3784,Z7516,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4279 u90 90) u107 107),(R Z7752 u116 116),(R u65 Z32 65)⟩,⟨Z1047,Z5271,Z1047,Z1047⟩,⟨Z1857,Z5860,Z1857,Z1857⟩,⟨(R u57 Z2939 57),Z7042,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4496,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1222 96),(R (R Z5386 u90 90) u107 107),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u112 Z2076 112),(R Z6666 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3378,(R Z7165 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z549 12),Z4685,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5523 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6795,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3610,Z7333,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨(R u20 Z2670 20),Z6890,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3830,(R Z7566 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4308 u90 90),Z7798,(R u65 Z68 65)⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨(R (R Z1919 u103 103) u109 109),Z6014,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2963 121),Z7063,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4547,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5415 u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6733,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3447,(R Z7200 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z566 12),(R Z4921 u90 90),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1553,(R Z5553 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R Z7393 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z882,Z5042,Z882,Z882⟩,⟨Z1758,Z5744,Z1758,Z1758⟩,⟨(R u20 Z2686 20),Z6919,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3868,(R Z7603 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4359,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1126 u118 118),(R Z5330 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7091,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4583,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨(R Z2215 u47 47),Z6751,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3509,Z7244,Z3509,Z3509⟩⟩,⟨⟨Z654,(R (R Z4943 u90 90) u107 107),Z654,Z654⟩,⟨(R u96 Z1635 96),Z5653,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6844,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3721,(R Z7472 u116 116),Z3721,Z3721⟩⟩,⟨⟨(R Z966 u84 84),(R Z5202 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5777,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2826,Z6941,Z2826,Z2826⟩,⟨(R Z4088 u107 107),Z7654,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4239,(R Z7721 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z987 20),Z5248,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1836,(R Z5825 u109 109),Z1836,Z1836⟩,⟨Z2888,(R Z7014 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z285,Z4412,Z285,Z285⟩,⟨(R u71 Z1171 71),(R Z5370 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u48 48),(R Z6562 u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7139,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4636 u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u12 Z1404 12),(R Z5486 u109 109),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6777 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),Z4977,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5678 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6873,Z2657,Z2657⟩,⟨Z3801,Z7525,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4291 u90 90),(R Z7757 u116 116),(R u1 Z36 1)⟩,⟨Z1054,Z5275,Z1054,Z1054⟩,⟨Z1866,Z5869,Z1866,Z1866⟩,⟨(R u57 Z2946 57),Z7048,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4506,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),(R (R Z5392 u90 90) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2089 57),Z6713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z7175,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z553 12),Z4695,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1490,Z5528,Z1490,Z1490⟩,⟨(R u112 Z2495 112),Z6802,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3632,Z7353,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),Z5016,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z5708 u107 107),Z1743,Z1743⟩,⟨Z2674,Z6894,Z2674,Z2674⟩,⟨Z3839,Z7582,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4331,Z7803,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1099 u54 54),(R Z5313 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1924,Z6078,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7071,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4560 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨Z2175,Z6737,Z2175,Z2175⟩,⟨Z3455,(R Z7213 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u12 Z572 12),Z4927,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1579 u63 63),(R Z5560 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2556,Z6823,Z2556,Z2556⟩,⟨Z3690,Z7416,Z3690,Z3690⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5048,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1762,Z5750,Z1762,Z1762⟩,⟨(R (R Z2741 u54 54) u61 61),Z6924,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4054,Z7612,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4364,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5336 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u118 118),Z6358,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u64 Z3089 64),Z7101,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4592 u107 107) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5462,Z1379,Z1379⟩,⟨(R u12 Z2246 12),Z6755,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3517,Z7253,Z3517,Z3517⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4948 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1643 96),Z5658,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2618,Z6851,Z2618,Z2618⟩,⟨Z3737,(R Z7484 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u20 Z971 20),Z5208,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1820,Z5784,Z1820,Z1820⟩,⟨(R Z2851 u63 63),(R Z6957 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4104,Z7673,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4248,Z7735,(R u65 Z24 65)⟩,⟨(R u20 Z991 20),Z5253,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1844,(R Z5830 u109 109),Z1844,Z1844⟩,⟨(R u64 Z2898 64),Z7023,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z289,Z4472,Z289,Z289⟩,⟨Z1182,(R Z5376 u90 90),Z1182,Z1182⟩,⟨Z2068,Z6610,Z2068,Z2068⟩,⟨Z3328,Z7147,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z500 12),(R Z4643 u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5499,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6785,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3589,Z7302,Z3589,Z3589⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z4994 u109 109),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u65 Z1703 65),(R Z5684 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6880,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3808,Z7540,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4298 u90 90),Z7765,(R u1 Z42 1)⟩,⟨Z1067,(R Z5282 u107 107),Z1067,Z1067⟩,⟨(R Z1870 u116 116),Z5974,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2951 121),Z7055,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R Z4524 u109 109),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5403 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6717,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,Z7184,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z557 12),Z4703,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1498 u125 125),Z5536,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),Z6807,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7358,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5021 u107 107) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,(R Z5720 u107 107),Z1750,Z1750⟩,⟨Z2678,(R Z6899 u116 116),Z2678,Z2678⟩,⟨Z3858,Z7589,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4347,(R Z7810 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5319 u90 90) u109 109),Z1103,Z1103⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨(R u57 Z3022 57),Z7075,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4571,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨Z2185,Z6741,Z2185,Z2185⟩,⟨Z3470,Z7223,Z3470,Z3470⟩⟩,⟨⟨Z620,Z4933,Z620,Z620⟩,⟨(R u96 Z1584 96),Z5573,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2576,Z6833,Z2576,Z2576⟩,⟨Z3708,Z7438,Z3708,Z3708⟩⟩,⟨⟨(R Z915 u90 90),Z5054,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1773,(R Z5757 u107 107),Z1773,Z1773⟩,⟨Z2758,Z6928,Z2758,Z2758⟩,⟨Z4063,Z7619,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4383,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5353 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1975 u118 118),(R Z6394 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3120 u128 128),Z7108,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4603 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨Z2256,Z6759,Z2256,Z2256⟩,⟨Z3527,(R Z7263 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z691,Z4954,Z691,Z691⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5663 u107 107),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2625,Z6857,Z2625,Z2625⟩,⟨Z3756,Z7495,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z975 20),(R Z5214 u109 109),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1824,(R (R Z5793 u107 107) u109 109),Z1824,Z1824⟩,⟨(R u127 Z2856 127),Z6972,(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z4112,Z7691,Z4112,Z4112⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4200,Z7707,(R u1 Z12 1)⟩,⟨(R u20 Z980 20),Z5224,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1829,(R Z5805 u107 107),Z1829,Z1829⟩,⟨(R Z2874 u103 103),Z6988,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4399,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5359 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6446,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z7123,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4615 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1393,(R Z5477 u107 107),Z1393,Z1393⟩,⟨(R u112 Z2280 112),Z6766,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3551,(R Z7276 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z701,Z4963,Z701,Z701⟩,⟨Z1659,Z5669,Z1659,Z1659⟩,⟨Z2634,Z6864,Z2634,Z2634⟩,⟨Z3780,Z7508,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4272 u90 90),Z7748,(R u65 Z29 65)⟩,⟨Z1032,Z5266,Z1032,Z1032⟩,⟨Z1851,Z5855,Z1851,Z1851⟩,⟨(R (R Z2928 u118 118) u128 128),Z7038,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z296,(R Z4484 u109 109),Z296,Z296⟩,⟨(R u96 Z1210 96),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u112 Z2073 112),Z6638,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3372,Z7158,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4679,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1461,Z5506,Z1461,Z1461⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z6791 u116 116),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3596,Z7322,Z3596,Z3596⟩⟩,⟨⟨Z811,Z5000,Z811,Z811⟩,⟨Z1726,Z5696,Z1726,Z1726⟩,⟨Z2667,Z6887,Z2667,Z2667⟩,⟨Z3825,(R Z7550 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4304 u90 90),Z7782,(R u65 Z65 65)⟩,⟨Z1075,Z5301,Z1075,Z1075⟩,⟨Z1893,Z6002,Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z7060,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4540,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5410 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6729 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3439,Z7196,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z562 12),Z4716,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5545,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u121 Z2541 121),Z6813,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3653,Z7384,Z3653,Z3653⟩⟩,⟨⟨(R u20 Z875 20),(R Z5030 u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1755,Z5738,Z1755,Z1755⟩,⟨Z2683,Z6912,Z2683,Z2683⟩,⟨Z3863,(R Z7595 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4355,(R Z7828 u116 116),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1116,(R Z5325 u90 90),Z1116,Z1116⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨(R u121 Z3046 121),Z7084,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4579,Z387,Z387⟩,⟨Z1369,Z5449,Z1369,Z1369⟩,⟨(R Z2210 u47 47),Z6748,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3501,(R Z7236 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4940 u90 90),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u127 Z1597 127),Z5581,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6841,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3716,(R Z7466 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z958,(R Z5198 u90 90),Z958,Z958⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5765 u109 109),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6938,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4080,(R Z7641 u116 116),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4224 u109 109),(R Z7716 u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z984 20),Z5232,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1833,(R Z5811 u107 107),Z1833,Z1833⟩,⟨Z2885,Z7003,Z2885,Z2885⟩⟩,⟨⟨Z269,Z4408,Z269,Z269⟩,⟨(R u71 Z1165 71),(R Z5367 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,Z6514,Z2042,Z2042⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7131,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4630 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1398,(R Z5483 u109 109),Z1398,Z1398⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6773,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3568,Z7294,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R Z4970 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z5675 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z6869,Z2652,Z2652⟩,⟨Z3786,Z7518,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4280 u90 90) u107 107),Z7753,(R u65 Z33 65)⟩,⟨Z1049,Z5272,Z1049,Z1049⟩,⟨Z1859,Z5863,Z1859,Z1859⟩,⟨(R u57 Z2940 57),Z7043,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4500,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1223 96),(R (R Z5387 u90 90) u107 107),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2079 u103 103),(R Z6682 u116 116),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3380,(R Z7168 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z550 12),Z4687,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5524 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6796,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3611,Z7337,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R Z5012 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,Z5702,Z1738,Z1738⟩,⟨Z2671,Z6891,Z2671,Z2671⟩,⟨Z3833,Z7568,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4316,Z7799,(R u65 Z69 65)⟩,⟨Z1082,Z5307,Z1082,Z1082⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z6022 u116 116),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7064,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4548,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u58 58),Z5419,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6734,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3451,Z7202,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z567 12),Z4922,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1574 u32 32),(R Z5555 u107 107),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2548 121),Z6818,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,Z7405,Z3675,Z3675⟩⟩,⟨⟨Z883,Z5044,Z883,Z883⟩,⟨Z1759,Z5745,Z1759,Z1759⟩,⟨Z2719,Z6920,Z2719,Z2719⟩,⟨Z3875,Z7605,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4360,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1127 u118 118),(R (R Z5331 u90 90) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1961,Z6322,Z1961,Z1961⟩,⟨(R u121 Z3059 121),(R Z7093 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4584,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,Z5454,Z1376,Z1376⟩,⟨Z2242,Z6752,Z2242,Z2242⟩,⟨Z3510,(R Z7246 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z657,(R (R Z4944 u90 90) u109 109),Z657,Z657⟩,⟨(R u96 Z1637 96),(R Z5654 u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2611 u118 118),(R Z6846 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3722,Z7474,Z3722,Z3722⟩⟩,⟨⟨(R Z967 u84 84),(R Z5204 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5780,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2837,Z6946,Z2837,Z2837⟩,⟨(R Z4092 u109 109),Z7661,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4243,(R Z7725 u116 116),(R u65 Z21 65)⟩,⟨(R u20 Z988 20),(R Z5249 u107 107),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1837,(R Z5826 u109 109),Z1837,Z1837⟩,⟨(R u64 Z2895 64),Z7017,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z286,Z4414,Z286,Z286⟩,⟨(R u71 Z1172 71),(R Z5371 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u48 48),Z6574,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3318,Z7141,Z3318,Z3318⟩⟩,⟨⟨(R Z491 u90 90),(R Z4638 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5494,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6779,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3574,Z7299,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),Z4991,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5681 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6874,Z2658,Z2658⟩,⟨Z3803,(R Z7529 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4292 u90 90),Z7759,(R u1 Z39 1)⟩,⟨Z1056,(R Z5279 u107 107),Z1056,Z1056⟩,⟨(R Z1867 u116 116),Z5954,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2947 57),Z7049,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4507,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R Z5393 u90 90) u109 109),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6714,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,Z7176,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z554 12),Z4696,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1495 u125 125),Z5529,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2498 112),(R Z6804 u116 116),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3633,Z7354,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),Z5017,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z5709 u109 109),Z1744,Z1744⟩,⟨(R u20 Z2675 20),Z6895,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3840,Z7584,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4332,(R Z7806 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5315 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,(R Z6094 u116 116),Z1925,Z1925⟩,⟨Z3018,Z7072,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4566,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1346,Z5427,Z1346,Z1346⟩,⟨Z2177,Z6738,Z2177,Z2177⟩,⟨Z3456,Z7217,Z3456,Z3456⟩⟩,⟨⟨Z599,(R Z4928 u107 107),Z599,Z599⟩,⟨(R u96 Z1580 96),(R Z5563 u109 109),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2560,Z6825,Z2560,Z2560⟩,⟨Z3691,Z7417,Z3691,Z3691⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5049,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1763,(R (R Z5753 u107 107) u109 109),Z1763,Z1763⟩,⟨(R (R Z2743 u54 54) u61 61),Z6925,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4056,Z7614,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z194,Z4374,Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5337 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,Z6362,Z1972,Z1972⟩,⟨(R Z3095 u58 58),Z7103,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4599 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R Z5464 u107 107),Z1381,Z1381⟩,⟨Z2250,Z6756,Z2250,Z2250⟩,⟨Z3519,(R Z7255 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4949 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1644 96),Z5659,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2619,Z6852,Z2619,Z2619⟩,⟨Z3738,Z7490,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z972 20),Z5210,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1821,Z5786,Z1821,Z1821⟩,⟨Z2852,Z6961,Z2852,Z2852⟩,⟨Z4108,Z7674,Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4256 u90 90),Z7737,(R u65 Z25 65)⟩,⟨(R u20 Z992 20),Z5254,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1845,(R Z5832 u109 109),Z1845,Z1845⟩,⟨(R Z2901 u54 54),(R Z7025 u116 116),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z292,Z4474,Z292,Z292⟩,⟨(R u20 Z1183 20),(R Z5377 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2069,Z6614,Z2069,Z2069⟩,⟨Z3335,(R Z7150 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z503 12),(R Z4644 u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 Z1427 96),Z5500,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2391 126),Z6786,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,Z7310,Z3591,Z3591⟩⟩,⟨⟨(R u96 Z798 96),Z4996,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1704 65),(R Z5685 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),(R Z6883 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3809,Z7541,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4300 u90 90),(R Z7768 u116 116),(R u1 Z44 1)⟩,⟨Z1070,(R Z5283 u107 107),Z1070,Z1070⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z7056,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4531,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5405 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6718,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,(R Z7186 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z558 12),Z4704,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R Z1499 u125 125),Z5539,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),Z6808,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7360 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R Z5023 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1751,(R Z5722 u107 107),Z1751,Z1751⟩,⟨(R u20 Z2679 20),Z6900,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3859,Z7590,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4351,(R Z7813 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5321 u90 90),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),Z6114,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7076,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4572,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1363,Z5444,Z1363,Z1363⟩,⟨Z2187,Z6742,Z2187,Z2187⟩,⟨Z3471,(R Z7225 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z631,Z4934,Z631,Z631⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5574,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6835,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3710,Z7447,Z3710,Z3710⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5193 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1787,(R Z5758 u107 107),Z1787,Z1787⟩,⟨Z2761,(R Z6930 u116 116),Z2761,Z2761⟩,⟨Z4064,(R Z7621 u116 116),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4384,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5354 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1976 u118 118),Z6406,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3121 u116 116),Z7112,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z436,(R Z4604 u107 107),Z436,Z436⟩,⟨Z1389,Z5470,Z1389,Z1389⟩,⟨(R u12 Z2257 12),Z6760,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3530,Z7267,Z3530,Z3530⟩⟩,⟨⟨Z692,Z4956,Z692,Z692⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5664 u109 109),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2626,Z6858,Z2626,Z2626⟩,⟨Z3763,Z7497,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z976 20),Z5216,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1825,(R (R Z5794 u107 107) u109 109),Z1825,Z1825⟩,⟨(R u127 Z2860 127),Z6976,(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z4114,(R Z7695 u116 116),Z4114,Z4114⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32656 ok32656)
