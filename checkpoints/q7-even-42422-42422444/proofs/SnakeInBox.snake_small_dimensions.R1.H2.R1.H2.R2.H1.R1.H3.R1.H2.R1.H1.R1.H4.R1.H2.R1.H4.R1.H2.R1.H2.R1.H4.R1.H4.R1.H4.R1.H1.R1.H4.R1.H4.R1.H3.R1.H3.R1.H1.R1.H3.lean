import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s10427 : Store4 := (node (node (node (node (node (lf 155653) (lf 15772442819) (lf 1116991671687872536) (lf 155653)) (node (lf 1279038238836817932) (lf 2056439) (lf 1116994970223116346) (lf 1279038238836817932)) (node (lf 3959857203) (lf 3211559) (lf 138001997414422) (lf 3959857203)) (node (lf 57729796874249) (lf 3408249) (lf 7305739390291907379208) (lf 57729796874249))) (node (node (lf 11074084997) (lf 131407143297191) (lf 1116991671687872540) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 7986667575) (lf 1026932873683042380) (lf 10846928735012479320070)) (node (lf 66524279136281) (lf 3359035) (lf 1130496976098770982) (lf 66524279136281)) (node (lf 6375989323) (lf 4832067595) (lf 8559955859918876213260) (lf 6375989323))) (node (node (lf 221195) (lf 16712016101) (lf 1116987274044571692) (lf 221195)) (node (lf 127555698213028) (lf 2007261) (lf 1117021358502264928) (lf 127555698213028)) (node (lf 1432213954964668462) (lf 3457357) (lf 16845094960) (lf 1432213954964668462)) (node (lf 1761367) (lf 1053941275965161483) (lf 828743699457835028) (lf 1761367))) (node (node (lf 29139004497941) (lf 69826438324327) (lf 837769591081353270) (lf 29139004497941)) (node (lf 1062952877763625100) (lf 3293449) (lf 134699301978120) (lf 1062952877763625100)) (node (lf 117111747289221) (lf 3391845) (lf 16442441808) (lf 117111747289221)) (node (lf 137453719216338) (lf 117656200593419) (lf 137453719216338) (lf 137453719216338)))) (node (node (node (lf 286739) (lf 1603338648727339044) (lf 1026920777309929496) (lf 286739)) (node (lf 1335331) (lf 2056371) (lf 1117004865827602504) (lf 1335331)) (node (lf 1387139475112869908) (lf 3162411) (lf 138004682096662) (lf 1387139475112869908)) (node (lf 128656552321218) (lf 3187075) (lf 666609712409772044) (lf 128656552321218))) (node (node (lf 11074183301) (lf 9076843046387410583718) (lf 1117009263874179100) (lf 11074183301)) (node (lf 15503646887) (lf 16577781975) (lf 116556689047636) (lf 15503646887)) (node (lf 1515701) (lf 3162431) (lf 1130512369261789222) (lf 1515701)) (node (lf 53331750395977) (lf 119852807454731) (lf 76969035350028) (lf 53331750395977))) (node (node (lf 42334217805837) (lf 61030076604459) (lf 837768493180338228) (lf 42334217805837)) (node (lf 129205167038635) (lf 1126034063100707004) (lf 1117019159881777254) (lf 129205167038635)) (node (lf 4765294659) (lf 3391829) (lf 134702523088952) (lf 4765294659)) (node (lf 135254360342726) (lf 981884780365135883) (lf 90163174998038) (lf 135254360342726))) (node (node (lf 98966046916740) (lf 16040943847) (lf 9150422830154240180278) (lf 98966046916740)) (node (lf 7449485359) (lf 3293455) (lf 1103472078591655956) (lf 7449485359)) (node (lf 98531217785703672605851654) (lf 3539301) (lf 6051162634893771505672) (lf 98531217785703672605851654)) (node (lf 53332690034775) (lf 128649974775819) (lf 53332690034775) (lf 53332690034775)))) (node (node (node (lf 1597587) (lf 9003074085041039229092) (lf 8456306712) (lf 1597587)) (node (lf 11476967587) (lf 2040053) (lf 1117018059967332424) (lf 11476967587)) (node (lf 34638441930791) (lf 3244337) (lf 138001057775642) (lf 34638441930791)) (node (lf 12248998395249496195084) (lf 1879244811) (lf 666609713886167052) (lf 12248998395249496195084))) (node (node (lf 319495) (lf 57731273498697) (lf 810742497369554988) (lf 319495)) (node (lf 12416508041) (lf 1693419988264484920) (lf 119855223930970) (lf 12416508041)) (node (lf 1414162721943142426) (lf 3350935) (lf 138000118186026) (lf 1414162721943142426)) (node (lf 6107603027) (lf 918828887084204043) (lf 828739302619283468) (lf 6107603027))) (node (node (lf 9961593105863934033926) (lf 9224444023324234498218) (lf 918833288486420532) (lf 9961593105863934033926)) (node (lf 128655344099490) (lf 1040481) (lf 1130493675550572552) (lf 128655344099490)) (node (lf 13624729795) (lf 3408215) (lf 16845094974) (lf 13624729795)) (node (lf 2031830) (lf 981886979388424203) (lf 101160438923286) (lf 2031830))) (node (node (lf 10256777027746147745798) (lf 1933544) (lf 1116992771199860790) (lf 10256777027746147745798)) (node (lf 4228243495) (lf 3277079) (lf 1103509461987557396) (lf 4228243495)) (node (lf 15436792007) (lf 3457387) (lf 666607517010395144) (lf 15436792007)) (node (lf 69825364451407) (lf 126452293746699) (lf 69825364451407) (lf 69825364451407)))) (node (node (node (lf 4630585349) (lf 108203214782563847118798886) (lf 136347495694360) (lf 4630585349)) (node (lf 1351717) (lf 8523817079) (lf 9150539935839179931724) (lf 1351717)) (node (lf 135252212596902) (lf 3424565) (lf 1130494776941264932) (lf 135252212596902)) (node (lf 5436465227) (lf 119852807421963) (lf 7305577262904345001996) (lf 5436465227))) (node (node (lf 9740205138888510980100) (lf 136904835916005) (lf 954857687458938924) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 2056379) (lf 1117018059967332448) (lf 15637880997)) (node (lf 1548469) (lf 3227975) (lf 16844832816) (lf 1548469)) (node (lf 14295916739) (lf 954862082686615563) (lf 6272631656766815633428) (lf 14295916739))) (node (node (lf 5435957257) (lf 1941733) (lf 1116991671688233012) (lf 5435957257)) (node (lf 24741897609229) (lf 3416479) (lf 137997836599304) (lf 24741897609229)) (node (lf 55531042086981) (lf 3539291) (lf 1130534361642156102) (lf 55531042086981)) (node (lf 1558297154224275530) (lf 981901273039798283) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 31337759301641) (lf 811059) (lf 1053942376819408950) (lf 31337759301641)) (node (lf 167129056133164) (lf 3490077) (lf 138000118136854) (lf 167129056133164)) (node (lf 44535120453641) (lf 3285391) (lf 738665108900970504) (lf 44535120453641)) (node (lf 15504023779) (lf 136347495137304) (lf 15504023779) (lf 15504023779))))) (node (node (node (node (lf 286725) (lf 1876069) (lf 98964502642712) (lf 286725)) (node (lf 156132597514260) (lf 2023651) (lf 102263037886522) (lf 156132597514260)) (node (lf 12282405043) (lf 3227943) (lf 138002265882646) (lf 12282405043)) (node (lf 58829979639883) (lf 3449251) (lf 828737103596027912) (lf 58829979639883))) (node (node (lf 13221568645) (lf 9076870068535266394310) (lf 98964502642716) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 16712130791) (lf 1035940072937799756) (lf 10847144907794593103878)) (node (lf 66524279119897) (lf 3473723) (lf 137999849750566) (lf 66524279119897)) (node (lf 7449731147) (lf 112155286536203) (lf 8781316788803793485836) (lf 7449731147))) (node (node (lf 352267) (lf 1908965) (lf 8412535051706494795828) (lf 352267)) (node (lf 127555698213000) (lf 2007229) (lf 128651317035104) (lf 127555698213000)) (node (lf 1548473) (lf 3490125) (lf 134705744511024) (lf 1548473)) (node (lf 52232641372183) (lf 98964502642699) (lf 828743700665794580) (lf 52232641372183))) (node (node (lf 46731190542357) (lf 69826438324303) (lf 8043618185729653817398) (lf 46731190542357)) (node (lf 3288719403) (lf 3162383) (lf 1130494775330652172) (lf 3288719403)) (node (lf 954875284410613892) (lf 3424613) (lf 138004682096720) (lf 954875284410613892)) (node (lf 14832853205) (lf 119853210615819) (lf 14832853205) (lf 14832853205)))) (node (node (node (lf 1335429) (lf 1603336999258325028) (lf 100064014286872) (lf 1335429)) (node (lf 2617548835) (lf 1859795) (lf 1117009263874179144) (lf 2617548835)) (node (lf 1387139475112755220) (lf 3375405) (lf 137999849668634) (lf 1387139475112755220)) (node (lf 128657491845314) (lf 3219847) (lf 6051198665889813790732) (lf 128657491845314))) (node (node (lf 13221798021) (lf 9076870068535266164902) (lf 136347495694364) (lf 13221798021)) (node (lf 126456052375714) (lf 16577781943) (lf 9150611997831264501844) (lf 126456052375714)) (node (lf 2039993) (lf 3244351) (lf 1130514568285077542) (lf 2039993)) (node (lf 44535388905489) (lf 6442680331) (lf 765688905285713932) (lf 44535388905489))) (node (node (lf 11543879812) (lf 1630361895557480490) (lf 9150422829054728552500) (lf 11543879812)) (node (lf 102266125508770) (lf 8523735135) (lf 1117021358905032810) (lf 102266125508770)) (node (lf 5033730115) (lf 3424597) (lf 138001997414462) (lf 5033730115)) (node (lf 16711868629) (lf 100062001020939) (lf 93461709930518) (lf 16711868629))) (node (node (lf 954862087049461892) (lf 16040935654) (lf 837769594705231926) (lf 954862087049461892)) (node (lf 3154468903) (lf 3326223) (lf 134700106907668) (lf 3154468903)) (node (lf 127008023044291) (lf 3359079) (lf 6272523563778688778248) (lf 127008023044291)) (node (lf 69825498701915) (lf 136347495694347) (lf 69825498701915) (lf 69825498701915)))) (node (node (node (lf 1597603) (lf 1892455) (lf 1117009263874179096) (lf 1597603)) (node (lf 12013838499) (lf 2007269) (lf 125352782102600) (lf 12013838499)) (node (lf 34638441930775) (lf 3309873) (lf 16844832794) (lf 34638441930775)) (node (lf 1495237412451287052) (lf 112155286503435) (lf 6789068428839538032652) (lf 1495237412451287052))) (node (node (lf 581639) (lf 66527500755017) (lf 810742499382820908) (lf 581639)) (node (lf 15637880999) (lf 1121531563521933496) (lf 1026940570264436826) (lf 15637880999)) (node (lf 137451571470514) (lf 3547567) (lf 138000118300714) (lf 137451571470514)) (node (lf 6107619411) (lf 819754091852234763) (lf 8781478918390379118604) (lf 6107619411))) (node (node (lf 3288473613) (lf 9224435015574619766954) (lf 9150539922645040398388) (lf 3288473613)) (node (lf 1417261) (lf 991329) (lf 1103473177297993736) (lf 1417261)) (node (lf 46734412161093) (lf 3424599) (lf 138004682096702) (lf 46734412161093)) (node (lf 2031828) (lf 102263037575179) (lf 101161378447382) (lf 2031828))) (node (node (lf 10256777044238822162438) (lf 974947) (lf 100064014630966) (lf 10256777044238822162438)) (node (lf 7449468967) (lf 3293463) (lf 1130531059751780372) (lf 7449468967)) (node (lf 44535120453701) (lf 3506539) (lf 74770951618568) (lf 44535120453701)) (node (lf 6913040483) (lf 128651317035019) (lf 6913040483) (lf 6913040483)))) (node (node (node (lf 4630814725) (lf 131407277777095) (lf 8456503320) (lf 4630814725)) (node (lf 55528894341157) (lf 8121147495) (lf 1117004865827766348) (lf 55528894341157)) (node (lf 1515577) (lf 3473717) (lf 137999715532836) (lf 1515577)) (node (lf 5436465223) (lf 6442647563) (lf 7453151215494289850380) (lf 5436465223))) (node (node (lf 9740205143287027277830) (lf 16712016103) (lf 1116987273641721900) (lf 9740205143287027277830)) (node (lf 15637717129) (lf 2056429) (lf 125352782102624) (lf 15637717129)) (node (lf 1548461) (lf 3260743) (lf 134703328297008) (lf 1548461)) (node (lf 186922681647124) (lf 963869282075574283) (lf 738671705970737172) (lf 186922681647124))) (node (node (lf 5436219409) (lf 1941709) (lf 98964503003188) (lf 5436219409)) (node (lf 26941055082509) (lf 3514795) (lf 1103489669972656136) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 3318163) (lf 134703731048522) (lf 97926681079912863791333380)) (node (lf 1558297154224275482) (lf 116556688949259) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 31337759285257) (lf 679987) (lf 1116992771602710582) (lf 31337759285257)) (node (lf 1369121227842879504) (lf 3522845) (lf 16844718102) (lf 1369121227842879504)) (node (lf 57729259986953) (lf 3342703) (lf 765686706665242632) (lf 57729259986953)) (node (lf 15369789635) (lf 94566456066072) (lf 15369789635) (lf 15369789635))))) (node (node (node (node (lf 286727) (lf 57731139018789) (lf 837769590141796376) (lf 286727)) (node (lf 1279038238836817932) (lf 2023635) (lf 9150611983537613340730) (lf 1279038238836817932)) (node (lf 12550856883) (lf 3260711) (lf 16442327062) (lf 12550856883)) (node (lf 99739700883462732043010058) (lf 3473785) (lf 828737104535552008) (lf 99739700883462732043010058))) (node (node (lf 11074117765) (lf 9076870068535266394278) (lf 100064014286876) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 16712130775) (lf 1117004866230616140) (lf 10847144912192639614982)) (node (lf 1515703) (lf 3506491) (lf 137999849865254) (lf 1515703)) (node (lf 6375989319) (lf 116553869918219) (lf 738667307118805004) (lf 6375989319))) (node (node (lf 614411) (lf 16712016101) (lf 9150404814656219037748) (lf 614411)) (node (lf 127555698196616) (lf 1941693) (lf 1035953267077333092) (lf 127555698196616)) (node (lf 1540280) (lf 3178833) (lf 1103489673193881656) (lf 1540280)) (node (lf 12618104422856248672326) (lf 100060390408203) (lf 828743701605318676) (lf 12618104422856248672326))) (node (node (lf 46732801155093) (lf 13503584176538449985582) (lf 837769592691966006) (lf 46732801155093)) (node (lf 3288719399) (lf 3244303) (lf 137998105034764) (lf 3288719399)) (node (lf 56630687899719) (lf 3457381) (lf 138004682096734) (lf 56630687899719)) (node (lf 14832853197) (lf 125351037239307) (lf 14832853197) (lf 14832853197)))) (node (node (node (lf 1597573) (lf 1603338648727093284) (lf 102261024309272) (lf 1597573)) (node (lf 2886000675) (lf 1728691) (lf 136347495694408) (lf 2886000675)) (node (lf 9002857885867424759972) (lf 3522861) (lf 138000118136858) (lf 9002857885867424759972)) (node (lf 1679437) (lf 3416479) (lf 6124985642184786214924) (lf 1679437))) (node (node (lf 73735) (lf 1908841) (lf 8456503324) (lf 73735)) (node (lf 12416508069) (lf 16577650871) (lf 1117009264277127252) (lf 12416508069)) (node (lf 1531963) (lf 3277119) (lf 134701315129382) (lf 1531963)) (node (lf 12396576851988690042896) (lf 8455946251) (lf 909804095509053452) (lf 12396576851988690042896))) (node (node (lf 13691617421) (lf 13355938164155175485482) (lf 98964502806580) (lf 13691617421)) (node (lf 128654404575394) (lf 69826438225983) (lf 134699301388296) (lf 128654404575394)) (node (lf 13356277955) (lf 3473749) (lf 138002265882686) (lf 13356277955)) (node (lf 1753300) (lf 100064014286859) (lf 101158828245014) (lf 1753300))) (node (node (lf 47832447000599) (lf 15973843176) (lf 918834387998048310) (lf 47832447000599)) (node (lf 4228243499) (lf 3162391) (lf 1103489670777962516) (lf 4228243499)) (node (lf 14362927298) (lf 3359083) (lf 630578717843881992) (lf 14362927298)) (node (lf 69825498701911) (lf 8456503307) (lf 69825498701911) (lf 69825498701911)))) (node (node (node (lf 1089541) (lf 57731273252903) (lf 119853210615832) (lf 1089541)) (node (lf 15235063971) (lf 2007253) (lf 126452293746760) (lf 15235063971)) (node (lf 34638307581975) (lf 3375413) (lf 138004279394330) (lf 34638307581975)) (node (lf 1495239061920055308) (lf 116553869885451) (lf 666609714825691148) (lf 1495239061920055308))) (node (node (lf 40133852274697) (lf 66527500738633) (lf 9150404810258172526636) (lf 40133852274697)) (node (lf 15637733513) (lf 2056427) (lf 1053962168028708954) (lf 15637733513)) (node (lf 137451571470506) (lf 3227973) (lf 138000118562858) (lf 137451571470506)) (node (lf 14430150867) (lf 98960878764043) (lf 81368021385236) (lf 14430150867))) (node (node (lf 5435957261) (lf 1941739) (lf 1035926877187604532) (lf 5435957261)) (node (lf 26941055131685) (lf 3187075) (lf 134699301601288) (lf 26941055131685)) (node (lf 55530505183301) (lf 3391835) (lf 134703328395332) (lf 55530505183301)) (node (lf 1794139) (lf 1026932871938015243) (lf 90165322694692) (lf 1794139))) (node (node (lf 13745439023113) (lf 974931) (lf 9150611981338590085174) (lf 13745439023113)) (node (lf 7449600047) (lf 3408153) (lf 16844537878) (lf 7449600047)) (node (lf 57729259987013) (lf 3539307) (lf 74772159578120) (lf 57729259987013)) (node (lf 7181475939) (lf 136347898544139) (lf 7181475939) (lf 7181475939)))) (node (node (node (lf 9463472261) (lf 131407277777063) (lf 136347898544152) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 8121147447) (lf 112158642536524) (lf 10773348923200854310916)) (node (lf 31339772813337) (lf 3506485) (lf 137999715647524) (lf 31339772813337)) (node (lf 6376005711) (lf 8455913483) (lf 666609716033650700) (lf 6376005711))) (node (node (lf 1122436) (lf 1908967) (lf 94566456492076) (lf 1122436)) (node (lf 15637880969) (lf 2056381) (lf 1117019159478976608) (lf 15637880969)) (node (lf 69823216705591) (lf 3293511) (lf 134703730999344) (lf 69823216705591)) (node (lf 186922681532436) (lf 981883680853491723) (lf 765693303735009300) (lf 186922681532436))) (node (node (lf 1543675923) (lf 1941677) (lf 1053941277307781172) (lf 1543675923)) (node (lf 1351104630041640972) (lf 3178761) (lf 1103492968507588616) (lf 1351104630041640972)) (node (lf 125907840311491) (lf 3514795) (lf 138002266046538) (lf 125907840311491)) (node (lf 1558297154224209946) (lf 981902372551442443) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1261038683667218452) (lf 2023669) (lf 963872581281824826) (lf 1261038683667218452)) (node (lf 167129056133136) (lf 3195173) (lf 134703328296982) (lf 167129056133136)) (node (lf 57729796874309) (lf 3482023) (lf 828737101985349640) (lf 57729796874309)) (node (lf 15772475619) (lf 98962489376792) (lf 15772475619) (lf 15772475619))))) (node (node (node (node (lf 548875) (lf 1603338648727339076) (lf 918834384642424856) (lf 548875)) (node (lf 156132597465100) (lf 2056419) (lf 1116994970625966138) (lf 156132597465100)) (node (lf 1387139475112869924) (lf 3309863) (lf 16845094934) (lf 1387139475112869924)) (node (lf 119860459299010) (lf 3539321) (lf 666609712141336588) (lf 119860459299010))) (node (node (lf 13221601413) (lf 8781695141208057757862) (lf 102261024309276) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 16712130743) (lf 1117009263874277460) (lf 10847144912193109417990)) (node (lf 16711622839) (lf 3522875) (lf 1103489671985922086) (lf 16711622839)) (node (lf 7449862223) (lf 117653515763723) (lf 765688905285681164) (lf 7449862223))) (node (node (lf 1155085) (lf 2040041) (lf 819754096684089396) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1810621) (lf 1117018060370149476) (lf 90068884478223274941366282)) (node (lf 1597507) (lf 3244369) (lf 1103490772705525816) (lf 1597507)) (node (lf 12618104422856248672278) (lf 954863182198259723) (lf 765702099425329174) (lf 12618104422856248672278))) (node (node (lf 46732801187861) (lf 13503584176538181550126) (lf 8633913996089433210934) (lf 46732801187861)) (node (lf 4228259887) (lf 3260687) (lf 1103509461450686476) (lf 4228259887)) (node (lf 98530627489893313900199942) (lf 3506533) (lf 5460866824533992112136) (lf 98530627489893313900199942)) (node (lf 14832804045) (lf 126450683084811) (lf 14832804045) (lf 14832804045)))) (node (node (node (lf 1335443) (lf 9003074085041039229124) (lf 6443040792) (lf 1335443)) (node (lf 11208532131) (lf 9224480056518695862450) (lf 8456503368) (lf 11208532131)) (node (lf 1499191) (lf 3178801) (lf 16844718106) (lf 1499191)) (node (lf 44535388921925) (lf 3383707) (lf 6272559594774731063308) (lf 44535388921925))) (node (node (lf 188423) (lf 66527500755045) (lf 136347898544156) (lf 188423)) (node (lf 15637733541) (lf 2039929) (lf 1117012562409160794) (lf 15637733541)) (node (lf 34638576050203) (lf 3309887) (lf 137999850127398) (lf 34638576050203)) (node (lf 12396644407632502292496) (lf 810742494416699403) (lf 828739301008605196) (lf 12396644407632502292496))) (node (node (lf 112161729912964) (lf 9224444023324234498250) (lf 918833286473154612) (lf 112161729912964)) (node (lf 128655344107691) (lf 1040505) (lf 137997836304392) (lf 128655344107691)) (node (lf 13624713411) (lf 3490133) (lf 16844980286) (lf 13624713411)) (node (lf 16644751572) (lf 102259413696523) (lf 101159230963734) (lf 16644751572))) (node (node (lf 10256632912558071889926) (lf 1949932) (lf 981884780768084022) (lf 10256632912558071889926)) (node (lf 7449468971) (lf 3227927) (lf 134700107169812) (lf 7449468971)) (node (lf 15436669122) (lf 3441003) (lf 666607515802435592) (lf 15436669122)) (node (lf 69825364451415) (lf 125352782102539) (lf 69825364451415) (lf 69825364451415)))) (node (node (node (lf 2483101701) (lf 61029808136231) (lf 119855223881752) (lf 2483101701)) (node (lf 11476983971) (lf 2007221) (lf 136347898544200) (lf 11476983971)) (node (lf 135252279746738) (lf 3391797) (lf 138004682096666) (lf 135252279746738)) (node (lf 1062970472097464516) (lf 117653515730955) (lf 7231790286609372577804) (lf 1062970472097464516))) (node (node (lf 9739988966106397196292) (lf 15638257893) (lf 9150422824656682041388) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 2056411) (lf 1117012562812010586) (lf 12416491657)) (node (lf 1548475) (lf 3162439) (lf 1130534359763107882) (lf 1548475)) (node (lf 14698586323) (lf 918833285130780683) (lf 81369229344788) (lf 14698586323))) (node (node (lf 3288473609) (lf 15906726061) (lf 1053941275965521972) (lf 3288473609)) (node (lf 26941055131661) (lf 3318163) (lf 1103483072902791176) (lf 26941055131661)) (node (lf 55531042054213) (lf 3440987) (lf 134703328510020) (lf 55531042054213)) (node (lf 52232909840411) (lf 1053954470104891403) (lf 101160438923312) (lf 52232909840411))) (node (node (lf 31337759301653) (lf 974899) (lf 1035927978309894198) (lf 31337759301653)) (node (lf 1369121227842879504) (lf 3440925) (lf 137999849668630) (lf 1369121227842879504)) (node (lf 40136939708425) (lf 3162479) (lf 6272631650169745866760) (lf 40136939708425)) (node (lf 7181492323) (lf 100059182235672) (lf 7181492323) (lf 7181492323)))) (node (node (node (lf 10000343173) (lf 128108608413863) (lf 98962489376796) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 7986798679) (lf 9150611993433217990732) (lf 8412526040113556504708)) (node (lf 66524279136309) (lf 3522869) (lf 1103509463061299236) (lf 66524279136309)) (node (lf 7449747535) (lf 98959536390155) (lf 666609716973174796) (lf 7449747535))) (node (node (lf 106507) (lf 16712016103) (lf 9150611975841031946284) (lf 106507)) (node (lf 101166211170440) (lf 2007277) (lf 126452293746784) (lf 101166211170440)) (node (lf 1432179320012849198) (lf 3342667) (lf 16442327088) (lf 1432179320012849198)) (node (lf 9003002017000365523092) (lf 1026919677798285323) (lf 828743699055116308) (lf 9003002017000365523092))) (node (node (lf 1812127763) (lf 15906480301) (lf 1116991672091082804) (lf 1812127763)) (node (lf 1351106279510409228) (lf 3227913) (lf 134699301863432) (lf 1351106279510409228)) (node (lf 125908377182403) (lf 3375461) (lf 1130534361910591562) (lf 125908377182403)) (node (lf 1558295504352788506) (lf 117654187327499) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 50031738724379) (lf 2007251) (lf 1026922976333529146) (lf 50031738724379)) (node (lf 3691421747) (lf 3162407) (lf 138001863180310) (lf 3691421747)) (node (lf 44535120437257) (lf 3252619) (lf 828737102388068360) (lf 44535120437257)) (node (lf 15504007363) (lf 1026919677798285336) (lf 15504007363) (lf 15504007363))))))
set_option maxRecDepth 524288 in
private def p10427 : Prog := (q (q (ReplayFast.packedGroup 6 0xd46165831a868b03fc0308108868703fc084434183ea082219fc0910195082e0fa820a84cb088405542498492099202ec05d00be1622079c02f01e50cde0f9820886670ccc1f8415182a205ba199c2d107cd0cc612c827086170be408342ad855a072215dc2bb06150cbe18a85fa83bb07ac0ee41b18082011418f81b106ae0b640dd432d80ce0212098c10102610c9e0228043049707d4125432182560a0218fc1b103bd093e0fe824e8627086c0b74163829a058a186c2c504e10c260e18072860f079c16440938126027a01cc2df007106be01a81ae81f703ec17040fd81c603f2076c0f101d900e60168038806f00b401b40a1806202820b4c03302d1059e0198166814b00c40524073805e01ca038c02f00e10616022818486070e0c1a942ff87060d8a01ac38900690bf61c4837685f70ccc19342f986660c7a178c33306190bae19982fa85d30d741a142e786ba0be2171c37d06e10b561be834085970df41b242bb871e0db2159c38f06d50a26198837a850f0e2c17e405180620142037c05f005e01ba108c2930421094615a825082670ae409941e1856e0782129c2b504a5083e149820e837f0a540df424f856a093a140c291056504d615c813484c705440b6421d804600f2002c00509a1085e00284ce83e3001426c41ed84aa09c20ebc021007906be1a281ae83170d6c197418386620cfa0bbc2cf08d9053e02d80fc825f02f428a4119805a0d42051c33705b901460758558800700b402882e307120b7401c8003014503ce028830900e103b6020805f022a17da068c32d06b60c4c07e40cf85d60142053c05105c60e2416e8038800b001415d8563043a09c2044c0d501ed00d61718050800b001401682b5057213d427b8507008200d429c808909f2034400980a70a1203cc0678213042e05bc28040a7800a13d428382b509ee14e401a8041005a09ac10980a70146039427d40a38abe028a044c0050a0e14e427b803509ea010401682b501d60224284826b0426033e051830706b60ba402880a780ae13ea044c00509ee03ac283853909ea0adc15a80890a06075c12482ca811300d401682b7056a0bc40c58501028e053c10b84ff02ee05a419e835b060e028a01ac2b50572022404680d109f10016144828101da001408a811903e2029c2a0805f022a03c40168035025e033c050808b0a35033e15b830706060d6c1bf82f3065601cc0a081ed03de11ba053c0ed000a04541448281023207c4078802d00ae029c1318565008203c415b82b50572033c29a812f08c611ac0c18466819f0adc15a82b901a2033c00980d303160d540d1855c84c700b4078811500ae029c0f88041006a098c16681a705cd098e15a82b90642145c06980ce814f0ad4135821305aa029a0f8c0f10a1a0bfc1c4830f06f2143a01ac2b7057200d423140058a2603b42a881f10a2601042f7802d056a0ae4298805701ca098c2a981a706aa034c0678533000a035427285f30a39098e07282b504d6084c16a80a283e317bc02f8041005a0adc15a853701420c1c1ad82e905e601cc0e1854b05e215340d0805100b2153a0c1c2b7056a07c4053830706b60ba4028818304c615742b282f1050d07c615a821304c209ac2b2403580be010415c846b03e207bc2fb8405006a1182076c52f0a5214942858041005a0ad415c80ed0a42033c069852300ae179a076c52501da14bc29485230a160104016805706aa034c06b80d509c617cc28c45eb805a17aa2f7c2b50572022404685ee807700b401d45eb802e00da2f3c0e706a914a615b82b50a510de602b80fc843b0ad410e826a865b00b417082f30bd50b9e028814105ce0de41964539856e0ad40d081a50a060bc4280453781ca14e2298c539022a13ea28dc2b50572146c2f385308a2f145c0978536866b0dfc19a445785a6123a0edc1b303d2076a1c6c2d108ad0d261c683488bf7040408445ef81a214ca286c031056a0ae42ac80a10bde14322fcc101020d0b5616a82fe803b007401e4287850e0a0415a826b047a08a2294c1a5034214a2295c37f06050b7e1bf82de8a5314ac17885288bef00bc028830900e512d600f803c85970b2c25a42d585aa17d618780fc8be7009402545ed806217b22f8c01d00950b96172805086730dfc19c45ef811203422f6c08d0145001602180d700a600122f5c037000201ba16bc2d700a10bbe1bf82ee86130bbc1bf82e485af0b9c04a806e81f703ec063c2d70625001607482b7056a03dc1aa830f000a00bc01982d509f2140418482f1018e092428142ed87120bb21a8c03700a20d4416e45e981d203f22f3c09101a10cde1c483368ac70aec13743218642158a2f2c2d7060d157e183805105ae0ba22acc08d01410d5607b8051061e0d461c482e286430adc15a805b01ee0c3c16a82e300a206640cd855905e2157a18ac31506410c5e03f8082853f04241c081c5871a0c5a0b2c29f02ca071218ac38f06290d2e0d881ba85b30e0c1a541c780da076c1aa82d906a2071a2f1c291048e0aca1a7c24704e10b6e084831d05b60d3c0dd45e18212177e17b831987060c62194c2a100da071a163c2c702890bc60a8818a821b0a5c094813902190a3e1c48328812b0de417840938126025414745dd829a05ba04bc09701950d861c683608bb708842ecc097015507660f481b303b1) (ReplayFast.packedGroup 6 0x159c048828f0b160234089858681230b74037c037007700542b34037806e168405785910b16015c2f540378b22006c02b803b0bd605ec2c58599009608842d1805f0b0d006e00a8567006e02bc2c885a100ae01bc16e801b007501be08782ed00dd00de2c580370b2101be2c3806f0b1100de00a8567002e043c02b803705ba0a3c2ca808d80ae039c07d813f01a603542c7812d012d022e0ce80a680e7067c01685870b12167c2ca805f0b1a01cc07a82cd0082033c07682890382070c1338599042605c202fc015063a159c2ca80f500be01e42c980b3015a16442d0858b0b3e015c00b81a70036029a02fc5670b2a03d42c4859f034e017c039c0570b21017e02f804105ae0464089801707fd006e0c0859c802b00540398598802b161c00485950162164c2c881130035002604585a10b1a08740048599012200f40eb858f001a00542c583d5011a05bc10980eb06020a1c1eb809c8013161c2c6808b0b42085410e859702ea05242cf81a502d20cf42f2833b012a002408a8594801302940048308811702d42cc808b0b2902d60bc80b50b4602ee189800d007902d605d858b0b2a02f42c983870a560c442c880e90b39022e05a80e30b1901ce2ce81670491006e073801b0ace015c03c80d08037039c08d821d03ae00f42cf85970b16003400d832b02820b340b785a304360884060401b85de14ac19a8073011607042c68263016a166c2ce85a10296006a039c0730b11032e02d859c8123165407885870b12045408882f30316031c2f280f30b1602442c8813f025a032c06980f8822301cc0e0803d001a05b2071c0bb0b1602f42c98387060a02540888389080a1622044c0e301111016039858687ff164c056858a814705ec0b480a300750ce6072859082f302d42c64167829205e40cd833902ce0e261c485868673164419c819b0066016c18e82e501ce16520bcc17902e609242b3431d80821622124c21d0b2d067e0cf859c83330c7416780d985a610f206bc0d701b203542d440d78b4a035c2e4403980b200e40c7819881df03bc124422584d208921f8c0d901ae16ea1f3c0a901850cc6116833087830f041f3856901aa15b21f3c0d701b215e21ebc0d50b210f562c582050b2d04d609b8134878315ac2bb80db0af50ec61d88418839f0a4414a81ce86cb016402b853e832b06541b2820c84f309e408343bf857e09c21d8c2d108390ade2148065084104a6094814481f703ec2f541e3852a0adc0f182c884a307f4128424f84d2093a034c12501520302007c00f00d108460fc8239042106b609d8144833306640d642c580c606f2112c1fd0449053e02d819d06a9029e01680a68037063c00d410d858a0512081c103021903a6074814e84a3095412842d7805e0b5a1c3c11101150c5e18b85df0bf50dd612d827085730aac0548228856b09641ba425385f20e1c158425184d20942113c097044e0ae413140318196094a000c0310001095e12b82b505910ae615482248243111c090840282b3056415c41c78366071a15cc15709110a8615c844302420ffa0e3c2a1038d037604d837901ba0bc41b442f5838a0bd21d7c09b06dd0e3e1c781d8869b0a0415281cc865306cc0f48328869701941a5431584b20c5216ac2d50699056e091815a86b708e41ad422982da08a211fc23f06b50e3e181835686db12bc16884b68573047c091840883c30a5412d81e7057106de0db81e303c1021607f8061023a17840424237859e108a107c25903f208dc107420b86da082a1c6c2d309750e2e24b82d109190d260c683488713070c2cf436f81fe041a1b6c35102150a9e0fa836e809f0a9c123836c804b0094027438381fe047c083431d88820b4421d4087863a0b9c043437f85220ae20c6c2d3031907d616981f486fb126c16884a486f7131c16884b882670e3422e4105826e0414099427f84fe0b4416984ac86eb090c138437386e6132c16884c086e70b4c16784c286df10bc168842a8693117c1688458862b07e411b8210853308ec14c42ff870207141a4810904f606ea15dc23906f50a661518320849b0b441698486826304c418a85f883ef07dc130824c84ff129c16784a883eb0b3c216418d859e116a0c4c23d04d5033614c829d088d013612a804d008200fc02285ad019a01340bec03f008601042d540cd82fa09740fa818d019a004c0c4404d82fa07d40c6825d0099081e0208043026107d612c81f504b60f520fac25b04ba00fc02183b104aa026c1eb80dd05760c9a0bec255078209641df832706e60ba4022803f04b60edc0c9825d075e010c1ba82f102fa081406e417d84b20efc12a83c1064e0dbc17f81f504b60edc10381550769028624a81550945022e04580f10141056e2058403023e107200dc01b02fa08140ad404b811e02aa013c027009509f60f381be839309fc13e81c880e3070c038437b83f2083a079c08b0141000602b80e5006a03cc16e8001006d0a0e04d810b06a20832075c0eb0bd908ae0fc8210844f08ac141822686f3026c106437784b2083a1b8c2a706db049c140430b86160cda1b5c1cd054a04ac2f143478b0a174c03a85c485b707e4114403980720d1a039c05f00e50ae615c8137059109d613a827705b50d96174836686c707d4104830b86160da21aec2a50bc50d6e151828084db09a413643538412)) (q (ReplayFast.packedGroup 6 0x90c0d6800b005202ac05f40ad847a04340764093826e0512024c0930092047406640498092034409180ad00420b4423d40d1812603361238116819712d40df40c782220eba01cc4b5007200f2048c15300db1044168840e805708e412c8091041e01b40af802a811b00940c68458804b02340124091854608ec1408315018e0242012c18d08b2091c0f6818d08b20094024c247012500960128455031a0a6422c4025842604cc0c684590862032c227841f0092116c13082470256009413585b28197096c0c6834f08b103160108016815b02b408b407980f2017412280c502560d32062c0c500f1017603c847f009e0172062c1cb018a103202ec05d002e120202ec0af0892091c19082a500ba1032062c04f015e0174224406d86b60244115405d88fa1194036805d084d02b6010811d08e100ce0198434815304ec12b40a1871e0ca204fc061085501a603483fc812b041400b4033806611d2049c30d02360512044c021002e0a82034c2d1080500ae15182bb042201a4044802b02c5021e1b5827e810713cc27882c880a3018404380e2808f0184041400f808e014407c400b8016003a048c1f904720a8c0568228811b091c01a407f84aa0d3a03dc2cf089604f42224073859e01cc21a4033813602bc222402d805a00cc2c0401f807a087400f40258be200940624021809e0ad401080e880d308e414040518006025406d85bc8043008402781d28043013c010403b826e035a010c0510236080c0a2810d057a03b414a82ab022a08f4034807b0076008404940518236041400cc051035a00c400c80d080f708f41f34051855602a4028406f81de1322014c029013d014611e8224802f02bc16780f7014e02bc167801700de014412f813b03c2005c0f3829505a607d416481e3090612c403f8217025e1442037c2af031a09fc07d81f480a3063416780d9013601ba00bc0af014e023400b807b011a005c0288099012205da046c113002f029c16780f7059e0234050801680df0b4c15780cb01fe01bc1b184bf00ae0dca050c051013203540508057012211e40668340814311dc1b7831b0596028410640d580de0cdc07f80cd86d20be408580610815005e167844d00a202640aa801705960e1406682b0811b029c11b808d046e0b3c0288099084a024607f829d04a6041a046c11f02460fda03dc11f0246101a028c2b500aa029c028405784aa0242028c051059e046415782a705a606b420d811b024a018406a80ca80a30b3c02b82cf02320abc16982a7087a026c024848f02aa0de406e819506be0d9c1b481ab05660ba417882f90326037c1c180fd01960c4418780690a560bf425f8051011a0a6c03d4119855e045e057834880d308f40344115847a00d2049c0af0125044e167845082230d441bc410f824a06b207dc06704ea0bfc15840f7855e056c09040a381ee028a07cc0950b7101ee0f98218808f011c03a83c0806305440b78013006101de03b807a8063080401840f781ee12ac0a98157093d03de0aa8157093103d60e6835d03a503ce11e825103fa022c134822681e30df4167805681df0b4425e40ed84d609ba075c10704ee0ac2074c05506f5038e08e8344818f07ec06340d7824e0512044c2390111035614e80ff053e0ac2061c061062d012e062804b0185034e1168374814f029c15a823500a9032e16782d308e5031e0ae8376816b0cc405a80c7059e032a068c2ad03a1032e24982330989031e1178235059e1252060c30d0289007e00f81be816b08b4092806903ae0f9a058c0a7071502be09c8128814f0b3c22b40a5836a074201dc28b0075028e24581590921025e12d8096813b07540c3407989020b3c2414055859e0e32029c0530b62016c2d7405380a601542eb407780f215fc03b856e80f301d403c85c080f716d42e7807b0ae5025e14a8306812b0fc40014091847a09b2047c08f056e018c0308452811f104c1fc8067080102360d180ee806f0aa401b408b84aa093a018c2550061022615182db015a08aa023c04701ae169a03ec06d00b901ce09e843680e3026c1b081c504f20822037c22f0615011e02380d70b8e036c2e5405f827609740f1405d80c2047403e82f506850166120837080af0b4c24e403b836a06e415c403982c209f201bc1ff02d6088a01ac25d04e1006e00d85b70ba201ec2ba401b803615c403c85c2803701dc03a858280330a141468116802f08d41064015833a00d2004c01902fe00e2003c14d0625000e01d80030b3a005c2cc817f0302165c2d085dd043601cc2d140038b3a000c0ce859e8007167400d8015000e163400485670b12165402080f10005006e02c803a802b00ec10980170b3200540b78151029a166c2cb80450035005600380148037006405340178b0e16740cd80070b1a00242b385890b3e165402c81c301d9005619c858c800f001c00a85670b0e16242cf859500f201042c980b3015a16842c8858b00ae039c00b859d0302022a003c5910196161c0038593016216540738567006e0b84063859f003602b42c5809105da017c2d1805d01ee01c406a85990bb6163a003c00706220b7c03740078236006c00a80070b3202342c580c5043e1764044858e811b023c13285e90b45001e00a8567006e0b7c016801b0b2a039c04680af00961684109859f034a0b9400380a2811b) (ReplayFast.packedGroup 6 0x1025603d4000804f000608740008299048e00a2001c001048e00041908285053204ac1b8804b058e032a000c1d303a2000c06980008007072c0118049056a03a400180af000a0dcc1a482a7005e0184105400583960ad40008011045a09a40458037013a0032001c03101d100060e5800f015e00040f0802c8003009c0e5800900020ad405780b9000e0264074801b03da0dca000c1cb015e0ad40078007000203a401381b50012000c00581e1001e050c04b8039000a00540f8400b839603c2001c01300060062002c09700720012004c1cb0015000e0048013011a031c00e400183960ad40578007000602bc0e582b501d2009c01780e903c2079c00d83730baa00ac00b810706360b2c19b800101e6007a00dc349002e0d8a00ac02101d2006c04d8025027a0052017c349013600ba001c0af000600b60e5802300920ad407482a7005a01841a4402d83320d2401680f08007072c00140278396009a018c00901e100be0078198804f009c011402d80120a0a015c07b0029002e0058022803701cc00d40298256012a008c01f002203a2005c0af0015005e08080ff002d004e0d4803e801f074c001c25d000604d401a80c9031209ba001c1ad0046046c02f8003015e0ad4014800f05a2005406180128053093402e400f811a003c01d4025801e00c2011c00f076100860078032803f003c037401d801e10ea00dc00f088100660078470802f003c2344015801e117a009c00f085d0046118803e801f003c15a8054801f003c0878016801f0b3c00780d8801b06dc0014001800202a2003c089003d000e00680070005003601280188007000c1b6400982aa00fa003c0af0035000e167801880030054004800700020a4414a8297016e12d401e801d004602f404782bf0586038416082930522020c27484eb09da000c10280db087d0026003800105820b0c14a82bf052e02dc16780a7096a007405e80e109ce150c28f808301b60fec21c80650865001e0208001077e001c05d8546800f000401f854902e608742a24001800e00042664007839e000415f826f077e14140e4803f000e05fc27e4001839e0efc11e81c902a20114000853f09aa002429e4001852a0afc16083bf047a07240a8826f000e065c1498291008a028c1898147001a004400981c1007e00bc00084df09c21374021818f0052039426980b30156008426b4029833a00a4015802d0306061400781eb0941000614a829702fe15842ad81a1008e14b4000807500d613ba023c0b3015600842a44045857e09bc1df81c9062600340088013000e070411e855509b614ec2ab819d008a000429380b3015600842a24045852a0a5c03a806b09d9010e1b2805b09a9010614b804905260a4404483b0807f02bc058801b00d900ee03c842b00760c5c257403b813e0232018c4850136112a00ac2bf04dd000600a8000805b00540d7402b802a033a014c01506a9009e0578125001500961688414803f01241d84019815e105c00f84b70016049400b8018803f02bc20b801b8256002a00cc2b50965005600c80150082010c00f8017012a008416783d3026202bc1e14019856a005400d8018803f005416782b507dd006e04c8103002a0b3c092800b0739006600b8015059e0fba00ac019002a006c16883f4803702bc020801b003e00941ca81cb072e01b40d981e903b60d5c181816505320cca012c01f004a0114020802703b207741f081cb07b5009e020835706b20c0c17582fb008e081c14c8333004e0e9c0e583a4804f01140d981e9014205941e2803b079d0096020804500d20ee40e583bb076a06cc0f481db01420d5c1d98303024e059411f8332803f06c400f806900c60e7a00fc04500820c7c1ab82d903620d2c0338390803700fc1de83990092006c1ee81cb07b2019400f83d100760f2402883a8803f0cbc103401b87320ef4020801b07a2081c19282e7008e0ea200dc3bd073200ec1e4807d0751006600a83eb07c6006c1ef81b30082011405781df004a0d6417d8207003201e200dc0af0396006c012401987da00ec05783cb004a00641ef81cb0037021c1cd80650361006602081ef038e0e6a00ac01500360e6c00d8019015e007c16883ac803f04dc026837f03c6079400f802705a20f6a013c041007e019c19682f705b206f4048839280370064057803b008200fc024801b009a0dfc0f280270052018c04082f706320b6416281bb04f604241da8153076d00a6022803f073e0e841d180650352054c0de82d50321009e020803f004a0f2c04283aa80370064057803b026e006c02681e2803700fc1dc83c700a20e9200cc07f015e0104022803f0086006401283ed00f20fa41d5820706460c9417182e703ee0c9c196833307ca021c0e5802a8033006416883d28033006400d801f85a20f0a00dc0450086081c19182d105c60fbc12583f2803300fc02c82d107860eb41e68051073900561fa82d107d5003e16980af011a031404d8017016a01c41c080b500420ac4075827306a5002e04980ad00fe00641638049015a01fc0f681d3003e015c01480a900620294016800b037e009c1a38077019a039c007833f02fa014c00d80150be9003e05f85d902fa003c0a7801a803f0b1c052801e815b02b406040cd8b7e173403a857c80530a540e9400b847a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10427 : (runProg 5 (evenMask 217) (s10427,get4 s10427 0) p10427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  intro h64 h76 h79 h80 h84 h96 h100 h104 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s10427 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2550 121),(R Z4797 u76 76),(R u1 Z5 1)⟩,⟨(R (R Z674 u16 16) u46 46),(R u121 Z2954 121),(R Z5570 u112 112),(R (R Z674 u16 16) u46 46)⟩,⟨(R u57 Z1242 57),Z3500,(R Z6208 u75 75),(R u57 Z1242 57)⟩,⟨Z1837,Z3859,Z6841,Z1837⟩⟩,⟨⟨(R u65 Z64 65),Z2658,(R Z4950 u78 78),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R u57 Z3034 57),(R Z5742 u127 127),(R Z938 u20 20)⟩,⟨Z1404,Z3589,Z6404,Z1404⟩,⟨(R u7 Z1992 7),(R (R Z4075 u78 78) u100 100),Z6899,(R u7 Z1992 7)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u120 Z2703 120),(R Z5312 u127 127),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u88 88),(R u126 Z3205 126),(R Z5848 u112 112),(R (R u84 Z1018 84) u88 88)⟩,⟨(R (R Z1578 u15 15) u32 32),Z3675,(R (R Z6524 u88 88) u111 111),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2189,Z4299,(R Z7128 u95 95),Z2189⟩⟩,⟨⟨Z452,Z2836,(R Z5419 u100 100),Z452⟩,⟨(R Z1128 u88 88),Z3357,(R Z6018 u111 111),(R Z1128 u88 88)⟩,⟨Z1756,Z3776,(R (R Z6678 u104 104) u111 111),Z1756⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z4619 u127 127),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R Z2582 u54 54) u58 58),(R Z4807 u76 76),(R u1 Z15 1)⟩,⟨Z811,(R u121 Z2960 121),(R Z5661 u100 100),Z811⟩,⟨(R (R Z1311 u30 30) u58 58),Z3517,(R Z6232 u75 75),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z1920 u69 69) u103 103),Z3866,(R Z6885 u77 77),(R (R Z1920 u69 69) u103 103)⟩⟩,⟨⟨(R u65 Z69 65),Z2663,(R Z5019 u78 78),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R u121 Z3058 121),(R (R Z5773 u112 112) u127 127),(R u84 Z952 84)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z3606,Z6424,(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2041,(R Z4091 u78 78),(R (R Z6906 u75 75) u88 88),Z2041⟩⟩,⟨⟨Z267,Z2735,(R Z5333 u112 112),Z267⟩,⟨Z1058,(R (R u126 Z3210 126) u128 128),(R Z5868 u127 127),Z1058⟩,⟨(R u1 Z1663 1),Z3708,(R Z6550 u104 104),(R u1 Z1663 1)⟩,⟨(R (R Z2241 u75 75) u111 111),Z4339,(R (R Z7204 u75 75) u88 88),(R (R Z2241 u75 75) u111 111)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R u120 Z2852 120),Z5429,(R (R Z487 u76 76) u78 78)⟩,⟨(R u7 Z1139 7),Z3388,Z6114,(R u7 Z1139 7)⟩,⟨Z1788,Z3783,Z6717,Z1788⟩,⟨Z2402,(R Z4659 u112 112),Z2402,Z2402⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2608,(R (R (R Z4848 u76 76) u100 100) u127 127),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R u126 (R u121 Z2992 121) 126),(R Z5696 u100 100),(R u65 Z843 65)⟩,⟨Z1346,Z3547,(R Z6256 u77 77),Z1346⟩,⟨(R Z1946 u46 46),(R (R Z3975 u76 76) u78 78),(R Z6890 u88 88),(R Z1946 u46 46)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2669,(R Z5201 u112 112),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z3095 u44 44) u58 58),(R (R Z5822 u112 112) u127 127),(R u84 Z1004 84)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3613,(R Z6452 u88 88),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2089 57),Z4211,(R Z6996 u104 104),(R u57 Z2089 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z2767,(R Z5372 u127 127),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1075 u69 69) u87 87),(R u64 (R u62 Z3267 62) 64),Z5976,(R (R Z1075 u69 69) u87 87)⟩,⟨(R u65 Z1698 65),Z3718,(R (R Z6592 u95 95) u111 111),(R u65 Z1698 65)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z4391,(R (R Z7252 u75 75) u104 104),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩⟩,⟨⟨(R Z515 u15 15),(R (R u120 (R (R Z2930 u88 88) u104 104) 120) u128 128),(R Z5492 u112 112),(R Z515 u15 15)⟩,⟨(R u7 Z1146 7),Z3427,Z6162,(R u7 Z1146 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z3806,(R Z6743 u104 104),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2415,(R Z4707 u127 127),Z2415,Z2415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2635,(R (R Z4887 u76 76) u112 112),(R u1 Z39 1)⟩,⟨Z864,(R u57 Z3019 57),Z5715,Z864⟩,⟨(R (R Z1393 u75 75) u95 95),Z3566,Z6352,(R (R Z1393 u75 75) u95 95)⟩,⟨(R u7 Z1981 7),(R Z4019 u76 76),Z6894,(R u7 Z1981 7)⟩⟩,⟨⟨(R Z164 u20 20),Z2694,(R Z5276 u127 127),(R Z164 u20 20)⟩,⟨(R u84 Z1011 84),(R u126 (R u121 Z3157 121) 126),(R Z5841 u112 112),(R u84 Z1011 84)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z3645,(R (R Z6500 u88 88) u95 95),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u121 Z2117 121),Z4275,Z7083,(R u121 Z2117 121)⟩⟩,⟨⟨(R u7 Z341 7),(R u126 (R u120 Z2809 120) 126),(R Z5401 u112 112),(R u7 Z341 7)⟩,⟨Z1082,Z3331,(R Z5996 u95 95),Z1082⟩,⟨Z1729,Z3741,Z6652,Z1729⟩,⟨(R (R Z2316 u46 46) u61 61),Z4559,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z554,(R u57 Z2946 57),(R Z5505 u127 127),Z554⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z3456,(R Z6188 u75 75),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z1825,Z3823,(R Z6795 u88 88),Z1825⟩,⟨(R u121 Z2535 121),(R (R Z4749 u76 76) u78 78),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2560,(R (R Z4798 u76 76) u127 127),(R u1 Z6 1)⟩,⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R u121 Z2955 121),(R (R Z5571 u112 112) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u121 Z1265 121),Z3501,(R Z6212 u75 75),(R u121 Z1265 121)⟩,⟨Z1885,Z3861,(R Z6843 u104 104),Z1885⟩⟩,⟨⟨(R u65 Z65 65),Z2660,(R (R Z4951 u78 78) u127 127),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R u121 Z3046 121),(R Z5746 u127 127),(R Z940 u20 20)⟩,⟨Z1410,Z3594,(R Z6408 u88 88),Z1410⟩,⟨(R u7 Z1993 7),(R Z4079 u78 78),Z6900,(R u7 Z1993 7)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u120 (R u84 Z2705 84) 120),Z5321,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u88 88),(R u126 Z3206 126),(R (R Z5849 u112 112) u127 127),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z3677,(R Z6526 u88 88),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2207,(R Z4311 u127 127),(R Z7132 u104 104),Z2207⟩⟩,⟨⟨Z453,Z2839,Z5423,Z453⟩,⟨(R u7 Z1132 7),Z3382,Z6052,(R u7 Z1132 7)⟩,⟨(R Z1760 u100 100),Z3778,(R Z6688 u104 104),(R Z1760 u100 100)⟩,⟨(R u126 Z2380 126),(R Z4623 u112 112),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z2585 u54 54) u58 58),(R (R Z4812 u76 76) u127 127),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R u121 Z2961 121),(R Z5670 u100 100),(R u1 Z814 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z3527,(R Z6244 u77 77),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z1923 u69 69) u103 103),Z3868,Z6887,(R (R Z1923 u69 69) u103 103)⟩⟩,⟨⟨(R u65 Z71 65),Z2664,(R (R Z5040 u78 78) u112 112),(R u65 Z71 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R u121 Z3059 121),Z5777,(R (R Z969 u67 67) u87 87)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z3609,Z6428,(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2043,(R (R Z4095 u78 78) u112 112),(R Z6920 u77 77),Z2043⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z2744 u54 54) u61 61),Z5338,(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1070 u69 69) u87 87),(R u64 Z3219 64),(R Z5871 u127 127),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u1 Z1666 1),Z3710,(R Z6576 u95 95),(R u1 Z1666 1)⟩,⟨(R u108 Z2271 108),(R Z4343 u112 112),(R (R Z7227 u75 75) u88 88),(R u108 Z2271 108)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z5430 u127 127),(R Z490 u76 76)⟩,⟨(R u7 Z1141 7),Z3390,(R Z6126 u88 88),(R u7 Z1141 7)⟩,⟨Z1805,Z3784,Z6719,Z1805⟩,⟨Z2404,(R Z4667 u112 112),Z2404,Z2404⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2613,(R Z4866 u76 76),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R u126 (R u121 Z2996 121) 126),(R (R Z5697 u100 100) u127 127),(R u65 Z845 65)⟩,⟨Z1347,Z3550,(R (R Z6260 u77 77) u95 95),Z1347⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z4007 u76 76),Z6891,(R (R Z1949 u46 46) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2674,(R Z5207 u127 127),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1005 84),(R Z3119 u128 128),(R Z5827 u127 127),(R u84 Z1005 84)⟩,⟨(R (R Z1496 u77 77) u95 95),Z3620,(R Z6460 u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u57 Z2095 57),Z4255,Z7000,(R u57 Z2095 57)⟩⟩,⟨⟨(R u7 Z337 7),Z2770,Z5380,(R u7 Z337 7)⟩,⟨Z1076,(R u64 (R u62 Z3276 62) 64),Z5978,Z1076⟩,⟨Z1723,Z3719,(R Z6600 u95 95),Z1723⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z4419 u127 127),(R (R Z7254 u75 75) u111 111),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩⟩,⟨⟨(R Z519 u15 15),(R u57 Z2939 57),(R (R Z5493 u112 112) u127 127),(R Z519 u15 15)⟩,⟨(R u7 Z1148 7),Z3428,Z6164,(R u7 Z1148 7)⟩,⟨Z1819,Z3808,(R (R Z6755 u75 75) u95 95),Z1819⟩,⟨(R u57 Z2509 57),(R Z4719 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2645,(R (R (R Z4888 u76 76) u112 112) u127 127),(R u1 Z45 1)⟩,⟨Z882,(R u57 Z3020 57),(R Z5736 u112 112),Z882⟩,⟨Z1394,Z3568,(R Z6360 u88 88),Z1394⟩,⟨(R u7 Z1984 7),(R (R Z4023 u76 76) u112 112),Z6895,(R u7 Z1984 7)⟩⟩,⟨⟨(R Z166 u20 20),(R u120 Z2697 120),(R Z5296 u112 112),(R Z166 u20 20)⟩,⟨(R u84 Z1012 84),(R u126 Z3197 126),(R (R Z5842 u112 112) u127 127),(R u84 Z1012 84)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z3647,(R Z6502 u88 88),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z4279,(R Z7084 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),(R u126 (R u120 Z2812 120) 126),(R (R Z5402 u112 112) u127 127),(R u7 Z344 7)⟩,⟨Z1088,Z3337,Z5998,Z1088⟩,⟨Z1735,Z3756,(R Z6654 u104 104),Z1735⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z4587 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z560,(R u57 Z2947 57),(R Z5508 u127 127),Z560⟩,⟨(R (R Z1206 u32 32) u56 56),Z3458,(R (R Z6192 u75 75) u88 88),(R (R Z1206 u32 32) u56 56)⟩,⟨Z1828,Z3825,(R Z6818 u88 88),Z1828⟩,⟨(R u121 Z2541 121),(R (R Z4783 u76 76) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2576,(R Z4799 u76 76),(R u1 Z10 1)⟩,⟨(R (R Z677 u30 30) u46 46),(R u121 Z2956 121),Z5575,(R (R Z677 u30 30) u46 46)⟩,⟨(R u121 Z1274 121),Z3503,(R (R Z6214 u75 75) u104 104),(R u121 Z1274 121)⟩,⟨Z1893,Z3862,(R Z6845 u111 111),Z1893⟩⟩,⟨⟨(R u65 Z67 65),Z2661,(R (R Z4965 u78 78) u127 127),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R u121 Z3047 121),(R Z5752 u127 127),(R Z941 u20 20)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z3595,(R Z6416 u95 95),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u7 Z1995 7),(R Z4083 u78 78),(R Z6903 u75 75),(R u7 Z1995 7)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u84 Z2707 84),Z5325,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u88 88),(R u126 Z3208 126),(R Z5856 u127 127),(R (R u84 Z1022 84) u88 88)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z3689,Z6538,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R Z2210 u44 44),(R Z4323 u100 100),(R Z7134 u111 111),(R Z2210 u44 44)⟩⟩,⟨⟨Z456,(R Z2849 u56 56),(R Z5424 u112 112),Z456⟩,⟨(R u7 Z1135 7),Z3385,(R Z6068 u95 95),(R u7 Z1135 7)⟩,⟨Z1773,Z3780,(R Z6708 u111 111),Z1773⟩,⟨(R u126 Z2382 126),(R Z4651 u112 112),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z2586 u54 54) u58 58),(R (R Z4819 u76 76) u112 112),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R u121 Z2963 121),(R (R Z5691 u100 100) u112 112),(R u1 Z823 1)⟩,⟨Z1336,Z3534,(R Z6248 u77 77),Z1336⟩,⟨Z1924,Z3875,Z6888,Z1924⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z2666,(R (R (R Z5041 u78 78) u112 112) u127 127),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R u121 Z3060 121),(R Z5788 u127 127),(R u84 Z998 84)⟩,⟨Z1447,Z3610,(R Z6430 u104 104),Z1447⟩,⟨(R Z2053 u56 56),(R (R Z4119 u78 78) u127 127),(R Z6926 u77 77),(R Z2053 u56 56)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z2745 u61 61),(R (R Z5362 u100 100) u127 127),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1072 u69 69) u87 87),Z3231,(R Z5962 u75 75),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u65 Z1689 65),Z3712,(R Z6580 u95 95),(R u65 Z1689 65)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z4367 u127 127),(R (R Z7238 u75 75) u88 88),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩⟩,⟨⟨Z503,(R (R u120 (R Z2926 u88 88) 120) u128 128),(R Z5463 u127 127),Z503⟩,⟨(R u7 Z1143 7),Z3422,Z6138,(R u7 Z1143 7)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z3801,(R Z6720 u88 88),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2407,(R (R Z4671 u112 112) u127 127),Z2407,Z2407⟩⟩⟩,⟨⟨⟨Z35,Z2623,(R (R Z4876 u76 76) u112 112),Z35⟩,⟨(R u65 Z847 65),(R u126 (R u121 Z2997 121) 126),(R (R Z5701 u100 100) u127 127),(R u65 Z847 65)⟩,⟨Z1358,Z3563,(R Z6288 u77 77),Z1358⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z4011 u76 76),(R Z6892 u95 95),(R (R Z1950 u46 46) u54 54)⟩⟩,⟨⟨Z159,Z2680,Z5220,Z159⟩,⟨(R u84 Z1006 84),(R u126 (R u121 Z3155 121) 126),(R Z5834 u127 127),(R u84 Z1006 84)⟩,⟨(R (R Z1497 u77 77) u95 95),Z3635,(R Z6484 u111 111),(R (R Z1497 u77 77) u95 95)⟩,⟨(R u121 Z2112 121),(R Z4267 u100 100),(R (R Z7044 u75 75) u95 95),(R u121 Z2112 121)⟩⟩,⟨⟨(R u7 Z338 7),(R u126 (R u120 Z2800 120) 126),(R Z5398 u112 112),(R u7 Z338 7)⟩,⟨Z1077,Z3318,(R Z5986 u88 88),Z1077⟩,⟨Z1724,Z3735,(R Z6610 u104 104),Z1724⟩,⟨Z2295,Z4531,(R (R Z7534 u95 95) u104 104),Z2295⟩⟩,⟨⟨Z548,(R u57 Z2940 57),Z5497,Z548⟩,⟨(R u7 Z1149 7),Z3433,(R (R Z6172 u75 75) u77 77),(R u7 Z1149 7)⟩,⟨Z1821,Z3809,(R (R Z6759 u75 75) u104 104),Z1821⟩,⟨(R u57 Z2512 57),(R Z4731 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2646,(R (R Z4903 u76 76) u127 127),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R u57 Z3022 57),(R (R Z5737 u112 112) u127 127),(R Z887 u20 20)⟩,⟨Z1397,Z3569,(R Z6368 u95 95),Z1397⟩,⟨(R u7 Z1986 7),(R (R Z4047 u76 76) u127 127),(R Z6896 u104 104),(R u7 Z1986 7)⟩⟩,⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R u120 (R u84 Z2699 84) 120),(R (R Z5297 u112 112) u127 127),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u84 Z1016 84),(R u126 Z3199 126),(R Z5845 u112 112),(R u84 Z1016 84)⟩,⟨Z1566,Z3649,(R Z6510 u88 88),Z1566⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z4283,(R Z7107 u88 88),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),(R u126 (R u120 Z2813 120) 126),(R Z5414 u127 127),(R u1 Z389 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z3351,Z6006,(R (R Z1101 u30 30) u54 54)⟩,⟨Z1744,Z3763,(R Z6664 u111 111),Z1744⟩,⟨(R (R Z2319 u46 46) u61 61),Z4591,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R u121 Z2949 121),(R Z5552 u112 112),(R (R Z569 u16 16) u44 44)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z3489,(R Z6202 u75 75),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z1830,Z3830,(R Z6829 u88 88),Z1830⟩,⟨(R u121 Z2544 121),(R (R Z4792 u76 76) u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z2581 u54 54) u58 58),(R Z4802 u76 76),(R u1 Z14 1)⟩,⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R u121 Z2958 121),(R Z5586 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3505,(R (R Z6224 u75 75) u111 111),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z1919 u69 69) u103 103),Z3864,(R Z6884 u75 75),(R (R Z1919 u69 69) u103 103)⟩⟩,⟨⟨(R u65 Z68 65),Z2662,(R (R Z4972 u78 78) u112 112),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R u121 Z3048 121),(R Z5772 u112 112),(R Z942 u20 20)⟩,⟨(R u96 Z1427 96),Z3596,Z6418,(R u96 Z1427 96)⟩,⟨(R u7 Z1997 7),(R Z4087 u78 78),(R Z6905 u75 75),(R u7 Z1997 7)⟩⟩,⟨⟨Z247,(R u120 (R u84 Z2710 84) 120),(R Z5326 u127 127),Z247⟩,⟨Z1046,(R u126 Z3209 126),(R Z5862 u127 127),Z1046⟩,⟨Z1659,Z3691,Z6542,Z1659⟩,⟨(R Z2212 u44 44),Z4331,(R Z7203 u75 75),(R Z2212 u44 44)⟩⟩,⟨⟨Z459,(R Z2850 u56 56),Z5427,Z459⟩,⟨(R u7 Z1137 7),Z3386,Z6094,(R u7 Z1137 7)⟩,⟨Z1787,Z3782,Z6713,Z1787⟩,⟨(R u126 Z2391 126),(R Z4655 u112 112),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2607,(R (R (R Z4842 u76 76) u100 100) u112 112),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R u121 Z2964 121),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u65 Z840 65)⟩,⟨Z1341,Z3545,(R (R Z6252 u77 77) u88 88),Z1341⟩,⟨Z1925,Z3881,Z6889,Z1925⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2668,(R (R Z5056 u78 78) u127 127),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1000 84),Z3071,(R Z5821 u112 112),(R u84 Z1000 84)⟩,⟨Z1461,Z3611,(R Z6440 u111 111),Z1461⟩,⟨(R Z2054 u56 56),Z4191,(R Z6982 u88 88),(R Z2054 u56 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z2766,(R Z5366 u112 112),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R Z1073 u69 69) u87 87),(R u64 (R u62 Z3265 62) 64),(R Z5968 u77 77),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u65 Z1692 65),Z3713,(R (R Z6584 u95 95) u104 104),(R u65 Z1692 65)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z4375 u100 100),(R (R Z7248 u75 75) u95 95),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩⟩,⟨⟨(R Z514 u15 15),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R Z5481 u112 112),(R Z514 u15 15)⟩,⟨(R u7 Z1145 7),Z3425,(R Z6150 u104 104),(R u7 Z1145 7)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z3805,(R Z6739 u95 95),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2413,(R Z4691 u127 127),Z2413,Z2413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2632,(R (R Z4882 u76 76) u127 127),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R u126 (R u121 Z2998 121) 126),(R (R Z5707 u100 100) u127 127),(R u65 Z849 65)⟩,⟨(R (R Z1390 u75 75) u95 95),Z3564,(R Z6292 u77 77),(R (R Z1390 u75 75) u95 95)⟩,⟨(R Z1971 u104 104),(R Z4015 u76 76),Z6893,(R Z1971 u104 104)⟩⟩,⟨⟨(R Z162 u20 20),(R u120 Z2693 120),Z5233,(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),(R u126 (R u121 Z3156 121) 126),(R Z5837 u127 127),(R u84 Z1010 84)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z3642,Z6492,(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u121 Z2115 121),Z4271,(R (R Z7048 u75 75) u104 104),(R u121 Z2115 121)⟩⟩,⟨⟨(R u7 Z340 7),(R u126 Z2807 126),(R Z5399 u112 112),(R u7 Z340 7)⟩,⟨Z1079,Z3326,Z5990,Z1079⟩,⟨Z1726,Z3737,(R Z6618 u111 111),Z1726⟩,⟨Z2310,Z4539,(R (R Z7692 u88 88) u104 104),Z2310⟩⟩,⟨⟨Z549,(R u57 Z2941 57),(R Z5502 u127 127),Z549⟩,⟨(R (R Z1203 u20 20) u32 32),Z3454,(R Z6184 u75 75),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1822,Z3818,Z6794,Z1822⟩,⟨(R u57 Z2518 57),(R (R Z4736 u76 76) u78 78),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2649,(R (R Z4945 u78 78) u112 112),(R u65 Z63 65)⟩,⟨Z915,(R u57 Z3032 57),Z5741,Z915⟩,⟨Z1398,Z3570,Z6394,Z1398⟩,⟨(R u7 Z1987 7),(R Z4059 u78 78),(R Z6898 u111 111),(R u7 Z1987 7)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u84 Z2701 84),Z5301,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1017 84) u88 88),(R u126 Z3204 126),(R (R Z5846 u112 112) u127 127),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R Z1574 u15 15) u32 32),Z3670,(R (R Z6514 u88 88) u104 104),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2187,Z4291,(R Z7118 u88 88),Z2187⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z2818 126),(R Z5417 u127 127),(R u1 Z398 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z3353,(R Z6010 u104 104),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1746,Z3775,Z6672,Z1746⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z4595 u112 112),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z609,(R u121 Z2952 121),(R Z5566 u112 112),Z609⟩,⟨(R u57 Z1239 57),Z3498,(R Z6204 u75 75),(R u57 Z1239 57)⟩,⟨Z1831,Z3854,(R Z6839 u95 95),Z1831⟩,⟨(R u121 Z2547 121),(R Z4793 u76 76),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10427 ok10427)
