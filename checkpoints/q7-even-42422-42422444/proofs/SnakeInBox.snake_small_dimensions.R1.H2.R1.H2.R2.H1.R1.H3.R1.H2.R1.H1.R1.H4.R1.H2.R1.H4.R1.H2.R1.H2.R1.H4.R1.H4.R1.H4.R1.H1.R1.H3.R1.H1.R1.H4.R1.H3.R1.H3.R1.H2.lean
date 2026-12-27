import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s30030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749699509993516) (lf 57349) (lf 57349)) (node (lf 8633913991695749628042) (lf 737366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053954476615417994) (lf 1080989262411497558) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1859763) (lf 7453340366678639755276) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 954873081494143048) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 8855491092258906521644) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 1103478676735262756) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 882786897804951572) (lf 3293455) (lf 3293455))) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 8412616117599299239990) (lf 12685107357) (lf 12685107357)) (node (lf 57731139264581) (lf 5682272789415183171592) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211591) (lf 738675008263716890) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 8855464061865049227292) (lf 2214846491) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 954873078205808712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129207851638955) (lf 7453376393276635529224) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375481) (lf 828755796904312874) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597575) (lf 109960223064116) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 131957099724906) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 9150621013826612281444) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023655) (lf 6789077440436839301140) (lf 2023655) (lf 2023655))) (node (node (lf 112711552868493) (lf 112159514902604) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855654) (lf 1053944574500094004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 1103478677137915946) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227941) (lf 882787994900365334) (lf 3227941) (lf 3227941))) (node (node (lf 5838921751) (lf 837755296490618908) (lf 5838921751) (lf 5838921751)) (node (lf 12819325111) (lf 1080963973643976758) (lf 12819325111) (lf 12819325111)) (node (lf 1892455) (lf 6789095448238279049224) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 909818389160312864) (lf 3293521) (lf 3293521))) (node (node (lf 11476983971) (lf 131952938975276) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1117002666804461640) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8855504637150434525356) (lf 6493920523659648335884) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 85771235524636) (lf 7674737344151785357360) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 4630683653) (lf 136348770959412) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 8855256905078282829868) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1103496267042521096) (lf 7449731147) (lf 7449731147)) (node (lf 1941725) (lf 7969687075554907602964) (lf 1941725) (lf 1941725))) (node (node (lf 1433739) (lf 1053958868151468043) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 116554004594740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 1103492972668338246) (lf 16711885001) (lf 16711885001)) (node (lf 3506477) (lf 792716004769005590) (lf 3506477) (lf 3506477))) (node (node (lf 3825475605) (lf 9150404801462079504412) (lf 3825475605) (lf 3825475605)) (node (lf 13356277955) (lf 8855337977568157040698) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 7305649318299359805448) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 1071967769371164704) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 116560447045686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1117004865827684428) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211049) (lf 6125012663782550487052) (lf 7584211049) (lf 7584211049)) (node (lf 1080949681804935196) (lf 7453367415764194721854) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 581639) (lf 954865381221548043) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 9150485875051465343020) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 1103478675661520916) (lf 132505178579089) (lf 132505178579089)) (node (lf 3383707) (lf 7453232284685629177876) (lf 3383707) (lf 3383707))) (node (node (lf 14026940557) (lf 131950724382810) (lf 14026940557) (lf 14026940557)) (node (lf 32439015923739) (lf 1035953265466703924) (lf 32439015923739) (lf 32439015923739)) (node (lf 14765719760) (lf 630578716770140168) (lf 14765719760) (lf 14765719760)) (node (lf 3522871) (lf 7674755344256643710998) (lf 3522871) (lf 3522871))) (node (node (lf 102264984453258) (lf 9150503880653881835548) (lf 102264984453258) (lf 102264984453258)) (node (lf 117111478853827) (lf 8486529196882861523002) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642313) (lf 792708308187611144) (lf 66528037642313) (lf 66528037642313)) (node (lf 3441003) (lf 882795693897973796) (lf 3441003) (lf 3441003))) (node (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1117009263874195540) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506990543024) (lf 936825693675978764) (lf 132506990543024) (lf 132506990543024)) (node (lf 1106006) (lf 972886378143219782) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 286731) (lf 918828887084204043) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 16643981398) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1117019159478976598) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 882782499758440460) (lf 2007269) (lf 2007269))) (node (node (lf 1663115) (lf 1026930675263766600) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 900819985864507444) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1103496268921569316) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293463) (lf 7674755343157132083220) (lf 3293463) (lf 3293463))) (node (node (lf 5704491029) (lf 126454307012636) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339044) (lf 6493929528659879837704) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342663) (lf 7453250302382673575962) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 9150666010240467468316) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 8855392028460266979400) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1062978719843958954) (lf 7674755336560062316552) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3473785) (lf 7453376411968333201450) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335443) (lf 5771788299) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 900814488306352172) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 8855491124144743727206) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121032793) (lf 7674521155976508391444) (lf 8121032793) (lf 8121032793))) (node (node (lf 7526974222789667537028) (lf 1080976068271767563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 954873077803057204) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 1103490772168654896) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 972859988789952534) (lf 3227943) (lf 3227943))) (node (node (lf 12215050374) (lf 85767678754844) (lf 12215050374) (lf 12215050374)) (node (lf 12819341489) (lf 9150611981338590085174) (lf 12819341489) (lf 12819341489)) (node (lf 57731273252903) (lf 7674539163777948139528) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 101162049536032) (lf 3424597) (lf 3424597))) (node (node (lf 15235113123) (lf 13422362676) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 9150611991234194735176) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 7305577262904345001996) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 900805696441352220) (lf 936845486496284720) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 11074084997) (lf 954863182198259723) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 837764094731173932) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434573) (lf 1103463281961631756) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023663) (lf 855765297221861396) (lf 2023663) (lf 2023663))) (node (node (lf 1140957193) (lf 1117009263874179083) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1080980466318344244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 190221619118106) (lf 1103512763877933126) (lf 190221619118106) (lf 190221619118106)) (node (lf 3244337) (lf 828744801788035094) (lf 3244337) (lf 3244337))) (node (node (lf 5973155861) (lf 9150422815860589019164) (lf 5973155861) (lf 5973155861)) (node (lf 13624729795) (lf 8412634134196832010298) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 6272640657369000624136) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375461) (lf 7453250307880231714852) (lf 3375461) (lf 3375461))) (node (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 8855464088253328293964) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584210993) (lf 7231817308207136849932) (lf 7584210993) (lf 7584210993)) (node (lf 425995) (lf 972881980096708670) (lf 425995) (lf 425995)))) (node (node (node (lf 1630343) (lf 102263910252602) (lf 1630343) (lf 1630343)) (node (lf 1369155862660497424) (lf 8634031084182186917932) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16174948497) (lf 1103500665894404116) (lf 16174948497) (lf 16174948497)) (node (lf 3260681) (lf 7453277320681902964756) (lf 3260681) (lf 3260681))) (node (node (lf 936845489248239752) (lf 1080989264223535204) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105016045559979) (lf 1080990361923141684) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181492323) (lf 7453115184498247565320) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 936831192845123606) (lf 3473723) (lf 3473723))) (node (node (lf 15944730714125) (lf 8486457122796149047324) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 8855491099955487916090) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 7674674271766769500168) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 936838889426518052) (lf 3244399) (lf 3244399))) (node (node (lf 90068884478223274941366282) (lf 136352864600136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972891882211819656) (lf 8855464092651374805076) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 811091) (lf 6272640659568023879692) (lf 811091) (lf 811091)) (lf 15301640203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94564040146955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351104630041640972) (lf 16643981402) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 1080989262411497562) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147479) (lf 7674755338759085572108) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 1035937874786959432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387139475112869908) (lf 1080963973643681844) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307415701) (lf 1103475378334548006) (lf 119311307415701) (lf 119311307415701)) (node (lf 3375389) (lf 1071938082557460500) (lf 3375389) (lf 3375389))) (node (node (lf 117108525670533) (lf 6715389547731715719196) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732412989545260630046) (lf 8486457137089800208438) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130307497681061) (lf 7305586267904576503816) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375437) (lf 828747000811290650) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 47834057990211) (lf 1035937872303800392) (lf 47834057990211) (lf 47834057990211)) (node (lf 15906726093) (lf 936823496263729160) (lf 15906726093) (lf 15906726093)) (node (lf 3219847) (lf 7453313364872084783152) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 125351036878859) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 94564040212524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1103463281693196296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905775325369) (lf 6272586620770541846548) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 253969) (lf 1117004867103031372) (lf 253969) (lf 253969)) (node (lf 135802505339063) (lf 1035937872303685684) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901719) (lf 134701986414640) (lf 8120901719) (lf 8120901719)) (node (lf 3162411) (lf 7453232285785140805654) (lf 3162411) (lf 3162411))) (node (node (lf 5972877333) (lf 1116978477548339228) (lf 5972877333) (lf 5972877333)) (node (lf 12752224440) (lf 9150666024534118629430) (lf 12752224440) (lf 12752224440)) (node (lf 61029808136231) (lf 828737101985218568) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 107759119400992) (lf 3359063) (lf 3359063))) (node (node (lf 55528894341157) (lf 737332) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 8855491107652069310536) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 666609717644263436) (lf 16175194347) (lf 16175194347)) (node (lf 954848892238331932) (lf 7674737348549831868472) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13221601413) (lf 1026920777309929483) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 7527172396562072010796) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 1103492968776024076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510730430) (lf 936830091722489876) (lf 16510730430) (lf 16510730430))) (node (node (lf 2214731785) (lf 131950455947350) (lf 2214731785) (lf 2214731785)) (node (lf 66524279136309) (lf 126450683002932) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810589) (lf 134704133898320) (lf 1810589) (lf 1810589)) (node (lf 3375413) (lf 7305793441184017317910) (lf 3375413) (lf 3375413))) (node (node (lf 5973155849) (lf 900805693421453340) (lf 5973155849) (lf 5973155849)) (node (lf 15235375299) (lf 8855392020763685584954) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 6789167505832317108232) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 7969786163542802956324) (lf 3506533) (lf 3506533))) (node (node (lf 88859811120685952352403462) (lf 125356808634426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 8855491109851092566092) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454063665) (lf 7969687071156861091852) (lf 62129454063665) (lf 62129454063665)) (node (lf 12214951990) (lf 7674755369545411149892) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 900799099506311300) (lf 1080966174210916410) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686289) (lf 1053936877918928940) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 1103496267982045206) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 7453313349478921994260) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 1080992560946429963) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 7822257256844736544822) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 666607513789169672) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 828746997589868570) (lf 3244351) (lf 3244351))) (node (node (lf 103914386186389) (lf 85767947468828) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377215173) (lf 918844280918343752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630361895557480490) (lf 7674701293364533772296) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 7453313359374526644262) (lf 3482023) (lf 3482023))) (node (node (lf 129204227498147) (lf 126457528238156) (lf 129204227498147) (lf 129204227498147)) (node (lf 50032947060803) (lf 8855491114249139077204) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 7969759128750899150860) (lf 2023669) (lf 2023669)) (lf 15704580202)))) (node (node (node (node (lf 1335429) (lf 1080958477897957420) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 136354743648356) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301387) (lf 1080992560946430042) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986667575) (lf 972854492306014220) (lf 7986667575) (lf 7986667575))) (node (node (lf 95117487743109) (lf 1080973870792310856) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 954865381221548084) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 1103496269055787046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211553) (lf 7453178242589612261398) (lf 3211553) (lf 3211553))) (node (node (lf 116558232961156) (lf 8633850931400998748188) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292335) (lf 1035927976699150390) (lf 12819292335) (lf 12819292335)) (node (lf 1099008066820260004) (lf 675614717875765256) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539277) (lf 936833391868379162) (lf 3539277) (lf 3539277))) (node (node (lf 11208532131) (lf 11543461932) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1026930672914874440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177901) (lf 666609712812425228) (lf 16175177901) (lf 16175177901)) (node (lf 10470088732) (lf 7453367408067613327408) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 4630585349) (lf 131948911951879) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 1116987273641361452) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1103478674856214536) (lf 5436465227) (lf 5436465227)) (node (lf 1121531563521802424) (lf 7231817312605183361044) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81605370723245044590002182) (lf 1026937272333533268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841255) (lf 1026932871938015284) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 1103496271069052996) (lf 8120901705) (lf 8120901705)) (node (lf 3309867) (lf 765694407004733462) (lf 3309867) (lf 3309867))) (node (node (lf 3825393673) (lf 819740899860201500) (lf 3825393673) (lf 3825393673)) (node (lf 1597507) (lf 900822186095870010) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 936823494652723208) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 108858631045152) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565667) (lf 16107044916) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 954875277229064268) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943791) (lf 7453160222693544607756) (lf 16040943791) (lf 16040943791)) (node (lf 1035913685531148316) (lf 909828286778523704) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1105927) (lf 1116992772475125814) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 8412616112101741101100) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579145) (lf 1103464382010146836) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293443) (lf 7453223277486374420500) (lf 3293443) (lf 3293443))) (node (node (lf 5436088337) (lf 128649974726667) (lf 5436088337) (lf 5436088337)) (node (lf 16644513974) (lf 125351037190196) (lf 16644513974) (lf 16644513974)) (node (lf 1810649) (lf 134706147213416) (lf 1810649) (lf 1810649)) (node (lf 3506485) (lf 7453376400973216923670) (lf 3506485) (lf 3506485))) (node (node (lf 102814874558611) (lf 8855337961075482624028) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 1080966172667199546) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 765686710423339016) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309929) (lf 7453340379872779288612) (lf 3309929) (lf 3309929))) (node (node (lf 1035923583015338118) (lf 112163608428616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 1026937269984608340) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507124990160) (lf 855760899175350284) (lf 132507124990160) (lf 132507124990160)) (node (lf 13690830859) (lf 972885278631592004) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 1138699) (lf 918844284206678088) (lf 1138699) (lf 1138699)) (node (lf 1080961229026328720) (lf 1116987273641672748) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 134703462531104) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 7969849205141493235732) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 846779546229620890) (lf 7527172402059630149686) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772442819) (lf 7453151213295266594824) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 909811792090497050) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873428) (lf 1116978477548617756) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747289221) (lf 8633995070778330677320) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900137643) (lf 7453367386077380771848) (lf 130307900137643) (lf 130307900137643)) (node (lf 3473779) (lf 7453277332776530870314) (lf 3473779) (lf 3473779))) (node (node (lf 6862972516324592599178) (lf 125358553464916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 126450683035734) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 792710507210866700) (lf 2023651) (lf 2023651)) (lf 16107266160))))) (node (node (node (node (node (lf 155653) (lf 900814492534374444) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 15301640278) (lf 1417261) (lf 1417261)) (node (lf 128656485138570) (lf 1117018059967332438) (lf 128656485138570) (lf 128656485138570)) (node (lf 1728691) (lf 7305793435686459179020) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 109960223178824) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 9150638997438796218412) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 1103489671851704356) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326223) (lf 7674737328758622568468) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 10469687324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548461) (lf 8486403093894271664182) (lf 1548461) (lf 1548461)) (node (lf 55531981545509) (lf 675614713043927048) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227975) (lf 6272640667264605274138) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 8634112140179386712092) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 8412670170690432434248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071986469458690250) (lf 7674737322161552801800) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3408249) (lf 7453340383171314171946) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204363) (lf 112159514787892) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 136355146301546) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 8855491123045232099428) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023607) (lf 7231799298206673846292) (lf 2023607) (lf 2023607))) (node (node (lf 112711552835717) (lf 1026932871938015243) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 1080966172666970164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 1103500667370799146) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309861) (lf 891795194289324054) (lf 3309861) (lf 3309861))) (node (node (lf 84023517546408279781031942) (lf 900805692213329948) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325103) (lf 1116992771199811638) (lf 12819325103) (lf 12819325103)) (node (lf 65428391796839) (lf 7010456377123196321800) (lf 65428391796839) (lf 65428391796839)) (node (lf 3342673) (lf 909820588183601184) (lf 3342673) (lf 3342673))) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 8486529204579442917448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 6789068428839538032652) (lf 1957999) (lf 1957999)) (node (lf 819740897712504843) (lf 891809490222497840) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 4630814725) (lf 837769595577647158) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1103500665089097736) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 747678904554356756) (lf 1941693) (lf 1941693))) (node (node (lf 1433735) (lf 1080980467862077524) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 116554273030196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204616) (lf 1103496271203270726) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522861) (lf 7231952421693516349462) (lf 3522861) (lf 3522861))) (node (node (lf 5972959253) (lf 7822257242551085383708) (lf 5972959253) (lf 5972959253)) (node (lf 13624713411) (lf 9150485882748046737466) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 7453223270889304653832) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539291) (lf 114356189265952) (lf 3539291) (lf 3539291))) (node (node (lf 125355399856260) (lf 12214550582) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745221) (lf 1080976068271882316) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913489) (lf 6272586616372495335436) (lf 62129856913489) (lf 62129856913489)) (node (lf 1116978478823964700) (lf 882809987549134910) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1122439) (lf 954865384912748602) (lf 1122439) (lf 1122439)) (node (lf 1369121227842879504) (lf 8855355984270085161004) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16174948553) (lf 1103483073708097556) (lf 16174948553) (lf 16174948553)) (node (lf 3178761) (lf 7453250299084138692628) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 136348770959450) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814629418) (lf 1053967664244621364) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 6051162634893771505672) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7969903249436533407766) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 954848888681562140) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 8634103149472806371386) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282160193960349040712) (lf 7010591485112017682440) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457387) (lf 7453376408669798318116) (lf 3457387) (lf 3457387))) (node (node (lf 32438747504683) (lf 126457259802696) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311039013001) (lf 1026937269984641108) (lf 119311039013001) (lf 119311039013001)) (node (lf 974947) (lf 7453223273088327909388) (lf 974947) (lf 974947)) (node (lf 1106010) (lf 972891875701358672) (lf 1106010) (lf 1106010))))) (node (node (node (node (lf 548875) (lf 954857688331354156) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 15301640282) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1080992560946430038) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 7453376395475658784780) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 1026930672914726923) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 100061329932340) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 1103500666968145956) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195163) (lf 909808495569223700) (lf 3195163) (lf 3195163))) (node (node (lf 5704687637) (lf 131951865233436) (lf 5704687637) (lf 5704687637)) (node (lf 11732412989545260630046) (lf 8855355989767643299894) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603336999258325028) (lf 6789077433839769534472) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162443) (lf 765696606027989018) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 11543150636) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 1071985919098699946) (lf 7969903241739952013320) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3506553) (lf 7674755355251759988778) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597587) (lf 9328836660) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 918828887084269612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 9150666050922397696102) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032761) (lf 7969669061156398088212) (lf 8121032761) (lf 8121032761))) (node (node (lf 7527046280383705464964) (lf 1080976070084001868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957911) (lf 109956934729780) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 1103492971191943216) (lf 5973401685) (lf 5973401685)) (node (lf 3260711) (lf 82470351667222) (lf 3260711) (lf 3260711))) (node (node (lf 2214780949) (lf 1026906483658752028) (lf 2214780949) (lf 2214780949)) (node (lf 12819308721) (lf 8855473083357955145782) (lf 12819308721) (lf 12819308721)) (node (lf 61029808365607) (lf 7969687068957837836296) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473749) (lf 909831583300042784) (lf 3473749) (lf 3473749))) (node (node (lf 8338730055520019054755) (lf 13690830900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8634112164368642523208) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143398363182) (lf 7453151215494289850380) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 900805696709787676) (lf 972874283515314224) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 13221568645) (lf 954863185889493046) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 8633913990591875072044) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434569) (lf 1103472078054785036) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577847487) (lf 882786895388737556) (lf 16577847487) (lf 16577847487))) (node (node (lf 2214731789) (lf 1117009265149542484) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 1117009263874179124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 1103496271471706186) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260721) (lf 7453340372176197894166) (lf 3260721) (lf 3260721))) (node (node (lf 3825475593) (lf 7527172387765978988572) (lf 3825475593) (lf 3825475593)) (node (lf 14161600707) (lf 8855355991966666555450) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 7453232278088559411208) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391845) (lf 7969759141945038684196) (lf 3391845) (lf 3391845))) (node (node (lf 10846928735012479320070) (lf 131953610063926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 9150611993433217990732) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856716849) (lf 7305604284502109274124) (lf 62129856716849) (lf 62129856716849)) (node (lf 1138740) (lf 7674737355146901635140) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1140924421) (lf 1026922976333217803) (lf 1140924421) (lf 1140924421)) (node (lf 11879702701) (lf 8855392013067104190508) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823225868432) (lf 134700107366420) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3293449) (lf 7674638249566820237332) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 1117018059967332363) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 1117021358502264884) (lf 103916399583387) (lf 103916399583387)) (node (lf 15504023779) (lf 7969624018563054534664) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 972859989864153110) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 8634031075386093895708) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747322053) (lf 9150639005135377612858) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545429098570) (lf 7969822176946659196936) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3285391) (lf 972867686445547556) (lf 3285391) (lf 3285391))) (node (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972891882211803272) (lf 9150611997831264501844) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 811059) (lf 7453232280287582666764) (lf 811059) (lf 811059)) (lf 15301959780)))) (node (node (node (node (lf 1106053) (lf 94567328858156) (lf 1106053) (lf 1106053)) (node (lf 1351106279510409228) (lf 126459138850916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 1117018059967332442) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 7969903243938975268876) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 1053952273028038728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363446580124630417428) (lf 1116992771199516724) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9003002018649834406084) (lf 1103478676869480486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440925) (lf 693636808134836246) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 7379472334386467536924) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819325111) (lf 8855392018564662329398) (lf 12819325111) (lf 12819325111)) (node (lf 125909316706469) (lf 7453160220494521352200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440973) (lf 7453340374375221149722) (lf 3440973) (lf 3440973))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1053952271081717832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726061) (lf 972852293282758664) (lf 15906726061) (lf 15906726061)) (node (lf 3416479) (lf 828759095439196208) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 128649974415367) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 1026915279751774252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1103464381204840456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905708437720) (lf 6493947549655459119124) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 385055) (lf 116557292945492) (lf 385055) (lf 385055)) (node (lf 101717107859607) (lf 1053952271081603124) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 134702523285560) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 6789167513528898502678) (lf 3195179) (lf 3195179))) (node (node (lf 2214780937) (lf 6863008536317934354460) (lf 2214780937) (lf 2214780937)) (node (lf 12752224432) (lf 7527172404258653405242) (lf 12752224432) (lf 12752224432)) (node (lf 108203214782563847118798918) (lf 882780298318970888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408215) (lf 909835981346619424) (lf 3408215) (lf 3408215))) (node (node (lf 55528357404677) (lf 15301640244) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933703852103) (lf 9150639012831959007304) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194343) (lf 8781316788803793485836) (lf 16175194343) (lf 16175194343)) (node (lf 85771235803164) (lf 7969885253729721565240) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 11074183301) (lf 1053942377691824182) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 7822320301741961707564) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540220432) (lf 1103496267310956556) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 991345) (lf 972858889278324756) (lf 991345) (lf 991345))) (node (node (lf 3288473609) (lf 131950724382806) (lf 3288473609) (lf 3288473609)) (node (lf 8120639543) (lf 128649974693940) (lf 8120639543) (lf 8120639543)) (node (lf 14832804045) (lf 1103512764549021776) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 7453367393773962166294) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 8412616103305648078876) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 9150539925943575281722) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 7305676339897124077576) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 792723701350400036) (lf 3539301) (lf 3539301))) (node (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125765) (lf 9150639015030982262860) (lf 119310502125765) (lf 119310502125765)) (node (lf 7583965233) (lf 693631315408535564) (lf 7583965233) (lf 7583965233)) (node (lf 12483387450) (lf 909834883848290372) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 900799099506311300) (lf 1080966172666970123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174686381) (lf 1080958476085805100) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 1103500666028621846) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 7969822183543728963604) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 1080992562758418538) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221098) (lf 8412553067204515938358) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15772475619) (lf 6789068426640514777096) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 855768595756744730) (lf 3277119) (lf 3277119))) (node (node (lf 103914386137229) (lf 1026906483659030556) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 918844281186779208) (lf 117111478853765) (lf 117111478853765)) (node (lf 13355938164155175485482) (lf 7969849198544423469064) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359091) (lf 7453340380972290916390) (lf 3359091) (lf 3359091))) (node (node (lf 129205167038635) (lf 131955086458956) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 9150639019429028773972) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 765688909446594572) (lf 2007267) (lf 2007267)) (lf 15704612970)))) (node (node (node (node (lf 1597573) (lf 1116987273641295883) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 128658296356966) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 1117021358502264922) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040055) (lf 5682272796012252938260) (lf 2040055) (lf 2040055))) (node (node (lf 112709673787525) (lf 1117002666804314123) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638441930791) (lf 102260353220660) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 1103500667102363686) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 7969687076654419230742) (lf 3277089) (lf 3277089))) (node (node (lf 954848892909928580) (lf 8855211860285916020764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 1080963973643943990) (lf 1564855) (lf 1564855)) (node (lf 1099004218327990436) (lf 8781325793804024987656) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 972862188887408666) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1035937872303833160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 6051198665889813790732) (lf 15906676941) (lf 15906676941)) (node (lf 10470121500) (lf 7674728336952530599984) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1409392645) (lf 131950455947316) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 7379517379178834346028) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1103489669972656136) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 7305604288900155785236) (lf 2007277) (lf 2007277))) (node (node (lf 1187979) (lf 1026937269984591883) (lf 1187979) (lf 1187979)) (node (lf 100617327796375) (lf 1053954470104891444) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 1103500669115629636) (lf 14564368585) (lf 14564368585)) (node (lf 3375405) (lf 7305703369191469744150) (lf 3375405) (lf 3375405))) (node (node (lf 5972877321) (lf 8486322014807327686684) (lf 5972877321) (lf 5972877321)) (node (lf 4765294659) (lf 8412616119798322495546) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 972852292208558088) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 936859778536783904) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565637) (lf 16643981364) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 8855392030659290234956) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7674521151578461880332) (lf 16040911023) (lf 16040911023)) (node (lf 1053928084040663068) (lf 936849884542795832) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 73735) (lf 900822189115768890) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 8486403088396713525292) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 1103466581033435156) (lf 114912724066449) (lf 114912724066449)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 128652189450330) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 128649974726708) (lf 1531963) (lf 1531963)) (node (lf 1810641) (lf 5460866824533992112136) (lf 1810641) (lf 1810641)) (node (lf 3522869) (lf 7674737329858134196246) (lf 3522869) (lf 3522869))) (node (node (lf 85772310036618) (lf 9150485866255372320796) (lf 85772310036618) (lf 85772310036618)) (node (lf 55531042054213) (lf 1116994970223034426) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 7305703361494888349704) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342697) (lf 7305793448880598712356) (lf 3342697) (lf 3342697))) (node (node (lf 1035927981061849222) (lf 116561655005256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 1035944469373567060) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507124990128) (lf 882782497342226444) (lf 132507124990128) (lf 132507124990128)) (node (lf 13691347020) (lf 8781623064364780814404) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 106507) (lf 918844284475113544) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 8855464070661142249516) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 134703730999328) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 855765300040679444) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 10469408796) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 7822320307239519846454) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772442787) (lf 7674512142180183867400) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 936833390257373210) (lf 3195205) (lf 3195205))) (node (node (lf 990895282651873420) (lf 1026906483659063324) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907840311429) (lf 8855355999663247949896) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411962059) (lf 7674728314962298044424) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506547) (lf 7969786166841337839658) (lf 3506547) (lf 3506547))) (node (node (lf 8633859947400709554314) (lf 126458065109076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 131948912263254) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023635) (lf 7305739392490930634764) (lf 2023635) (lf 2023635)) (lf 16644104312))))) (node (node (node (node (node (lf 286725) (lf 900814488306286603) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 15435874390) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1053968763756265558) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 7453367388276404027404) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269899) (lf 109960491614280) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 1103490771363348516) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227927) (lf 7969885233938512265236) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 10469720092) (lf 1220629) (lf 1220629)) (node (lf 1548445) (lf 8633977046484216512566) (lf 1548445) (lf 1548445)) (node (lf 57731139018789) (lf 6051207670890045292552) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 7453232287984164061210) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 8855473069064303984668) (lf 4228128799) (lf 4228128799)) (node (lf 8412670170696942895236) (lf 8486457146985404858440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071986469458690218) (lf 7969885227341442498568) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3424633) (lf 7453367404769078444074) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335435) (lf 116553870114827) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 136355548954736) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 9150639028225121796196) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781943) (lf 7305586274501646270484) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552966797) (lf 1053954470104891403) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104703966975552176150) (lf 1116994970222805044) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 1103483075587145776) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 909809593067241494) (lf 3162407) (lf 3162407))) (node (node (lf 100065692762246) (lf 918820090991247388) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819292335) (lf 8486529194683838267446) (lf 12819292335) (lf 12819292335)) (node (lf 61029942616135) (lf 7305604282303086018568) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 909823886718533664) (lf 3375445) (lf 3375445))) (node (node (lf 15235080355) (lf 12214255668) (lf 15235080355) (lf 15235080355)) (node (lf 126457260597382) (lf 8634103157169387765832) (lf 126457260597382) (lf 126457260597382)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895)) (node (lf 819740903416971292) (lf 7674755358550294872112) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 9463472261) (lf 900819990092513334) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 7379535393577343860780) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 134699302060040) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 765693303332274196) (lf 1810621) (lf 1810621))) (node (node (lf 95667176423558) (lf 1080980466318344203) (lf 95667176423558) (lf 95667176423558)) (node (lf 9076653869361651925142) (lf 1026937269984591924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 190221619183690) (lf 1103500669249847366) (lf 190221619183690) (lf 190221619183690)) (node (lf 3178801) (lf 7453313350578433622038) (lf 3178801) (lf 3178801))) (node (node (lf 3825377289) (lf 837755298369716252) (lf 3825377289) (lf 3825377289)) (node (lf 14161584323) (lf 7822338323837052616762) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 7969732104954111623176) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 118754235842592) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 125356540198966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1117004865827717196) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 6789095450437302304780) (lf 62129856913457) (lf 62129856913457)) (node (lf 11543085067) (lf 7453376422963449479230) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1237127) (lf 102263910219834) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 9150503889449974857772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027399313) (lf 1103490770289606676) (lf 14027399313) (lf 14027399313)) (node (lf 3211529) (lf 7674611227969055965204) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 1053967664244621323) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629402) (lf 1080989262411497524) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 6272523563778688778248) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 909809595080851478) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 954848888949997596) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 8855464078357723643962) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282196222757368004680) (lf 7305739390291907379208) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506539) (lf 7674737337554715590692) (lf 3506539) (lf 3506539))) (node (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 1080980466318393428) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974931) (lf 7969732107153134878732) (lf 974931) (lf 974931)) (lf 1138778)))) (node (node (node (node (lf 286739) (lf 94567060389932) (lf 286739) (lf 286739)) (node (lf 1351106279510458404) (lf 15435874394) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388872717) (lf 1117021358502264918) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 7674737324360576057356) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 1026930675532202056) (lf 42334217707533) (lf 42334217707533)) (node (lf 837769598262853778) (lf 1026920777309929524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307530389) (lf 134701181108260) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277083) (lf 936830093333495828) (lf 3277083) (lf 3277083))) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (node (lf 1432179320012783646) (lf 9150503894947532996662) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1603338648727093284) (lf 7010438362724686807048) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195211) (lf 7453277323980437848090) (lf 3195211) (lf 3195211))) (node (node (lf 2214846493) (lf 100067101294636) (lf 2214846493) (lf 2214846493)) (node (lf 47834058006599) (lf 109957203279944) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 8781559980984648679432) (lf 16175177963) (lf 16175177963)) (node (lf 3539321) (lf 7969903260431649685546) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597603) (lf 6040223755) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 954857684640104492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 9150666053121420951658) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500640313) (lf 675621314945531924) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7527046286980976582794) (lf 1117004865827602439) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015777091751) (lf 109957203165236) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 1103496269726875696) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 7453223278585886048278) (lf 3309863) (lf 3309863))) (node (node (lf 1543675913) (lf 1053928081825628188) (lf 1543675913) (lf 1543675913)) (node (lf 12685090993) (lf 8855491097756464660534) (lf 12685090993) (lf 12685090993)) (node (lf 56631493189671) (lf 693629116385280008) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 104460584468512) (lf 3490133) (lf 3490133))) (node (node (lf 1351717) (lf 14227767348) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 8855473093253559795784) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503516619794991923246) (lf 7674512144379207122956) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 918820095219302428) (lf 855785091249979448) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 10000375941) (lf 100064886964278) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 8855274919476792344620) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 1103478675124649996) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023615) (lf 891794094777696276) (lf 2023615) (lf 2023615))) (node (node (lf 3288473613) (lf 6040502283) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 6040502324) (lf 1515577) (lf 1515577)) (node (lf 1810645) (lf 1103500669518282826) (lf 1810645) (lf 1810645)) (node (lf 3309873) (lf 7969849206241004863510) (lf 3309873) (lf 3309873))) (node (node (lf 5972959241) (lf 7822320292945868685340) (lf 5972959241) (lf 5972959241)) (node (lf 15235342531) (lf 9150503897146556252218) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 7969741112153366380552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 765702103586127908) (lf 3424613) (lf 3424613))) (node (node (lf 10847144907794593103878) (lf 136351656640566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 8855473095452583051340) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161873) (lf 7453178237092054122508) (lf 7584161873) (lf 7584161873)) (node (lf 12214919222) (lf 891820485338775620) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 9740205138888510980100) (lf 1053944574500093963) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 132503030849709) (lf 9150539918246993887276) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 1103472078725873686) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 7969786154746709934100) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 1117018061242564708) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 1117024657037197364) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772459235) (lf 5534689829625983565832) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 747682203089240090) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635348) (lf 8855392004271011168284) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840344261) (lf 9150666026733141884986) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630363545429098538) (lf 828737105206640648) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3309935) (lf 7453250308979743342630) (lf 3309935) (lf 3309935))) (node (node (lf 90068884532267569981440010) (lf 13690945612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 8855473099850629562452) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 6789167508031340363788) (lf 679987) (lf 679987)) (lf 15436144742)))) (node (node (node (node (lf 1138821) (lf 1053936877918584843) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 128658162139236) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 1053968763756265562) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798679) (lf 909804097522712588) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 1053952271081603083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387137825643986964) (lf 900822184887795764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406036) (lf 1103489671985922086) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3490077) (lf 6272586621870053474326) (lf 3490077) (lf 3490077))) (node (node (lf 954848892909928580) (lf 7527046286976412385308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325103) (lf 9150539923744552026166) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 7674521149379438624776) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 882790196339834906) (lf 3457357) (lf 3457357))) (node (node (lf 2885984291) (lf 116559775957036) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1080973869248593992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 5534689831825006821388) (lf 16175177957) (lf 16175177957)) (node (lf 3383707) (lf 7453340386469849055280) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 128651921014836) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1053936877918650412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1103472077786349576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905708437688) (lf 6789095454835348815892) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 647199) (lf 116557292978260) (lf 647199) (lf 647199)) (node (lf 135802102669479) (lf 1080973869248479284) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 1103490773108179006) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 7453250300183650320406) (lf 3244331) (lf 3244331))) (node (node (lf 3825475607) (lf 7379517370382741323804) (lf 3825475607) (lf 3825475607)) (node (lf 12752191664) (lf 7822320309438543102010) (lf 12752191664) (lf 12752191664)) (node (lf 131407143526599) (lf 891787497707929608) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 936857579513495584) (lf 3424599) (lf 3424599))) (node (node (lf 10773132750418740527108) (lf 15435874356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 9150666034429723279432) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194287) (lf 5682272791614206427148) (lf 16175194287) (lf 16175194287)) (node (lf 1026906486276390940) (lf 891813888269008952) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 13221666949) (lf 1080963975187660854) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 900814489246040108) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 1103500665357533196) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3187075) (lf 81370840039444) (lf 3187075) (lf 3187075))) (node (node (lf 5435957257) (lf 136348770959446) (lf 5435957257) (lf 5435957257)) (node (lf 8120639541) (lf 131948912230452) (lf 8120639541) (lf 8120639541)) (node (lf 14832803997) (lf 134704670769240) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 7674728322658879438870) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 8486403079600620503068) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 1026922976333447226) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 7453250292487068925960) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408231) (lf 7453313358275015016484) (lf 3408231) (lf 3408231))) (node (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 9150666036628746534988) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192107185) (lf 765688905285763084) (lf 132507192107185) (lf 132507192107185)) (node (lf 13422878792) (lf 8781560013969997512772) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 109960357789828) (lf 1080966174479351866) (lf 109960357789828) (lf 109960357789828)) (node (lf 132503030833297) (lf 1116987273641639980) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 134700241584150) (lf 5839151171) (lf 5839151171)) (node (lf 3293453) (lf 828743702276407316) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 1117021358502264843) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221082) (lf 8855274924974350483510) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 882790193923620890) (lf 3309887) (lf 3309887))) (node (node (lf 121506572181645) (lf 1053928081825906716) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 8412634141893413404744) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245323) (lf 855758702970912776) (lf 131407546245323) (lf 131407546245323)) (node (lf 3391859) (lf 7305793449980110340134) (lf 3391859) (lf 3391859))) (node (node (lf 102816082649251) (lf 136353133035596) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979639883) (lf 9150666041026793046100) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 7453277316283856453644) (lf 2007251) (lf 2007251)) (lf 16107044871)))) (node (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 131956831289446) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1117024657037197402) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 675621310113693716) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293082253) (lf 1117002668079775816) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772698647) (lf 102260621656116) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788998) (lf 134701315325990) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293473) (lf 693636812966674454) (lf 3293473) (lf 3293473))) (node (node (lf 116558702747780) (lf 9150359765465805717532) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564847) (lf 1116992771199778870) (lf 1564847) (lf 1564847)) (node (lf 9003074083391570215076) (lf 693629111553441800) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 909817289648668704) (lf 3211601) (lf 3211601))) (node (node (lf 12013838499) (lf 126455380754476) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1053952271081750600) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909)) (node (lf 774704906874748956) (lf 882802290967740464) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 2483134469) (lf 131948911951883) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 7822239236948668891180) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1103490769484300296) (lf 7449747535) (lf 7449747535)) (node (lf 2007261) (lf 7453178241490100633620) (lf 2007261) (lf 2007261))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 1080976068271767604) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 134703328591940) (lf 16711885013) (lf 16711885013)) (node (lf 3440941) (lf 7453277321781414592534) (lf 3440941) (lf 3440941))) (node (node (lf 5973155863) (lf 8633895967397272535068) (lf 5973155863) (lf 5973155863)) (node (lf 5033730115) (lf 8486403096093294919738) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 74773770272776) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 972888576092618784) (lf 3440987) (lf 3440987))) (node (node (lf 94569074278532) (lf 102266795671606) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 9150539935839179931724) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317913796782) (lf 675616916899020812) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1080949681536499740) (lf 972878681561825336) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 188423) (lf 900822189384204346) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 8633977040986658373676) (lf 16040452263) (lf 16040452263)) (node (lf 16174948557) (lf 134700106776596) (lf 16174948557) (lf 16174948557)) (node (lf 3350935) (lf 7969732111551181389844) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 131950455947354) (lf 9731940489) (lf 9731940489)) (node (lf 34638576115739) (lf 131948912263220) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777873) (lf 5534653800828964536328) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 7969885235038023893014) (lf 3359031) (lf 3359031))) (node (node (lf 102265051635850) (lf 7822338307344378200092) (lf 102265051635850) (lf 102265051635850)) (node (lf 55531042086981) (lf 1026922976333479994) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 7453277314084833198088) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359083) (lf 7453367401470543560740) (lf 3359083) (lf 3359083))) (node (node (lf 1035927981531652230) (lf 13422477384) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311039013061) (lf 1053958868151484500) (lf 119311039013061) (lf 119311039013061)) (node (lf 1085498367919390896) (lf 891789696731185164) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 14228185172) (lf 1071964470836527172) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 221195) (lf 954873081225707592) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 8634112148975479734316) (lf 3691421747) (lf 3691421747)) (node (lf 116562394103954) (lf 134704133701664) (lf 116562394103954) (lf 116562394103954)) (node (lf 3244303) (lf 7453367392674450538516) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 1548475) (lf 900819986804178998) (lf 1548475) (lf 1548475)) (node (lf 8634112179769926238370) (lf 7969660047360073564168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 6789140494130157486106) (lf 3227973) (lf 3227973))) (node (node (lf 8117414155484147122316) (lf 1080949679992815644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182341) (lf 9150503904843137646664) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962027) (lf 7969876220142187741192) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539315) (lf 792726999885283370) (lf 3539315) (lf 3539315))) (node (node (lf 8633913991695816810634) (lf 131955623329876) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112163810721930) (lf 136347495645270) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 7453313345080875483148) (lf 2023603) (lf 2023603)) (lf 16643981323))))) (node (node (node (node (node (lf 155659) (lf 900814492802809900) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 16107044950) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1080990361923141718) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 7674728317161321299980) (lf 2040053) (lf 2040053))) (node (node (lf 1400971) (lf 109960491647048) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 837769590141796404) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1103492970386636836) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 891794097059708948) (lf 3277079) (lf 3277079))) (node (node (lf 3557007381) (lf 125354795368476) (lf 3557007381) (lf 3557007381)) (node (lf 12684992669) (lf 8855337975369133785142) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727339076) (lf 6272568599774962565128) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3293511) (lf 6789167515727921758234) (lf 3293511) (lf 3293511))) (node (node (lf 2080595991) (lf 8855491083462813499420) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 8634031099575349706824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071986469458493610) (lf 891787499989942280) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3449251) (lf 882798992432857130) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 116557561364532) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 837764092583641132) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 9150666049822886068324) (lf 121510062301325) (lf 121510062301325)) (node (lf 2039929) (lf 7453160227091591118868) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 1053954472319729740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091763) (lf 918844280247222324) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603593) (lf 1103489672657010736) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 936831191234117654) (lf 3211559) (lf 3211559))) (node (node (lf 10134634630) (lf 954848888547082268) (lf 10134634630) (lf 10134634630)) (node (lf 12819341497) (lf 8855464076158700388406) (lf 12819341497) (lf 12819341497)) (node (lf 61029942616103) (lf 7453178234893030866952) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 909828284765110304) (lf 3391829) (lf 3391829))) (node (node (lf 12013887651) (lf 12482723892) (lf 12013887651) (lf 12013887651)) (node (lf 126457193447558) (lf 8855464086054305038408) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856897103) (lf 7231790286609372577804) (lf 62129856897103) (lf 62129856897103)) (node (lf 837755301926486044) (lf 7969903263730184568880) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 10000343173) (lf 918834388870463542) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 7527109346167288709164) (lf 4228243495) (lf 4228243495)) (node (lf 44535523156041) (lf 1103512759717183496) (lf 44535523156041) (lf 44535523156041)) (node (lf 134156258083004) (lf 828743699054985236) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1187857) (lf 1080980468130512980) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1053958868151468084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 190221619183642) (lf 134703462809670) (lf 190221619183642) (lf 190221619183642)) (node (lf 3211569) (lf 7969822184643240591382) (lf 3211569) (lf 3211569))) (node (node (lf 5972860937) (lf 8855274910680699322396) (lf 5972860937) (lf 5972860937)) (node (lf 15235326147) (lf 918836584336949306) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 738665112659066888) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 7453232293481722200100) (lf 3514795) (lf 3514795))) (node (node (lf 125355869642884) (lf 126456051843126) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259970569) (lf 8486529206778466173004) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211025) (lf 7010456379322219577356) (lf 7584211025) (lf 7584211025)) (node (lf 11543863340) (lf 7674755366246876266558) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1368199) (lf 102260621656075) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795126800) (lf 954857684774584364) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178546321) (lf 1103496267847827476) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227913) (lf 7969759133148945661972) (lf 3227913) (lf 3227913))) (node (node (lf 14027202705) (lf 1080989262411497483) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 1053968763756265524) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 7305541231908302716936) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 8781559988681230073878) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 8855473085556978401338) (lf 125907840311491) (lf 125907840311491)) (node (lf 1925227) (lf 7453313342881852227592) (lf 1925227) (lf 1925227)) (node (lf 3539307) (lf 891802893152731172) (lf 3539307) (lf 3539307))) (node (node (lf 90067113590792198824411146) (lf 131954818023496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 1117009263874228308) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974899) (lf 738667311682322444) (lf 974899) (lf 974899)) (lf 15301927012)))) (node (node (node (node (lf 548899) (lf 94567328825388) (lf 548899) (lf 548899)) (node (lf 1351106279510458380) (lf 16107044954) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104516) (lf 1117024657037197398) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147495) (lf 891789699013197836) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 1035937874518523976) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869924) (lf 1035927976698888244) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 117112149942421) (lf 1103512761596231716) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293467) (lf 972858890352525332) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670547) (lf 774704901304713244) (lf 117108525670547) (lf 117108525670547)) (node (lf 1432179319744348190) (lf 954863182332723254) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 130307497681093) (lf 7231799291609604079624) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244363) (lf 7453313352777456877594) (lf 3244363) (lf 3244363))) (node (node (lf 1297054836638056464) (lf 102266124582956) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630687899719) (lf 1026930672914841672) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 7969930263337716285448) (lf 15906726117) (lf 15906726117)) (node (lf 3187075) (lf 972870984980430890) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 9328869428) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 94563771777068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 1103458883646619656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13872496543862660726840) (lf 6125012668180596998164) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7527046286980775231620) (lf 1117004865827602443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091735) (lf 1026930672914726964) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 1103500667773452336) (lf 5973401673) (lf 5973401673)) (node (lf 3326247) (lf 7969732112650693017622) (lf 3326247) (lf 3326247))) (node (node (lf 3825393685) (lf 1080949679992504348) (lf 3825393685) (lf 3825393685)) (node (lf 104466222612656) (lf 9150639002936354357302) (lf 104466222612656) (lf 104466222612656)) (node (lf 65428391780423) (lf 738665108095631368) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539285) (lf 909834881834975264) (lf 3539285) (lf 3539285))) (node (node (lf 55528357404707) (lf 704564) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729259987013) (lf 9150620998433449492552) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090855) (lf 7969660049559096819724) (lf 132507192090855) (lf 132507192090855)) (node (lf 954848888546885643) (lf 882806689014251576) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 11074117765) (lf 100064886997046) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 9150422824656682041388) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 1103490769752735756) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958079) (lf 909808493555613716) (lf 1958079) (lf 1958079))) (node (node (lf 5435957261) (lf 9328869462) (lf 5435957261) (lf 5435957261)) (node (lf 3825655861) (lf 125351037157428) (lf 3825655861) (lf 3825655861)) (node (lf 1810637) (lf 134703731245130) (lf 1810637) (lf 1810637)) (node (lf 3326257) (lf 855766399552307222) (lf 3326257) (lf 3326257))) (node (node (lf 5973155873) (lf 900805693153017884) (lf 5973155873) (lf 5973155873)) (node (lf 14161633475) (lf 954865381355978810) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 747672311913824264) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 7453277329477995986980) (lf 3457381) (lf 3457381))) (node (node (lf 10847144912193109417990) (lf 109963645616186) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745161) (lf 9150621000632472748108) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161841) (lf 7674539165976971395084) (lf 7584161841) (lf 7584161841)) (node (lf 12214255627) (lf 8781541999571487998020) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 79174032212100) (lf 1053944576715079738) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174686383) (lf 1035922479141011500) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 1103492969447112726) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 792714905257377812) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 1117019160754192486) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 7379535399074901999670) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 5682263782215928414216) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 765696601867157530) (lf 3211583) (lf 3211583))) (node (node (lf 1279038238836817932) (lf 9150539909450900865052) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 7822338331533634011208) (lf 112713432342661) (lf 112713432342661)) (node (lf 1630363545428901930) (lf 7453340364479616499720) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342703) (lf 7453277330577507614758) (lf 3342703) (lf 3342703))) (node (node (lf 102815948431523) (lf 125358016593996) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 9150621005030519259220) (lf 50033081294923) (lf 50033081294923)) (node (lf 1666396739890462770) (lf 7453250294686092181516) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15435874315)))) (node (node (node (node (lf 1204357) (lf 1080958476085461003) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 131956697071716) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1080990361923141722) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 936825695286984716) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098442) (lf 1053952273296474184) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387139475112755220) (lf 918836583665713204) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002017000365523092) (lf 1103490771497566246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178785) (lf 6789095455934860443670) (lf 3178785) (lf 3178785))) (node (node (lf 116558702747794) (lf 7822194192156302082076) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564859) (lf 100061598629942) (lf 1564859) (lf 1564859)) (node (lf 1099008066820260036) (lf 7969669054559328321544) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490125) (lf 909811794104107034) (lf 3490125) (lf 3490125))) (node (node (lf 2886000675) (lf 11543429164) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 1117002666804428872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177933) (lf 5682263784414951669772) (lf 16175177933) (lf 16175177933)) (node (lf 94567060045835) (lf 7305793455477668479024) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 2483101701) (lf 128652189450292) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1080958476085526572) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1103473177297993736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1121531563521802424) (lf 7010456383720266088468) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647215) (lf 116557561413716) (lf 647215) (lf 647215)) (node (lf 135802102669463) (lf 1117002666804314164) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901717) (lf 1103490773510832196) (lf 8120901717) (lf 8120901717)) (node (lf 3260715) (lf 7969759134248457289750) (lf 3260715) (lf 3260715))) (node (node (lf 5972959255) (lf 7822239228152575868956) (lf 5972959255) (lf 5972959255)) (node (lf 12617973936) (lf 900822185827434554) (lf 12617973936) (lf 12617973936)) (node (lf 131407143526567) (lf 909801896485847048) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 972886377069330464) (lf 3490135) (lf 3490135))) (node (node (lf 10773348923200854310916) (lf 15704342580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 954875276960628812) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943847) (lf 7231799293808627335180) (lf 16040943847) (lf 16040943847)) (node (lf 1035913685262712860) (lf 7969903268128231079992) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 13221798021) (lf 1080963975456096310) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 900814489514475564) (lf 12819226795) (lf 12819226795)) (node (lf 14027432137) (lf 134699570495500) (lf 14027432137) (lf 14027432137)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 125351037190155) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 136347495612468) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1103512765085892696) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 882787997316579350) (lf 3473717) (lf 3473717))) (node (node (lf 85231410240267290920763402) (lf 8633977032190565351452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 1053944574500323386) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 7969759126551875895304) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178857) (lf 828752498369429540) (lf 3178857) (lf 3178857))) (node (node (lf 819750800901554310) (lf 136351925076026) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013063) (lf 116554273046612) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507057660081) (lf 828739301008474124) (lf 132507057660081) (lf 132507057660081)) (node (lf 13691314252) (lf 936856481612562500) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 109960827576454) (lf 1116994971498381370) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174686353) (lf 1080958476085837868) (lf 16174686353) (lf 16174686353)) (node (lf 5839151123) (lf 134701180551200) (lf 5839151123) (lf 5839151123)) (node (lf 3326221) (lf 7453340371076686266388) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 1117021359777448042) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844155546) (lf 9150422830154240180278) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 891797393312579610) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 1080949679992782876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377247941) (lf 8486421118188385828936) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407546245291) (lf 7305793433487435923464) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424627) (lf 882796793409601574) (lf 3424627) (lf 3424627))) (node (node (lf 129205167022243) (lf 14227816532) (lf 129205167022243) (lf 129205167022243)) (node (lf 99739700883462732043010058) (lf 125351037190230) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7969786150348663422988) (lf 2007219) (lf 2007219)) (lf 16107044875)))) (node (node (node (node (lf 1335431) (lf 100064886702132) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 136354877866086) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 8855473108646722584676) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 6272568606372032331796) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479126669) (lf 954875280248963148) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 1026922976333217844) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 1103512761730449446) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195173) (lf 828744798566613014) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 819740897712701468) (lf 1237015) (lf 1237015)) (node (lf 105015911309487) (lf 1026920777310224438) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099008066820014244) (lf 6125012661583527231496) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 90166933094432) (lf 3244369) (lf 3244369))) (node (node (lf 15235063971) (lf 128654404042796) (lf 15235063971) (lf 15235063971)) (node (lf 109964519030918) (lf 1080973869248626760) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301)) (node (lf 774704907143184412) (lf 7453376415266868084784) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 4630618117) (lf 131950724382772) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 819749695953223724) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1103492968507588616) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 7674539170375017906196) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 1053958870097805396) (lf 1433745) (lf 1433745)) (node (lf 135801968320663) (lf 1117004865827602484) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026697) (lf 1103512763743715396) (lf 136903762026697) (lf 136903762026697)) (node (lf 3457325) (lf 7969786155846221561878) (lf 3457325) (lf 3457325))) (node (node (lf 2214764553) (lf 8855256896282189807644) (lf 2214764553) (lf 2214764553)) (node (lf 5033746499) (lf 8633977048683239768122) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 6272631650169745866760) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 111057654333472) (lf 3473755) (lf 3473755))) (node (node (lf 125355869642914) (lf 109963377180726) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874309) (lf 1080976068271849548) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 6051225687487578062860) (lf 1974385) (lf 1974385)) (node (lf 1080949679992307723) (lf 1071957873766760504) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 319495) (lf 918836587893719098) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 8855337969871575646252) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 1103472078591655956) (lf 14027432081) (lf 14027432081)) (node (lf 3547567) (lf 738671709728833556) (lf 3547567) (lf 3547567))) (node (node (lf 11879456909) (lf 131948912263179) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 136347495645236) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832836817) (lf 5682227753418909384712) (lf 14832836817) (lf 14832836817)) (node (lf 3408183) (lf 891795196571336726) (lf 3408183) (lf 3408183))) (node (node (lf 837755303000948874) (lf 8855355975473992138780) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 97926681079912863791333380) (lf 1116994970223067194) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 7969786148149640167432) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 7674728330355460833316) (lf 3391851) (lf 3391851))) (node (node (lf 8486322024707295297670) (lf 13422510152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 1080980466318360660) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507124760752) (lf 909804095509102604) (lf 132507124760752) (lf 132507124760752)) (node (lf 14228217940) (lf 936857581124190278) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 352267) (lf 954873077803057163) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 8855473077860397006892) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 16442523680) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7674728321559367811092) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (node (lf 12685107373) (lf 900819987072614454) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 666607518621007880) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7453223280784909303834) (lf 3162439) (lf 3162439))) (node (node (lf 990895282651824268) (lf 8486529180390187106332) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8412670172896167502018) (lf 954873077937373256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407411765419) (lf 882780300735184904) (lf 131407411765419) (lf 131407411765419)) (node (lf 3252619) (lf 7453313361573549899818) (lf 3252619) (lf 3252619))) (node (node (lf 8633913990596238000266) (lf 136353669906516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128656552321162) (lf 1035953265466703958) (lf 128656552321162) (lf 128656552321162)) (node (lf 1859795) (lf 828739304229896204) (lf 1859795) (lf 1859795)) (lf 16644137080))))))
set_option maxRecDepth 524288 in
private def p30030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x373410381e90d661e44377830ea27f0a7c0c5819700fe08f416f912ea26308f47b68f051d6237ac03f818905be03bc10381eb0d721d14347913102ad44f62cf842ca12f425c6b7913b9d9604cc7955139805a00ac0e290410235425e84b8d4b226e3ac2864c07f010607b40f58195040643247a3513782663c8289ac6f10621425e1239097053e3a6475a807d03120b7c0cb81ed0d661e44377830ca267058c0c75097a12e349c74c81331df144c60b38f20874f01a41d35097848e062403e909705be065c897c1ed21cf1acc3c886ef0621425e75a8d550deb04cc791468d83da439c34646f18e8a1bd2354c24700be062416f909706221aa43bf86f0a25b01ec066820b007a0242895c77f0f221a8435486c7036e07342a78264a1bf004486f86aca25300ac1c351278332070284fc0e3213d429e85381ec9fff021c7ff4a4980c60124039467f8cfe02e2523ca4907e6291a852c04500c64292892c0492065448e0229032a243039c062511f803e0064037511d88c6178288dc3f313bd446603f86848dff1bfc331465d80b6020432e9106a22f080c13146cd8d9a02e288ac241212d1c363c8870ca227021c12680c487ff02241ff511184ea0312887c067049e0312886c45d0bc1442e27f81c0a213199c35a51078872016c19f83b70729441638d8450a2071184062509b81c208d2341c683017119e633c80b88f27426c0e647758f261dd42f7510180a6044a366c6cd039d1bce3b586f2a1ff1d1435c412780ca049a87cc18900fa43e237ec77f0df943f60cd8230a1f703c484e47098dee1c2287cc30b02ae1bd43a2868ea1ef41fc86b50f5809e0874879c19b037943c633d80b8a15f066485750ef80a606640de50ed8c4e0b62875c6670ce1079e16f81e6a11f019c84750e980fe079a372c7930dc9439e3b586b6a053018c81450e58e461bdc33b50e38d721d1433a50e18106037c10f90c8a1bf1d1432c50dd849e075a847c24f211d1cee3c9873a8f0b1e1c3c250db8d0202e2393c7930e4d436613f8290a16309fc172502981c642c2358c6b12052098a86bc27f051d42fe06e90bea1ab0554866509d80ca4272866c27f2199429e05c90a70d65434e3c786b0a1a31dfc35446678efe199a32ac0b90cf21954867c697031d1a1602e80b90d0a048a866c28f20f60b92371c7950dc5432e35990b304c919be3c8866ea0bb17bc82e8748a193013c05350bb80fe017c0cb90bb03d21a9c863c7910d651b3636686a8a18b017c85d50c38302059c860c0b9012619e43c7866ca17f020c02280a68cbb1c2405c865d0d0519f633e80b88e071dfc38150bd8d5a1d1438350bb832e073285cca2103ca2752133c267017142de04890b584c619bc859c7910d8d42c6023806e8d0b1a14366c77f0cf9099e34082670cb7196c36650af84b6019c15681d6a15b1dac34650a3a1461a92855c78f0d491a2e3c8868a8dff1e3c37f50a98e36113a853c7910cf50576042815ca14b037403746878d0e1dac35550a38f1e198a82ec7950ee53fbe7f7905d0ec1071e04381c68807022420150a18cb61ab284fc04500dd1d7e3c9875ea13b0abc092509b8d5a02e432d8680838f095c0fe41bf837e00640e3509987c242320b0c08502c1425e0cb81ca82c303e40b0509584c6424e05c86c50f1e19e2848c06704b6423e0cc81d6a11b018c03a508b803600b40de5089809601c2843c08502c11b862d986508cbf197c370507ba0f61b8a0d1c1a3034a1812842c3052095420e04f8436a10305540b6507f8f061b4e3c986d2893b18541c7849ca0fb408401746dd8f2a1b7283dc7950da141e62388482a0ef048415147778eee17ba83ac4610bb91ca63c387288e731ce43ca8690a0e7186c32850718c3618d63038634a0df186c31946618cc21ce4262506d88ba1762835c4c705ca41a63a087470dd5419e24084c520cb1c94831c7950e7118ce3038632a0c3131c82fc5ef0e7a41763c38776a0b7127482cc7250e631e54398505785ea0bdc14481faa0ab0a4434986d58f0e1b52829c27704de0312828c473098d413e014802b09f9412e26b904aa09b06a412c81faa097027c0bd50498242127a823c3050c8d411612b81f8a08709540fd504189a6166c1bb842ca07f182428b8641092540f6253903b88de120281cc01700560e0281bc19b043607e281ac31705e940ce03180e300dd40c61a483fca04702241a4840297ab03c40894bc7978e2f3e5ea854f0ab62f3a5eacbd50aa22f325e3cbcb179215545e34d8fa046363c1da8d84a047408c6c883b91b0540be0898029038540b6132902b8d4a40a63c786c4a04f0bfc17c50258606191a811c3c90766361a382c7050ed61a1a810c19d033e18121cfc069073d407e2ec85e1203b094c062501b81ee11f280cc4cf086518e630e8638a02f10e4229501580c601ba809c4cf086d4046303861b0c6d403e03180e300e50ff604483fca01b136c323500981120d0c80443a180d20f441a083a0a017018c1ec83a080e3018c07283df00e1402620b83fca00f0f641cf500589ae0c1c3235003860a400626b86469fff09640fe4ffd834207e27fdc3f30add1d2e3c9874a9ff3167c7fbc4cf0c8d3fd61f984ca9fe703dc7f8c10102f13fbe27385ee9fdb11940624feb8202056a7f4c47908f600ba7f3c1a104aa077a7f2c4730989) (ReplayFast.packedGroup 6 0x44dc793868d01c23cec87d8ea5030e017c11c807f1e82436c32d82690ba23cfa89bd1511c9e04e48a7468d80e237ac89f91511c9e013463d80d30d1a05cc0ba9137040608140558f1d22a7191c2cd81be8d1b013463d80d3032e08e4053822704063c740f480370d1a3cfa8a8c12d028a3a9485d8f26a29f1dfc752422986763cca113c04f219202a408e8229044e453626986469e8310f43278f40a297199c03651498cae1b4289fcdeb032e01fc89f8ddf040e03341c85147a176344a86fc5290676437c86251458a5210ec3bd51438a52450619d8394885310a4055422f9bbe081c1c8422b845e190c115513fa14a34da89cc4590bc1432e11c90cb03d1067e0de819f0b1144de0cb913180fe0e42897c029038944266378fc71dc137ae79080711bd6352c884814b1ee1442609f8e6121f604cc75850f981c2109405550e786820e12864c04d023a044c05380af0052038482081c49bd73c8406b90a51bd6059c3bec207047201fc3be80050721430e01e8195217b024487181e8a1770abc09450b78efe3ac27e2d10900d90d1e1a383450c093b2e1148fc483d71b7436841cb8452191a038c071053207ac0e58eca8f23011c80a444982d20b220e5c79103d6072c2244f498d36063a224cdef1e463c240b390b71e9211246aa8133027e3ad473180f100a6044c08c86b189aa1ab6182817a889337bc7918f0902ce033403e823b0d62112475a877f0d5942de11d902f819a00f4105877c8893059c11d807d019a1ac402f84489f2b42ac3628262839707ac11d879100e20a640cb8f951b9a081c0e581e89f2b065c11d81cb03da07a416f82071c011e460f5807105321e44765cf951e1a3de412182df032e07b40e5c6b521a2072a3c8d0a50f221e566aa8f23027e398c09987938efe3ad23c8c1eb214a01c43c88d6f1e5604cc09f8ecb0efe39da3c8c19704760a6488a86a7218e07b416f8d270f1f3be409f81330f0f38f474c877f81e2049a377d0e703d90b2607680b885830b042fe82c8861742f41ca41eb80e20a647828f731eda3dbc16f824303120c2c6f5820721ce07aa185cf051ee606247b6824305be01c414c8083214a352c89b8eb100ca3c84185813f0dde3984863804d01e207b40f58191001a0654101802f21f23d1c0b190c9015e03843bf439184720e423bfc01b22711df603d90b68ef7017c3c946cd80be1b323bbc0cb2185197621f865c8173090c05c41e780fe079a3b8c23d04d11dbe029902e8edb01a4890476b848242ea3a6c053037901b602d806c82af01f40ab41cb80be072a04ac07b012907a603f81e8872f01841cb439580c20e52048c07b01210fe604083f8872701841c9439b80c20e6a1ccc0610731074602f81d0839b017c0e641cf80be073a091c05d02450fde04083f6812701ec049409780f6025a0f6c07f03d907ae03f81ea8e8f1e1c3bb47358f0e1cd2385c7870e9900463bf80108d431dfc35046798f1e19e237cc78f0e151bb637c86ec8db71be436d46c38df21b0a3a0c7470e811cde3a387368e5b1d1c39647178e8e1c5a34ac7470d291d8e3b887628e2b1dc438a474f8ee21d3a32bc7950cad1d763ca875c8def1bdc3b7475b8dee1d6a391c6f70e451d163a2876c8eb31d143ac46a38e8a1a8a34dc76b0d351bee3c886fa8d3f1e4434f45ef8efa17ba3bcc77b0bdd1dce3bc85ee8caf1dcc2f740118cae0042895c2df0312090c185511580be445286ec06721b94136043904ca087021c8215045810e411231cc6070c7140de0439036a00f01a480340af810602ba055c08301551466304851883af019c0eb4401811210020efc06703bd076e03381da83b3019c0ec41dd80ce0772100c087040107e604381f883f7021c0fd41fd810e07f27fec0871ff907fe04381fe892b182c24a407780c601da054c0830151029e04180a6815b020c05645178c12145a28fc6090a3d146e304851a8a3b182428e44998c161262249c60b0925125e305849680e7018c03946378c0e18da7f5c0851fd5056e042815a82bf02140af43a380d20e8a1d2c069074942ce30e8632a12f0d241cf500f8092403a7f3c0671fcd3f1e21486469f8b089c3234fc184be03127c5c4f9005d3e2607881249f0716443234f138dae1afe3b886be8d8f16342f046b9860608b2038c0710253019409446b38b36191a358c03100923d2410590b68d5b017c6f78e631e463c2406b86a580de050c7c64177860a05da346c05f0d6a44ac359412580ca0492340c68102ce05946d546819bbe05a4727467b847a035c13143918d6207a205cc07f03120b7c346815680eb42cc3594071a12e0e447b98f951e263e0c765805f047601f40c381971e56035c8528e01040e059c0f486b30d721e443a2867b0cea02e40488031007e3f04031807500e20f547e3843b1f890e461c88f0d1ede3de475e865980fa062416f8247032e0a7c8974391847a4294898805f0d8e3c2475a8def00fa0624077829f019a0e447a480491e46112609b8f8d00df01f4031806f00ea03941f083db1f163e147c4840d007e10ec8614391819a017c0318193041600f40e586ad0d4a1d143c786810cb219d434486c50172004404a812304ca0ce41c884491f12401c7c546c7847a01fc0cb913f1d3236e416f81ed0d661e443638207019a098a89fc19700fe08f40c5829f227e)) (q (ReplayFast.packedGroup 6 0xc326fece77027e3caa693cd271d4a04fc7134d27825a04cc7274cf989fa181204bc77d032e01bc04b8d271a6e0b2467c8d269b1b13543234d4b8446191a67ccd4b1ace04d467c4d4b9a960cac6b74d4b8cb233e63bf8d12859334dc67c8e050282380416447919bbe3c7479f8f3304123632224ce711e4e050c7db409780de038c3be8791012d0a6e12081970535025e1208449224a3be471e8eff224637340b58096889344941208197089242943408d4b012e396478e81411ea9352e6d58dfd0282377a224d12500c6427c34084490656352a700c32b1acd352e70080971eb1112605c844901da025c6d5477d8efa352c790813f026642dc73042ab85560adc1a6c34d06961812770c07f04860b7c853477d80de038c3c8877c9d63133c216477d80de44947a3819501c63c1473080ed1e42050409581651ee23ac405c877d1ee53b6675280f102e601340894ed3868e0e0275ecd27224637340658ef89d33046426a817a885308942144e119d32032c06c8e109d33377c0678f3a9cd31d1c70ac73d0989384e70580ed017238040658f2a9c17393c0658daa859335bc1648cf89c0b33e40b28d369beb094c3284deb9e2608326f1c02b074d36e601181249b1700a40894d81865a191a6bcc299025135562eb8d549abb1c8c22a44499bc6112472c4d558482065c35bc2df03da1adc379879385be0c323c3c5910b111df684e8777802e40523b5c4ed0a2d1bd62c686ef8b62161a346c0650189175e0c481811e550a6e16f818905361bba225c5d70c8d01c6128912080df01bc0388f911e4a050409a8e690efe3af21d0c05707010e46093802b073d01c603780711efe3c8c0a081350f26398a117c1cd001e0e520e5c4ed0b1101c6225819700e2081c066913080e301bc0388f0f205a04d40a0878680e301bc11780711bfa04d40a08db90efe36aa038c22f00de4294038813f029604cc738877f1d8901c66b381350282344c3bf8cf880df01c40e5806f1ef23c941c883a11ab90e466fa8f6f04823c3479281670196025c7a7807d00be012434690fb1d7a405484680e51f4a04dc7d383e107b63e647cf803f07211a366fa8f6f04823c3479281670196025c7a7804900fa017c734803b028640548468fa701ca0f841ed8fa51f323e7c1c8c40d08761dda04bc209218501be0e5807108961a340378f091b9a065c103807f01ae0e42037c06f012e04fc0998e6321f63ad2352c27f05c5025e11d8197012e00cc37a4097827e36ac87d81331b7101be06b823b00be025c6f78d5500de3ad487d909d1cc6005c352406f825604dc7318f8d008e01ba33ac40d0125025e6f58031012e1dac3be8e051b72050c87d8daa812f37ac0188197030201f406b823b00be04ac09b8e0b19d233e46c5820702ce00fc0f48d79218e43fc24890f10cea046404b8023005610141c083dd01d236046c44e0b826e00c4702877d82ce035c3be4e059c26065c0c0807d01ae08ec80a908d1c2a03941ed8e11228a382a6f5c19704761bd467491370476065c37a812b1b56011c09b8e1301de01f402f908d1c2a0f841ed8e0521be382a3b5cce91a2600ec87d8cf88deb035c0b3820721791a3677c822f1e45199e1c2859b2031112e7828deb1ed9072e03890a5039635741d08f24884f0e0c01681c2874304fc0998e6921f63af20e5d0a500e2072c6aa83a11cc643ec37a8eb482e705cc32343a1827e3c8a0bac0e102ea109c05441cba14a01c48168e99089640b406b868d00e2072c88290fb02663b9487d804d01c211141d08203014e02ac0b9817522110e860cb823903d21dac86586b50a4214a42ab86671db201b41d080391da53ab62ed85a78b6a0312225d0a500e240b474c85a7205a1a34038844b039531be1a0839e88970604063819700be441402690fb029a04cc6378ee11dc6112c756914f040643240b9817522a23b4c01c8ee5018e08e41e685d1227e01b28a8c491023200a40e285150c8d453e0cb90cb0ba23b928a3c341070144fe89f866a8b4f4294038902d0b4e3a66693813f1c7a43ec0998e988b4f40b434680710396169c00b804d213a04fc0998e26889708e403f8205006e07a486586b5218e199c878844b00d93b9e2c8819e8b4f441487d85a702663b922d3d0fb0302035c0cb805f047201fc04181331dc20f342e890cb040602ac20285a7087610f476c91511dcd44ce3038646a20b04fc09990bb1c4d40b61178ef89f8f08ec29385c5205a07326c6c5290ed51a366f58f048b4f19e488242278dda17ba0e5c22f1bd601c434681cb01ba03846c480d70302065c02f823900fe089c86d867921fe1a5c0f48203040a350c89990c8844f10f48a341cb80e237ac117868d229e30fc02680d70302065c02f823900fe454c6c481cb21b643fc0f48203014e02ac0b981751f8d072e8a98d89187e01348ab8d43044e05cc0ba9155187e065c3b590cb0a4216fc2d38d8d04be16f40e586470b2202aa8abc197040a1dac86585a7228d454e61f804d0106065c02f823900fe360486d90ff03d2080c10280a70156350c0b9817522a545561018fc70155360621d843d1b0236348a8c0691f81453e0269014a28f193c6c6513f8cb609a2346d0a519f204ac8a3422f9bd6065c03f913f01a61a341175137a17636e27a0c029002e06f2346d13f01a637ac03891511c9e) (ReplayFast.packedGroup 6 0x457e2ca8646a2bb135c2194e979c8e38d40b38da2902720040b68db91026021416991450f3e055474b8121101d38c62cb8e309c9310d42198457070937664218dd905be39228adc4bb0925456628491578e9e1b5a882c3030106021c1399104a2ab09f40838290a2a709f41485123888216ac3a290da9d2706c46df4e49810602148918dd89c8b05ac74947ad8f5a05544504e318112020c22e84329bab139c284484d83ca210a0b6c16d05b1210e0438e311086059c0b48e44908738c404180871b3e05946ea482f8ca623a240fce490f7505b68a2816c8f4f0fcc2b547a189ce07942b642a387e613120b6c16d0f36041c3e5416d8046005408982cd1b72021c042816d0f4a1e9c3d0828105221b4436e87b305020a8a0b6c7d3105e21340118015022602ec80a82cd1b72020c0428843103e454c13f82910db21a548aa816d026612f467e5155826e05b2426c2cd104e455c421881f109609fc14886d90e5a4544426416d82da05544274827a2aa04240838826a2ab1e8408587b08547186409091550545455e3cd87d3105f008c00a8113105d454e70d8d9502ce3872417cdb9059a030401281d70502021c042882f05221b448a9915502420a7c46781551c5d455670f82df1c3520be042882f105605540908e1aa2a70a0436e86e305ca055446790778c3241da8a8c46f0956120a8a7c15511c5416630c81210956042424f9059090545162688305010602140bd513f89ce079489dc3f30ae144de2419135852244c636d872e9d33020c0118015010a3a640bb51239dda0a7c70d8e9302d636d2776c083010a3bb4717816b1b8144461818083002a021c0129025036a08ca882c5990461438e0f282e70ada1d8c3744f0b8e9e141a777c1e502aa3c2a718c083010e02146e18eef02d638c20e5c43f03953bce06080bb04f139260aa88da8ddf022404386ee9bb3020c0428dc79bb2371a3e8d1050fa137668718e4902d237626e3cdc71de5442604180851de237140b58e348cbf197c3c6510585a21f2a874c61305020b4414881eb0545373e0b581651b9d38de32988749b8f38dc0b58dc6a1c705940b38da4a1bf09540d081d8a197093c85e50c980a202aa4f5c9f913d60d644ed41a7834e06a430250c380fe08e486d50bd8332076285bceff060e02a2853c441067e14c41cd509f819a035c670509d81be085c055415f85e2057a842c4cf083a191a81fc24d042a40b60cd81f8a053157c2ad8bac9f6f15542ac8551174d3e9e273850a9f4b10242038da68f0b1e142b64f9f8b1616441fe4f918812024a7c5c2071f1537a611c823b1bd13e3602981189f17024487190e89eff43ac0484f79810e095c0624f738b2216127b8c0ff210d3dbe02b802e9edb065410490e89eb313d47aac6250c093d3e13883030b3e028411840758472098c03a90e883d308e40ca820503d13d1e221852507293cfe2e582689e7b03e40924f3b85e24112799c2251e5f037c0554f2b86260a0c1794f27937226ec2ad89b29e4b0cdc03884e09e4713942844f21899a191a08ec0f302bd045e08e8017022d3c762ff85169e2716343234f0f86920e8a786c59d0c8d3c262838f058e161d821c4c4f1037214621bfc37f00360e2277fc0e101553b8e31985f90a313b6636d828e9d8b1c9c3a585070bd2120275ec37109313ad623184e09d4b17fc28c851700ae0d141c04e778eba1aea738c3770a39398627685829cb30dc481f4e4f89e200ba713c07d01021a342388e138e7a1ca42414e1186be1bec38e4e0b8222125a702c4f109de00ba136c26d2221380617f86469bfb04340b74ddf8d8608426c4c273066535560f985849a9707cc1794d3784e61772693c27f05cd31ee0cd81fa8f2b020403f86b48f0b1e143b04791863a1df482985dc8efb11a406246b589ce15c2350c59920491a3623884ca8cb3017c3838703214219f400481cc8a77020422086788893135c8428305018a020c0bd43e38c86191421642c986820f4c1cf42ab80a202a214dc3ff08060d0c809422980a6070a0e5c33f077a0e5437f806c836b18240e141758072034c1e3806c82e713cc2c140ed847a44d486d40d189a205fa05cc085018a00740ad4097819e00fc206809480df163c0e5406b80de01ac3ca8f2301c640a473190150256005c0938eb480d701bc3be8097018e05cc06880d500d6032477c8f3b1bbe020c05c8f2702720a6c75282c91e5502e663d8ef90482065c02f80b9009a10a40ba8ed90cb203b205ccef91a4e393c0a38f3d017203b61958f2a817303b463d807f05be02e40f68163020e1ad487086a100223c740da8203014e005c02882ab04523cba164c2510d1905ce04b806f1d7a025c3be806f0a760b2406390291a6e032c674804d085205d48148c3f02e610a46a580a68593065c16491251aaa36241ec83e30892429470581410f21362606380769aab018c84f86810656384a3c7c3e300ed14ee04b806f0a76036470891231b1114ee04b806f1a6e448c7084097812e14ec3c742ab87ae0494155839e8d6f00dc036453b80de1df429d80968baf13ec7c5453b8bae1dfc29d86b7029604cc1958ec48d6f3a9409c832b1e4d14ee35b85d68a6b14d429d86048d6f1dfc6aa913a8baf065c12086b70656175a35bc6b7028a04fc79346b79c9e052c73845d78bae1adc6fe430d8de6))) (q (q (ReplayFast.packedGroup 6 0x43fe31090fe9a3b33c466d816719dd337e66f8ce102d2347266fc16b02ca337a242c06900c633fc1da8cf6833f1864237819f0909460632782caa2ff01a403280631a320ed4688517d80d2018c69e83b51a6945ee2ca85168df70d7c37d8664a2f313942835177860609cc19b517599ee0eac67a516780ca018c8b351738b3a40928b8c61f05ae18d28b7d149051d45ae3778f22a2cf391c8b3916b22db33cc09a8ceca2d70194031814122d304ac685516780ca391c0318d0319e204bc698514f803a004c08c4e479c8e052c099813f1c41391e74f8e470272387274fc12d028a3a7a8a5c1d10d0e048a89bcd15025633ea894c6d305214426099813f1c5143fe03480670b66152a856c3bd1dd1426618b905985fa0cca825c10b21b21b643969150a00344c486c4f9380ce0194190828305953e2e30b88e89e1313ac2a44f0780ce019418d82c09e0708ec3bd4f01840207ec1418efd85fe0bd2776c1931dcf09240e64ed9889e452c38f4e31808a38c2759c04b21311bf637e870e8d1f0d0c1fe41e78c461942002c1a303ad000e16f8207000a055c001800d1d65001634790ad21fe19cc0f3800501213b0e18090009d6708e47c540ef830e03bc0914e9586a21812722c24103a138c606e80729c3f0df4029851c82e305c408e4ded860e37660bd80d11b8703cc8434dbb8ec61cfa6dcc29b203136de3ae86d08fcb049c16545e58c1e1844309860d0bca178c3298db70eca1d0458d88d111a6301c18d865117f616ec2db84c7098a0314605815307da0fcc5df87e512ee05545ac828305fa0bd26dbcb1b11a2234c603831b0ca22fec2d185bb0b6e0314605856b0ada0fcc0f08bbf1e9e29cc0f28b591b6b0bf4795496787da15aa280c6d10db6195c3c685010c5d23be47781070216259a477c92b02122b12476c065024e008c06248e98502055483048db85fa191a467c3a707cd142e023908c85270d6c244872b0e5e1d3c36d850b0bd60a4a45bc35b1157139c28348a78bca179c89b48a18c860cca42cc6430c82214e0bd8179009a02aa425c4eb0a2d21062a984e50a0e207e20787170ea1204e2738f090ad5203e27387490eba15aa405c5a509d215aa3f2c4cf08be027c825864308651f461b18375005d1f0e00b91288f770144057416d82da1eec31a861b0f7701ac88287f90ca61ffa3dac4e70a121bbe76c87528ccf0414149406b80d61f4a31bc5b30bb1137e7c08dff040e3e4a0cfc7250e62127a035c16d0dde45140cf806b101e40443cf84bd10160456237905880d705b48a28db900d61ecc26f87bb03ca404405d8023002a021c25e84c1022a01cc0908e1f1d66051468344df8f6602ec044802700460054043806f0c361ed431b84bd09821ec408a87ab00e60e14090835b1c46343c0a28ec280d705b43e891451b7201ac0aa90110046005425e8115103d0a760448083004e0054333842e80d705b43e891451b72022404380850f860a740f2806b11b6186c31b84bd09820224043806f1b72020c0138015070a1f9426784df119e228409088128fcb39246dc80830046005408a88cf116e22840478109024236523e1c3090fa245143f2429d85020b8c37387290c3618dc46784bd116e077e0849150833f4514377819f02da36e440e87c303be238c40e91450f8603040438025010a055442088f703ca3c1c74a829d03ae3c0a420c81d0112020c00a8087004a0214037859111da40642c4845709e622744778553108207140d88f0083bf36e406080890106021c01280851162023c42581e511ee238c0aa8db503be213e27985b70b15212e0418087010a453c6e1484786121b8631086e0907f0c243284823820a120a40fc085010636d47769109053a391470d4813902636ec2038db6902710242058ed49003187431a47e5804600540898dd88fa3030401281d68ddf067c42c816d1b72213c37787a5897a4042377c84b228a1e940aa88010176008c00a80850dde186c31b84c1022a01cc0848cef0272386a0cfc813228a067c3d2884f02aa020c04380850ca6215c6e0885303ca370c04788470f5b133c71846ef8112020c00a8087010a3c1c6e281e5011e082442988471dce3bf20cfcdb902da204c45591450f36182c8a286ef099a45140cf86468ddf1bbc32987f88ddf16342cb881e833f190c3f28653010602143d6819f1c621bbc04791670fa23712377c6ef114d067e0448083002a021c04288e1107e23cc0aa82d1033e37141048efc8f5b194c04380850f5a238441f815505a23c1a3d6ce310f5a0b446e088368f5b020c04380851e0e37b404787ac8fcb194c043808503ca1f9441182d11e0e05543d68e3111c1208e41f8e31104522ae409914511d21e6c0b68db91156194c71887f89157194c06080890106009c0438025010a45a445588e1011e05546e18db503ca077c47985b709e63e7c2c351699b82207e3ed9169103e07943f251698182020c0128085011e075c6da516588ae1382724c089010e01bc0418027002a16447244dc18b1a1bba474c813228a133c474879b03ca1f6c3f2c0890106021c0478def07e61f92474c813228a133c32088e89b6b37146da829d1b8123a60448083004e005404380850ca645943e088f3118e2384455806f02aa023c1c388e906ba37228b3c6ef103d459637787f2a2c71de48b0c72d0901) (ReplayFast.packedGroup 6 0xd6420887130e161c42404c653113520162ae855b11351c4628681b12365174e32988ea8adf194c47a420f8f9e083c03e808100f601fc2e987950ade202c2b885a30fde138c2f488050b8e104438888d720c6132a402c6210ca216748d987d98c6a18cc2a2854304b60ab4164851b0ecf06640eb45d38f9e020403d87650e2e104422684450826194c10786410ba61d9c44d88eb06ba232425d84e08ecf020403d87650e2e1044226844508261384360c4c1097a222c1ae887e8ba71674402881b0b931304837420f810201ec03f85c90ade1d9c3b286c30e2e174c10745c980f601fc36085c9041d1b06040807b0d821c5c2e384108f9f1f3c2cd87d88f9f1fa403d807f0f9e22bc40485970b2223c440b87950362377c3b34809915e01ec03f88a9101216340d888a51cef084473b8794915f16642cf88a88f9f1f3c3e2859f0fb11f3e03d807f0362084435e86bb0daa1d743ca87cf0bd6139414787ef0ca60b3440088ae8f9f01fc03d81b104221aec3ae87950d7a1c2c36a85090a9e156c3f788af0c3a18d4166828f04fa45c43e748af91ea164445751b38ca6206a8d8c283058546be08591508ba7174c20851ad859a0cda8d5c3170ca146a62d191a78636079a8d2c30903cd468e12781dca34300a400b81c2a33f06640ed519d87fa01ba8cdc4ed0b1e14627cfcf9f0b090e5e19d8396a3330384056467b840a19ea8cac2590afe16f2722c1971c89464e029811aa323156c2aa8b60a31b3ee47df85691f01462e1ae8fa6a30b133424a4149829233b285bc55d216d30862ae85570ac230828c1c3b719c945fe31284eb0a8545f64f4855513c5453e5578b83021a254a862c9e1216f158450c50b586ba0d6c4ec50ad8a9e15742ad8bae9f6f2ea47db8ba2a13f040484350438342410a7ebc59109f20fec2c14fcb91f2241c0d888fa99c313441838ce09e6f151c2a182bf02493c0e12781d89dd7085c773c051014d3b8e67e81391c55363e846801b073d35362988ee6804301946a680211b1e3b8c1dd83bd1dd53b8e03280631a2e0ee468c4edd89ae05fa6c7c4dd00ca018c0108d8f22fe34526c7cd4d004201941db90ac9af711c424040219b1e35ec01080631dba04b426e8d389dbb04ac0104d8f804204ac6c74ea39b0217826f4c1931e05363e6a683b722f90ba617490369b0b0ec47eb4d7d88fa18126bdc021025a0084098802100c604ac69d4ce599ca0f041e38fde9ac30f1c65b4d4d804235840828ea31a993586010813f1a99356e0b580cb012534fe69f8d109a9b018c03480651a22008469fc12b1a6934be2ff849699d734cc69c83ab1a6933a61d58d1499cf0ed48c2409584160252672d1911f95338e2ca884a99bb04cc76b480d876a33fa3dbd18b1d051e6684387978602056a3a6c72f0db60a5a242c5e50c5d01660cb877a804335ec010805907760ef40328f4505d704cc7754241a2ae143202ccd7b004201a403280591dba04cc79b41718482431202cc021079e01a40328f3902663b7a010cd7b00d2018c0108d8f1b0e01a40318d8f1b2601a40318d8f07663642010cd7b00ca018c0108d0b1ad604dc6984021890a35ec26d83a9017a01a4031802100261e5c235805905d60ee41e18c3d1aee338c1c1918319ce018c0348c3d201a34d43db806900c6007c3a682ff060e05c43cc81671a491ede28c8ee30ff613ac2ac87ec85d7016403280631a3204dc69e405980c6136c05e83a908d6310c6718ceb1b26136c672864300c6310c812806309b633943218d3b1886337403380631a9a01a46c285290c86032c03d80651a2e060c061801f04c208ec2ed8059040e355c0fc81fb05d60c042d78d2b02ce1eda02cc5bf00b220341334ce580c6310c0348d850752191c6c99183075e35f2671c0bd002642dc77f8ce18b32191a3cbcd7b0f2e01a40318ce1231a3612670c06900c633846bb83c31b0d338603183ad077235fa3cbc425090a0ea48a784231af6101420b84db11b633743cb84db003e40943a64cdd80d2018c806832d1ac2356c1dc8d5e8f2f09843cb830304691e5e6718063213e030c032801f03f21e5c66e8ce119ca34146a281371a5d339601e90b5012933860338063047608e46a44cdd80c6427c034806700ca01646738ce119d233746f48183087e4252671c0c300c6007c10181f91a7e338c1028ce49a7f081c1058d3ea31f16dc328514f8042004c3058609070935ee26e8485229e464c6bd91950756463a8cbc01d0026465a8c7c063231e35fa8cbc60b02314656242914f232635ec0318d90901b0e344064d7b80c60ed41d7918f1af5464e8a7848500d2018c6c19193077e463c6bb4f938c463e4a8c9d14f00c601a46c3514f80d201948a783c10762137476d81331e69453e24284dd229e124403491931f960ef47eb519380d20edc8c8c3cd1f99463e248914ea31b35f41d78d929d0b1b4c8a94485890a01a47428e8300d2018c8c5ccf7079a3a1a742c48500c601a467b8e87079e13747424485890a0edc1de83bb1d1e1374746448580c612141dc8cfe890b018c67e84dd090a33ea8c4c62f0cae1e028c3c01d0026191c1828112a30b0ebc6bd4ef789d614622a5c6d3052d151e2a585f90a8d37762cf90249b97372c77b81691bb9372e0b581651b953a8e03480651d4604b472651838042004c2cb85950705)) (q (ReplayFast.packedGroup 6 0x4afe8e2918aa57b41bc3a884a50e5a35ea95dd1571f4d1cd639a84c6a57347147d352458cc21d2291dc291248a127a8d8c283247646c20acc3010052056295bc6570e9237520cfc121033d4ad613e82cf02160a42387c27d0c321d1a1fbc15302f1004600884410e1e0fda897c053225d4ace26b859722654ac6273856ca55f06c43da47358e6a127a956cdbb0ad54aae016847ca553121c8e288aaa54f0fcc207521383624832832c3f306ba35ec832872b02a61d8c90982f8a54b178489283e4a5470d341d352a182f205ec0268118a53f0974002529d821644d294dc51700ae06f294cc61508de458a94bc38f1fc11f6627587d8a52b1884328529387da0d542165291a0c6131a449c02111254a3e3e88516a51b410c945c2ad05e54a261ba851aa40f042c9035255862e4952943c35720794a160cd9256a50713ac28d52818b2a3bda93fc5950a3d49f61268332a4f711c47fa5279803200b41c04f558c1213ac7aa527793f615644ed4b118c26183c588482180422082936d25f05e549869369260a4eb02140129238a4e7049c160527189d216942b6526f8c261844545526d818607ea935c2f3066649a6126926781be09e2932c9b90ac226a2931c085010e0bda930c30124be00bc0acc1592471494618091f302b20c040939250a4bf0a24145802ea4bb0214041817ca4ab0bdc17a80870bfa495292dc317066149662018434a4af09340fd5255862e415c17b925384b21942928c2830642188c91d82ca8d770bcc35d8604a2bf18248af524f84f60a3a926c1d324970e7c2a451b78b3646da924c6090b363b0a923d021037948266da83132411491636987328e6b1cd439e5243a486156c2b08ba4a487308c2af8bb08ddf179c3774eeb820e3baa8e0d1c1080149060479054a47f093c2ed523d8056006c089523ba0860bca91cc2f905ea095c0fd523785a2271291ac60b0b2e134c46d49998362266282ac27d020e0b3c82a816ea46704148a95231a4163e9a18fc283063e0bca917c05700a6125a916c5950bb134de2cc8d36a4570a0c17d48b786b622dc8b0d1610ea148a6238922788de2ff282fc61720bd420e26b9082a44b1d14383522383ae1532910c35d06b62de290fc10b0905487602b8384a4370d747625219820a0a5a90bc45d07fd485601481faa427078435a5135a26a12228f3d1e70ea148460d683550e99483e13e86170cad393e28f851906f6393a43ec02110f9483613e828ea417455c14b5209a08646c2903d135235d116622c85d8a40b168c2ec5203859a41c2900c4c10c6547fe36a828f23fb0b3431a51fb84fa0b441474e95869e3a528fcc4630bb147de0d8808f042147d617e91f385060c4c17a51f180421ea28f7c04f015147b61168231009e02a407085e0a3d717b424351e9888a17628f3c72d09113b860868ee0a3cb0d7481d4f5985063d628f1c349080147860ad9026a37b46f41004d898606362239cc7390d19477e1a78402a3bb18742a64af3a1b20a4413e8af2a3b715645094e0b8ab615745d9437989a60de470551d9860644ca8ebc0f30225475683482e6a3a7055469351d18056006c08c51cf8036070a22dc45b018947361a88402a39709b42ee51c9a0f61a928e3c487238b1cb43a851bb84b246ea8e1c6210a9947061a891bf8686145a8dec1a9033614628ddc201005a100a8dcc4cf204946de1b6884aa36b03e40ad51b38f061b4c3938291230717b4241515b89d644e630e8542a0cb11c43469065090137f636a873c8e731ce46fe504d9a4e41ec86b4533871e14ca81ac7470ec215c2814c35b20793ff61b6851c9e7f116c1b784369dd70b448a94ee18db6454a76cc37b1d3f06ec28e4e7788b20db41f24e618e8e1d82724c6ed05cd1d363a684889bdb068412a82009bbf0f5c2a34d5b85b20cc2673c5ed052123d62a7916a91d7035476c48c989a237b2001c23d000522be0c48ee090830d6442048a981b63cfa32ec0d50cb922962229182812b00f404a489b827e3a7a44ac3bd19cd0a76267829c911715448144675819e19d243fc597227121ae06b8770903713348ad481781be3baa408c03b1ab520262678e48900b03e409347cf8a9e3c8a214c0e108511c6617e90348d83163c73042e984ae0ba235dc57d2099113612a8ffc841f11342c6820f0b1e239c3e4807b010201fc2c988170362084435d906300fa1b02388c86b0ba701f403f8d26889b083c3e4807d010201ec03f871111e211342ca88e50362084435d90630ba51c463e4820f0e221c643fb476584b2031238cc59500f601fc3f487c51cee1fa40d887c48e2301f4040859d0b32239c3ca87650e821b0626488de889b23c42cc8814841f1f24226820e8adf0c24450420f841e01f4040856f0ba7132446c456f8f9e1904040807b0e7e1c5420884450ade1382226c07d0102174c264873f0e2a11322e9c58f0b261f2403d807f089a1c6436188d70e262042226c6410f921f3c2c7807b0102104c2088445089a1c4427085d30d82194c4644711810201ec3e78411088a190438884e08adf083c3e787110ade23022e9c35d0ba51c4e0d882108adf1c4c44a84c10add1c4e252808100f61c4a2e9c4a5010201ec2e9888b0e2711341ab84110e261ca408584888ba713042e94711841e1f3c040807b097612f42b7858f0ba6164c4028809089a) (ReplayFast.packedGroup 6 0x37de2c68df69db3167c76c50378afe46ea738c59b1ce102560668094871316741c447d98102448a076c18501d910c630e87d8885f10c4320842e8ee308f486d865b0ee1086e10d90371dc6071412c86c0861714c41858d4ca69f09c413580c4a69b1674700534b862e0ccc1389254a69313843228332a68f151c2a284f5073d4d1630d84dd0c654d0e31085bb0ca14d062ca933f8f221b8299ec10d21b14cee82992e10c86177299cc05507014cde328825924a60bdc99ac0ff02b54cce1989331863a0312997c31d0ca2094c450525b85fa496a996c1451ce635ac0968ec6a65708d4119826b04014ca62c2844d0a9910d6041808908694c9e2fd85fd0205037606e80aaa64b13bc1b48516a64707943524003819a000a97dd2fb0a3d4c8609f812b1a114c7e25884b911094c7629e8604a6370c1406853198c4a152298bc47b210d4c560bf817b01e63e32989c287210d4c462788674a60b0adc302516983ca08327bdcf571bfe08247c04d319c8e34c48b48cf29b6f36dc2b64f518db61e343174f4b86d211e424b4df78b5e161217cc085010e0be26f8c089260937966f28f7b1bee08247a84de59bca08141058df09bcb37941038f4aa61f09340fe530d849a07e2171c1e505c54a6e025908c8ceb165428c403f807e19d2771c19b03fd0676300819d253505167718145025e345a985cea50c094c260f2904ca60f015c28b5305868600ba981cea91ca633f40998e2aa60309cc11a4ea99a76345c09f8ea89a7704ac0968d3aa5ff0b648bb52fd8c12191a97dc38109de146297cc25704010d3e1a783fc86a7180c3008352a5ef096c0ec5227a5d6489c5f352f38c4a4b6430252f1858e4ba607e8604a5cf0ed41e68d64a5b30a1496c50f980a243e296cc287005d1f5601087d4a59f09740ec52cb89aa3fa4017810f09294ae61468604a4eb015408c526b89a244ca07ac0f501ee1812930c5930c8d494614382c2915f065c45751bf813a05ea8b7c0c5013a232286ed24909da164c0f98589237e0ff284ec4d10c8d418618a80c49da313448124365896e3b420acc19f094a13441b284e108ba05648305065849a09e2830c19f094a41bc2ea4ed595aa12b455a4bdd896e2f72768c4b117ad356e6ad84b509562e5a5facbf50956303a6f5c29b0865299e25b84b114cd2f762588bdc9ab72f842578b8a985729b42558a7497fb090414742899daa343c1db8ed0833f13440cf860b0602191c5fe82890b412ff61b2925117f90d96268860b0602191c27084230926180c18b836497fb12f42ea4bf38aa2156c57448038042200a5efc5fb09250de60d889a286cb1344180927505e62f7c0fa82590ca217ec249837906ca49825efcbfd09a24b94270435386a6497a596c4e70ad52c862a98c2a8e6b157c2ad89e6833f0a240ac819e8bab0c0418b8d5a833f1cd40cf84d1060217543298c0b1832208c596473585121cd23bcc7830c5d0a26268830117e617dc2fe828882b30a0c0ac4735833e194c273830124aa179492881530e6a09ec3bc904920c22c823bcca6b16262b245f28bdf03624b6239ac301062e0ccc92a815324a2067c329914505e609340fd801f005a37ac8248b2120ca1cd43bc8b0b0806290497381b106aa4ae239aca910e6a2b52590cadd0ef22c826f5ca6b16262b2413e81b11bd54126238846f17f52ff600f81fa82b305641808db506260ccc12681fb24d6006408c80d097e74514180831705e60ccc13781fb003e414a597c1211d8d1de627385008e6f18942a245d58ca62fc2144c2890c8d0bbe1ae92f085130c5c19985d50ca1067e0cf8289050609ec177873709a20c0492a831706620b343bc8c0d165e306a3bcc15309ce1de497584c70e7a1ca490f477994f22ff459181b108de18648b74737850609ec5f08a6d17e62c540d884e70c320c0418b8be706624bac96742ef95962bac56b8a9309ce11bc30c87790e6e4122144c30109a244cc144909d0b410a4e0858292851317dc965830105060a2c14486010bfa4bcc177833321ba1344974907304a616f413c809f01a2046400d924a8a67169429952f58b42191a542ca8503622bb295cd2b91af52cbe597882388de18640908735093e054c39981790e4e208a979c30109a24a8295bc4e7036209f495b52e98982459284ec31706661754839419f82b20c0493a84d124aa0c5c928833305e609340fd8019003e00b423e92e9033e427408c817e833f054c0628403013e4b9c76e8355020a067c97584c70e7a1ca46bd8be10e6a2c520cfcbe717fa067c59147cfa0ba1f3a978c35b16f94bbe2409291a5221c92976c35d25d94ba6303861b25d14bb61ad8b72a5d711c42398be0a5d31aec32852538646494c17952e789a24b94217809f01894b9622f80c4a5c736ec7fa5237a46e0b4c54652bba5760a3a970d053066d4b7e2b592dd9b76132296dc5d104cd4b6623992d0a5af0b6419746ef8dde1422280c6130a014b561b28496a3630c8431191b0a5a70fb42624deb83c20bc41988333059a09846f5828ea2c7154482e8f22a1cb439422747918b661e42280c27d05a2195c8b185010f020a3c282862ea5a309f4168916ea59f0b348b752cd83c2168c2b652cb8b2e3b0a39ac6190e694b268988486a58f4a44368473582421cd2962d05306654b0e1ae835b16f54b0613e82cf240d)))) (q (q (q (ReplayFast.packedGroup 6 0x2ce04586ad060a14542278333044206fa000d093028212441c684cd031a182c0008203204a1674059876f0ca902ce065803d012219b433990d30d36063c05981850302060c24580f3023a0b6c7b68157029a3adc1788ecc82af34340af8d068003424c0a08491071a00040ab8654843719dc10d8137026a35aa10dc6771a16053c68b4001884e0e342668141092213840c690930c16000401e84470412015471a8e9b05fa044c014930d0cee086a000c0cb212606340a08491099a13841c68427007a111c10480e700023ad43348133026e41946ab46698cba4194683465d829a052c763832b00da3b3433481851e91111e065879d0f3e024403886730d36063c0c281831a1a05347664427871a0504248818d2126024c0ab84530ca9055e32e81408003424c0a08491071a1334270818d0c160ea4223815718de0002049c093029a04cc75f4093812634220abc3a900aa032c71a8e9b22da0bf4089811d005203ac2458181031e1a6434581570cee4c3410d82df1ac6343409e8d728437354409a8d068003086c1d484e10196000421184270caa44b4339869b031e0604245869781e6056a32ac80d029a3aba229c0cb225a40bc33980b31e9100061d480550196236c323811d0226122c014802b0302063c34c869d0d2e19bc32d912d00024d5432a421b88a604cc049c1371abd00060fc81ff043608dc12c80010d82024c20283828cab19540a681331d6d20366a281371a0919de0a6814b02663b1a32ec0551e82044a32acd571aa60ee46ac42b583ba076415a81a2800301ec00080330cf2350421f8d4288a73afc68483bb1d75109e02a8515084d113e18b9086888f13340a0849120121382204c0f502250e363bf814083c7069c0fc4141a12613340f18143028213849cd93028283078c0a080cb2126063401d812b071a01ec30584dd0592111c4028129024e47d4014844f0302063c34c869d0cde1bc40498091080a080c34784531ad210246b3445385320abc159865508a635c232ac4091ade114e895830f046e091c0fc8d48889f34946908d2900c210ec15782b31a46347c0c282470ca9111e0a080cb011634546888d310876111c0c281811a1a3404193832b010a03a499084fd1a26102440886770e46113c22980210b963f0468d44fda10a1a3a223c03b0196063c34c866f01261014204868f1a250e3609f81e38196424c0c684cd19fa138425d82c91c56203401984fd031e1a64337809309c20b24045931b006613f4065818f0d3219bc04881e3088e3a0c1c6890289fb06040c193a5100a13f471441e38406101402d84e10592032c03d818f0d321a5c3458679046e19744028129024e4e948fa802901d6055c0fc81e30d1e398a9d3ce8d076e3a1a406c4cd2126063467e84e1097638ac164880c9c57022c98d88fe99fb424c67e813309ba4e6c0a68e2a99fb13749cd8cfca73b04cc7164cfd99fa33b609b8ceca737133426e849508f6049a9aac2070472098a8ebc1a7208945b61948e349d370cb471ac647084634ae22580e708d506360c6849100aa058c84991d71a5538ce12386789a5701540b38163022603c4245cd2b0915371e19f843f072934ae0a681371a01122e69581331d3506360c6848b09ba4612677c6130c222bf2245d09302d6059c0b1848b1fd633bc0a68e40901b33dc4068cfa8cbb04cc88484fd876e38920c6d09302d613342708491097a0b240b3860b031a236c323865d19de052c27e465d82c6057227ec16b02ce032c045807b1c7638fc71a806108760cb41938e331b8e08f40c2867f0de64d54187418d899a1384248848b097605ac0b381632126022c305818d02b600749cd418da2da06341648e3b1c7e33bc70d8127025200a401580fb274e0c6c31182b30c0a47346e38e2f0a1e13f471e82470a4219729cdc64302ba056c18b939d00520a2c17993a7010a495c9cd53a78056005c2c8858f07054e9671d8e3f076e33ba9d1c28105c945b69d1916d100a38d29d1c2cd029645b44028ceea743444c6da82d8a73b16742cf939d07064e7e015815aa73b005c0ad539b81d241841995393828245b270dce1b026633ba8b6ce4722d9424e266804b2726039427084bb2119399611f9093115101d60ca820500e9398e73284091cc54e660158382a72f00b4015828d068d4e5609581351b454e4e266938ea7234224270538f8096422403983e109c11e3e072878ea71b01240e181bd2717167428b5389834209540eb53878ece01249c2c0bf20294e0e0238118a7030d241d3475b8a4e3bb4357875b0ac54dfe005800f0ef54d9e2c793668d73166435c537d8c8617829bdc25d03b944a608591288ddf04348a945e38bc61bba9bcc27d05a2481a9bbc5b30a85114621c84509857074c0de463788c618da533ca6718554dd62c89132a6e714fc1f35069a0d2131a9b8c9e313ca16944f3536f810e020c11587c6a6db039403180c4a6d7021c12a80c4872710fc19f8392a6d30f4463741a983fa07e40d48582a6cf13b42c253658b62176a9b1c5b10b093abe0998eaea6c3034c036535f86e24d762ce884a9aab13cc6aa535b82a642c29acc62305b14d5e26a9046a6ab0a6416c5353825a04ac69e53518b3209cc2ed4d4b85fe352a90bc59d237734bc28e4d558b263552891c37110950a6e1ff8597242e0a6a454c23f1151) (ReplayFast.packedGroup 6 0x10ec1d98454992f006c1d1471d80a218243058c968e1b101c22885690e3a1c341fc4cc98ace100a64fc0550235325e1a18d5288a3101c22848c78106417411948919122149c2948cc89123327c2928c9690eb11741bf485780a234a2426c34f07fa0a343024843833a06fa413c4711c26131240cc15520d504be7238d31272633c40978d028fe70edc1d58d7e8fd7038c03b47df80aa03c408c47a789d21e9a3edc15521c51f2e27387c78c264b423e0c5ff0bf64dda3dcc46f0952120a0afc15f0f951e6e041808502ee1e6c3e3884d0fb51ec62cd88748eaf11c408484828d03020c04281770f822064421415f90ae1d5c00a80230f62058c08986810f7202ec0418027010a041c0af87ad09760e7c03981410fbe1fac1de8d1c8fd7231c1f9887a8fbf1d5c0428857002a008c3d8816302261ee4041810702be12ec77a80870fb6157c448844b112d1f6e3f98e630fd51ee677a84a5099a3ad498f46818112020c04286810f723be40b58dcc8d63020c04286b08f631d5c04180850d621e6a3cec4bb1d691d5e0418023002a021408c81770f363bd4314808501060054011811902ee209c0af875710ae00540118119010602140bb88270f723bd431380270f5a1e7426184630f623e943ed47b1810602147288e3f02ce36b23abc083010a0054011811902ee209c42b8ef50c4e0b543ef8757075215643d884c302bd1f7e3148ef48eaf1d5c2908083010a0054011811902ee209c0608027004a1e6c0ec811d0a520e9c0a047b98112020c04286811c791d5e27f88570b7e3bd42b18757215618ac0418085002a008c08c8177104e1ec44218171023a1f7c06080251c3607623d8c7b90f62386e67192112501215e77a865310ad23861b88f1d1035231e25d888690eb134c1bb843490af3bd4314885701060214082817720c9215e77a88c70106021442b86d90d2a3bc443a86b111c202ec0418023002a021408987c102be055484084bb024e01cc70d485785aa215a463c2d5118e12dc08588e108e2120c39786db10af43648a988751d7e215a832c1070f813af626684bb1d79417600a80250385416e25d918491233bd42af8551112140be1f992ad098911662cb8458a04f0f341e38e7e9caf08241038e5685f30bf417c50058b3e4012807c5fd0c02150a7c5c30305fa01aa7b6c473241d33961de8ce49deb3bd43ff4f498106021c1188083002a021c012859d038608aa77ad17102da3bc618b88f29d9b0a0c17c4e99860e3a626e5c087010a0a0c81341419b960502763cd9b0a0a369a75fc087010a0c849154ebb8e060e5275bce2b11e7021c04282fd05ed206640c88f303ca21d2680c62109e63402758c64f0a85393e2cd8e4e851b00b4015828c9d5f166c28b4e9f88e60fcc38787610ad53a6e26a8e83860a457a697c4d306ee34bc7384d73860e35ca732c02b03e64672731c087011201ba721c59d06fa3a7a71dc23301be02a271cc4f1037239c271ac6092699375e3048dd69c5331147148cd09ac70edc1e08d629c5f0edc6424e2ba20a01aa6b1cd63198d38a61db8cc695c32fcc570855515c937de32989b89bb703540698cac9baf087c0df4dc98bd60a3a6e2c6090092070c0cd81bf0c7e18ec718900f046135ce9a783329ae303842354d6f89ca359e82e85069ac732f402b8d289abf064c6acc23b0399355e5c486531715354e20f83869aa30f4465e4d4989ca483a6a2c4e51f153506086895a9a53182430590e69a4b25bc08589309a43041431e863f0c163482691c4670bc1348692e88269a3f036c7324d1b8c4a0b2a68bc3f325bd345613f8d1383ca0b9a686c59309e6161234dc595245a1a6c2ed4d098c160c1c6c64d078a9a33f415c860499fb096c00242c7858e4bc4093432f862e0cba41fc5a3107d0e2e1c586728347068c67e4d05889a1512680c5b70a8533f612d82b903ad302602680ae97df096c156800492ff167484549038b6e469a408c59d0a3110c62189072901b134c1bb84928f3f18842db85448a67155c299479d870e12ec1c1476f847a40ba37ec6410c8605ea37dc02d004a007c00c830124d908a60cc82288d3b156c4bf469b80e241ca34cc4d102b50d7e19e83f90dfa0d7a06ec04501b91a2e0278efe8cef11c4273835d0a0e0fcc9224673a07611bc82d466988e60a8a32ec1f305ee195699a82f2889713cc6fb40c38896030c0b48ef089fb166c28f448b89aa125a229c45d1d61113e2d78172889705ac0614447981212ac5f7442780720cf420586fb075b0324036438d84b208021bcc4d309310c2e1ac8506843712f4319418f831e05a40b28dda831f37240b58ef4828305046d4411d823a36720c6c01b00e5057e6d78e4102ce394a0abce3902ce392a0a0ce4d02ce38ea08ece2f02ce390a065cda71b3a36a4221819306760eb418540c39bae05946e240b3807a2864512854f143d024e50c8379137502463298a16807b00f450b8555142500f62a8855b14390006266860b212606340a08491071a086c000810f060a191c0598655007a0cac2298092807b032c849814109220e34266818d0002043c30583050c8e13f40598655007a13842119145043601541998e9b08960ea41b08371023a030c10180910ce61a6c0c7818503063432061c0e70b42030c13c411d82661972061c0c304a6093496584fb0b15)) (q (ReplayFast.packedGroup 6 0x36941218d9d00be03e46cb819500560e9c2908db11c8e1f64365c1811b3115ee03e8d790d990afe8b682bd857e4c7407c8d970612090c6ce80fd01f600a4624857b0a4214d46d4857d057a367a2bec189032a00ac0cb82df00b205c421f86a71b56431c201856703d90af615e857d21cd15ee01582bf263a03e46cb81950312090c6ce80fb01fa008c00e80c50af61b2c3798309005222bc15e87931b3d22be02f8c490ace1924302857d115e367a2bdcc49074e36a421d8dad0af610fc6d5457b88d215ea365c2bf263a03e46cb81890486367402f807d01fa03ec0ca8c490cfe1b2c21d84391b5236ac29a93808d9700ac07d80fd057e03e46cb818900fa06541218d9d00be4c7433f8023003a031436586ab061200a46248dad2242368413485bf1d2e36a421f8dab0af614840b88d9f0afe0af22bdc5bd0af6439e32486049d2f312429a8e9707450afe00e802325d236cc15f870500560e9c6d481290486367429880f91b2e01f40ca818905321b32382c4430882439a2b4d3811b550afe15f862502510afe6d980f91b2e062418482431b3a017c07e80fb032a00ac0148c490c0a13cc15e8d9f032e0b7c15f81ed0a7315a422dc4031b550bb6015801d004610f422184011b5a36a422d839e857f01f40ca90c721e2110c22082ed1b510af61008efd03f5090e07c8d9700fa03f407d819518921c1414c82bf057a18146d281890a7236a4030925f25e213cc6d982431bda110c6cf931d21b61bc4895531d803a008c974c0c7018914e638280fb01fa312415f8605005214e40ec45418a72150430252df9b5a368e0728249a23e36620cacda31b6606542db8249046e497e01481d89b47092c6d28237049200a40eb8023047e092415e82ad025d1c1601481d6832b092411b802903ae09240ca8db3048a367c6f6824b064236921c9c1230e0a0e4a121c28701f20af496f4195849208dc00e80230052031492f82011b3e08e41218da11b4a420466d81d9032a366c6d1908ea4bf008c11b801d049200ac00b80291892497c974930583b24bc629b931ca5d300ac011801d002e497c12481010c9e4b7e77e904305f509266ce82471b4a092473f52d1824e36527d2c05d00be3e946ca476d887a110c2208dad1b5236ac044876ca59714c41ca4ebb9b4e36a419d843b00c202241d4914b259636cc6cc92d100c6038c840910f222609446ce8d9f1b4a14c40c28ebb20c94b4622283e4a597111412992ada1020f9292ec28701fa4c126f4c2531bd24202922c0e500ed08fe11b823f210236828b6c64f1b4939168508e44a29703646cc514387520f846d891431b4d44560d38200a1a7035c6cc50c3899a125a85dc21504f1068614c81d6803f06846cf8025003e09146d98fc1047245b46d04da3857a0ab46ca81391b45408e071824f1b62057c03380c4a017019c15d8605068e03f47f4847c9e7b09742de475b867e0e5234fd10f1b4106361ec818d20150e5e14f91150d5e1c2424d83968d0f0f646d645ab9b363b1c3ad41d1810e1d92006c52104aa367c1278da104ba36cc02e823721861d142d580098b8a36c2003c18b00ba0a7c003867d0d0a434400681d0800f001c004914a81df08dc12782511b3a36940cb829f03a21a1c0774267830606146ca82bd1b49065603f853f1b5201846d880c7017e02ec0ca8cdb01ca42046d68d991b4210ec2e88239040a408c1334195832a06b429f8da91b6214840638037077a01b40e586630cca19ac6d590d31e7a1a7c32d8da1047208140f481b704ca159c76385d1068636b420b84009e7b039c6d68f3d087610f46d4853f1b653cf66cc80c700fe3cf412190baa4570af4092921181f64ba279ec05b026619e46ca8181030a365c6d282bd1e79428e851806ca2db3664071911f8266336a85dc2452175439e6d593811b5142ee73f8da4829f098422280e921260f6c6ca8daf2176053c6d14e979b5a03941eb8d9919b605346d745a99fda16a421e8dac8b5308fc1d48fed1b5a172c22a8e970b51424e6cc83db026e36ba842c5271b61420603180e3018908f60c2823d0cf1419603f82430cf9073e85181cea00f0d248034f6f868e3dba811c183030236547e3c8051b2d3e9615e8d9c9e3b14a46d84ef9806e3afa77ac1991b36069488f4ef19b3e366c6d0822b040a266a0d2c1a50342367c0d680e31b4208ac1028ef107aa36c428d8ec713353bc6016839e9d7f03540364eb581b6174422a405980fe01623b4c0e50ed20ea452447699b62171412484430a623ad43b485aa9d6b14c4221870321a20e540078d4c9bd3057c6d846f79d6a367c0b886af0dee37a42d44eb585e236640c181611b2937a62b3856905db408c6d542e98b8a149c11d82e900fe01f40048d9f1b2e3f1c0e682f104ae080c35781fd0dee159c2d442e98476017c3bd90db1bd2099c0c881970e8a366c1018d9f0b520ba479d90450ace0bb491c4e978e8a1c82744c0fd25e535766d888a991520ed42e580db087635743674e7f8c9e36ca723c15f0b8617146d68da104a21db271ec5310676110c1cd4e1d8b2e2162061c0c31d2d386e09d8147029a387220dc41b1b01245e70d89170216243a70dc107021228b2709c473205d373626b842c9aa73e9473f4d319a623a242058dac9a6310342038daa86bf101c1af4d298c1234760cc81c28767) (ReplayFast.packedGroup 6 0x61407f8dad087a03ea07fc0e507b201da07dcdb10b8a09842d18dad0bbe1fdc3fa8d1e816b36c42e282610b46057c6cc825b26da075c6d685df04ce3e9421e87f71a3d00366d8815f047e366400680b5030a06046d28d971c8e1bda006cdb102be08fc0068da121a61714077805f1b62057c03180070d921b14868853b039a3bb46d581911b360d24024802e801b36c40af823f00c6038c88990811b3e09446d280fb053e00346ca40fb82e21aac37980070d520c446cb82db210d03be869826881db08ec21d83b50a523ad438f870321a208ba058cd9903023f1a02ec0492119016621d83ab2281003e276851c801b001c093400984a64482003c02b001236541218da9000e10fc21d8dab1b5a0ff46cc8457248a447a003cd99000e003c6d980ef263a00346ce82431b5200246ca805d032a005c0c181330cfa336c09b870301f5003e1218da9001a36742988007263a003c0048d95032a0af40764007801e00346ce82431b5200246ca8195016201646d98531000e369412882571b42367c6ae81711b5a1abc38490a71c7a0682058c00f001a36741218da90012365407580b12296434c6d68da1057e094c12681231b66367c34485311c890166007800d1b3a00246ca819501d6097c12c8da51b3e062c14f9118801f090c6d480091b2a126c6d7830d0012365415e800f01de03fc6d9400f801a36740ed8da5048636a478e800d1b3a003c6cb80091b2a01740ca802900b21dec6cf819305e23cec6cd903f040642546d041db848636a40048d95001a367414f81db1b6603bc78e8195001a1b346ce41db801a36741218da9032a14c436680ff848636a40068d9d0a62168c015807f01021fbc6cf8dab080616048e1400d81fe076c1278da121a600246ca825b1b4a062c00641db81fe09546cf807f032a093c6d090d30012365402e825b1b4a062c86d86f101d600a40ed818b02420c3a07fc1ed0012365407f8db305d2092207fc00f1b2e040407f802918924c12174c2431b5236c481188a91b4107b60048d95003a008c22d41a19b5640246d340ef805601fc0408d9f01de36aa07dcdaf22864232077c57f080503b632c937f0735003e076800f1b6600246ca802304a607b2076c0091b2a03ec6ce80ed053e03ba076cda101da03be6d2800f1cfd03b607690d3001236540c3807d00ba065407790db0de20c3a077c2431b5200246ca801d004614d2076d0d3001e36cc07d8d9d001236541218da90056097c12c8da51b3e0a7c076843f1b5616e4201400f81f636740048d95030e090c6d481950a62110c00780ef1b42434c0d0829f05d23692077c00f048636a407d8d9d0a6200246ca824d04a2367c6d280ef053e126c0d08daf061b452c26e8dac801f4c741218da9088603ec6ce8531001236540c3807d00ba065486d868321421c240d08d4d001e04841cd41a1848636a422180091b2a061c0ca807d01f6367429886cc81f700a40d080fb21a63c0c6d040fb83420c34014853904aa096c1278d9f1b4a368407d80ec8a73068492f430d848636a40048d95003a008c221843b1b6636b412e8da30189068601481a104b6075c15680091b2a4e546cc41a1834236c2076c0091b2a01f402e82df01da36620d0cda502a6090c6d480091b2a0074011830d04ba068429ac43b08b74b7c06241a18012090c0a9830d04ba4c742908d95030e01f46d4805d032a007401190db0d061bc438481a1018a4b7c1da8395067e36ac89583111b3e0b6c2bf8dec861b4c9c80785430bfe040a176c0ff02021502174c25104ae36846cf90d300b10afe0048d95003a008c03880e71b4a443c14f8d9c848700ac121839e857b060c6cc424380123654849824883db420412441a1805206820edc68501f70a640ed4009805603ec00483a71b51002612180091b6609746ce81ed04b2367c0cb81951e3a07320f6c243001236cc12e8d9d00be03e46cb825f1b4a09646cf82df032e094c6d090d3057a01f40ca802b0d4e4344863867d03da10fc2b3845a81f7090c0048db304ba367412c8d9f04a63684869825f1b4a03e46cb80fd01f6312429085350afa36a2004c24300123684126824f1b3e367415f86a705d214840b842e9857e1a9c12180091b42093c6ce824d1b3e065c6f18d4d1b510afe07c8d97048600246d082511b4a09346cf82df049e36740cb81950056431c0f685670a71002607e80fb005631240048d9d057e36a42a083a6857f03e46cb82430012367412d8da504aa367c16f82bd21a601f40ca82bf19b6016c221830d0cfd0afe12180bf0eed002686981950056005c0148009087a110c22087051b5a36a46d58521073e4da480383a91b4e336c6d885c502ea16ac335865b0eb209942b182032215002602f90d3057a03e46cb807d032a436c32d82bf1b4a3664004886a857f434c1748db0857b03e43658d96848736642bd8da9057a36ac15f8db30046007406280c700561e4c121876d05da36842b385a9073d090e07c8d9703021e4c15e8dab057e36cc011801d018a031c1218d9d00be01f40ca802b21b61d1466485ac8f270afc6d98243210a36722bdc2bf1b66008c00e80c5018e090c6ce80f91b2e065429884430af50af615f8db30046007406280c70486367407c8d97032a110415e8da90a6215ee6cc81810af50af615f8db30046007406280c7057a))) (q (q (ReplayFast.packedGroup 6 0x142628491570cb11a162db81730b16164c226468386da45ea33fc4b9096212dc5bf45258922149233dcf41232519e602a84912072046232cc27f0529170e1f992e30ad516ae2c88ec2801f163c007432f85fa0cba2d4c2810ee916060d8874b0da63724284457da0a603b22bdc1bf0386166487e4569a5862e241ac8bba8a6b0d7429a453b8c020a1c14287d122f514e627286150bdd14d613f8bfc8a4f0db427e44438aa245aa1ecc3d9088627ba292c05523a20e121a6c34d073d116e014802d24f2393c1c24455955e2a9c1ae8aa8888727ac1ec835713c10f6685a89ea876704343a6439b880610ba1ccc5b1234d01d606b82df00e90e5e0bd804d02f10e56029804f02f90de60f2927086930d74954433b83e6399486e91e08673164c8ec4311869a0e8a186c30d0a9e155c4f0430d93c6157450940c7818e3084186855f0ab2307a186cc21061a309a187c5f11bb90c3627f8c2116410bc601681f903fe09647eb42e98b32387215fce050a350af62cb8ff6853f16c432840f9a3ea36d418980f921be0b2a134c59904e61782133c35d0a0d0996275928884ab3eb47c082df1e2109262cf822b046a191417f90370865090e1a18402847f410c68d422f8f2e0bca102c2050212042c497420592da041c56440cb819637e46f382051be5081e4c4810715d907b622b901283b70bf419841b785064c4a07dd32d01f606dc71081471a1506de09d813119e506962fd8603058906863048f0c832f0c14198419580ce02d20c6c27f036234540f2871302d20a520c5c36b06f106162ce851c830717e42fd8e58829f12a48f2414982a6349a0a2c27d240d04f607080a682470c043058d8c81ff18042fc82c281f7051409e8151029103be06f804f0156400c87040ed860a0cca065c0cb1efa08247a940cb8416081c7a640c79f6e222c8568bb4816b06647b7400b80720f0475f4007800e049c6ca800b049102c611c80ca80b3093485d401f832600dc75f81b70d4619aa006c0372145002e00580ef1b41002e00580b50a4202c46d4800d1b6636c40af8063000e007c6d69089018a369c12e825904be0ebc07d8d9c803f002c0068db31b62057c03185d102460974062400b816a00346d980ed1b3a14f429b8db101c636840728dad0ba202c46d483b508763664624800b1b2a3ad4390865b10d648ac6d2400b81da36746d880e31b4203946d685d1016236a41da843b018e02d429080611b32018c00381831d6a1c7c390871b0e06196c1ca805910d6002c19f8da71b4a19e46d5804b003e37c2076c0b11b5203b46d840b5816236a46d880b51b3a03fc076c0e301ca36840768dac81ff36c405a800d1b66057c03180ff024640746d041239b3a36c40af8063018a36c40588da90a5200346d98d9904b2097c6cf8da502e240ac43540ff816236a46d880b51b3a14a40068db302be018c00380ef1b4217446d69089018a369c12c825f075e03ee6cf8da50f1e36bc1cb92d081df00346f48db2816b00346d98d9904ba4dec86f92cf217a099c6cf80191b36405403f80b11b5201846d880c701c603946d08dad0472081421d92da816336c40068db31bd2368405880e51b5a17446cc80ef0e42196c4358da5016a053c1d240ef816a36c40068db31bd2368405880e51b5a174486980ef074d02d66d8800d1b6637a46d080b101ca36b42e890d302be018c00385210a7e367411d80b50d921b3c8688723039a06440c98d9b009200bc077c3410692369c6d583bf08a102d60068db31bd236846d8853f1b3a08ec05880e51b5a174407740b1801a36cc6f48da11b62057c6cc8063018a08dc12e825904be36746cf8da5032e02c429081cd21a21b2433d886b1b3617443438a48816336640068db304be36940c282591b3e01fc6f48da11b6209746ce805f046e434c0588dad0ba221ac3628679087215a2006cdb102be018c003800d0a42149c2928d9d1b52437c6cf80b11b5a452c21e85c301f6366c0248199217a00bc05f833906820d2405a8da71b560ea438640fb9b6200342928da90a4e367429080fb017e06940ec40fb9b62003429085251b5202c46d685c3087a452c2938d9d21be367c122815f016a0ea422a87210cb6443c6d080cb840a099205acc9700e502c6072818c801b00340588dad21121e3c6d780b501f6032c6cd40fb816236b40068da9088636c48448da7075e0cec1ca8707214202d46ce80e500c61da46d0911302e2367a05ac0b50fde00346d484431b6202c46d690891b4e0ebc19d83950e120394030815f1b32437c6cf824501f6099c34190d30d3d03ee86f8d9f2346467c6d0822b1b3608144ce40b5801a36a42218db1016236b48448da7075e0cec1ca870300c2168c0af8d9900c6001c2a380b50092066401784f50a863cdc3128d95211e4e2484881831b42367c6d290d320c902d62d1800d0a8e02c46d6908901ca018c941936b1b6202c46d690891d8e03940af910f1de102c60068da91b6222a46d087eb016236bc0068da91b6222a46d083b50b86452c1f08da700b21c0c38f8ebb016902c607d87ef001a36a46d883b50b86452c221806102be0ecc38f87230e060e6424d8d95016208fc34140fb801a36a46d888a91b42038c2d1815f221e151a05ac4511b5500366d8815f001a367405a8da101c6443a05ac00d1b3a3bd46cc80b51b4a) (ReplayFast.packedGroup 6 0x1a41f2835521fe1f8430886c3116618bc3c1874b0e4e1d7c81d88bd116a45e445c8e770b2a227c2ec85a30b621e9c45f44bf857a02aa0a2c4bf028a0074009811922cd051625f802105ae1724441887d108a051441044bf897e1f526d4c61d043512fe25f906e9b4f0c6c1654da5895640ea684c59d1a11368e8f582909b4316944db48b3896e12c44594d9f820a12626cec4a920751e76272854f0a0d1b0e266879c831b1d243a986e30d861b6c0c6481988e620626c2c9e91432154c50f47f38fe636446c28fde914b18042fe86030a924a7c80747f3914a1fcc6c3436d86da3aba6cdc4d50931366627881990a31365e76e84d70c8610da0b3cd9702d2059c7284d97800e05946f04c2da48630947058c2c9b2b17d42fb81029b1b37fc0b58f289af302ec03947359af21cd48628a169af3289485b89e89abb023c0034d1d870a0e042cd8ef68eb72adc380c653156919f6343810d10d514f601d805c845f06dc1179086893737543a787890909125625d8393899a126215dcfe9092d0a1e2cc911c843b194c5a5403b8092405405f90bd007606640e184eb271902d62cf81ec80774e1c0249015017e42f4312803b02be018c0cc821d07aa02d41438d1d058a193c8bf4287a24a0f8484490af269108761438d5c830f061c1c940b580924e1c3128d290332018c15d80b501fa365206dc303066500ee1f090891b1a00ec7468fe302863d0a01dc0490332070c24a825d0ece066496785370a4214f48928d7907520f541f08d8d0936366c21d80491a52018c1b6867d010e365c8058e2d1dca3b0474e875b01b61c04337803b1b7a087406e403b807605a47c8467d8cfa012405d90148cfb0d8c24a825d0ece06649678537224a35e41ea83e11b1a126c6cd80491a52018c3e88e89259e14dc290843b00c20ea47728ec11d72365c040875b01b608e474e87030cfa06243278ece892b01240cc9387092a36626bcc68f06da35e26cdcfe11d0e050c79c4d99a70a076224dc49b1b1a0f8472a81311e89365e1b180850fa20404979449b9b1a0f8409581371d1d12563128d8d07c20f54024917f0936150c89386410b3e17fc27a8495070d36369c38d8d01ee0a1c0cc8049202a02fc85e8d959eaa070a6c6c049202a01240cc8063017635763e881c2893735746bc439389360e4a6bcc0491a3935768bf83d51095356e1818336891f123c80d4d4d89d2169481744fb8c860c8479592cd0ca107c62c984fb03e2161269dc06d075a00d4003422f845e0bea692d0f70c5d348e305914c9a3f0c5c68dc2fd05e53436167904a961f2c3c25584b716392c3e58784b1162933ce72b800682c305840bb4cdb862e03b2664c4cf08ba178421980df1841325e1ae91e704cd31262fe86010a8930862198ee708592ff623981550b852eee2a984e506152ace19293428a9b0d342a6480d901a17fc73846358c6612945598634965f19143218dea9643042c5504af19ea243620b9c5b702e52bae1b6800e95cf020c1154ae38046044a56dc1e11a192b4e1c4928e959741a49d14a87950e24cc0868af0800705a40014ac7a072327a55dc10702122a62559c2cd1543400483c4a499a4a28d60848107159527ae72a93531d5524b613f87b4915f1804143928e8f1f1e3c21b48a996a2251c0868aa291171224898865890d744c414a48378c0217f430181a71bda0e342a24835a4c6415a342c4f30d0903e614380f88fe70ed43f9465d85fe19720acc4ff02b1067e27f819e8eef1ddc37040038312000a34fc4cd0d3d20ce1e68ef8862317cc188430f899e0c3a10bc21724d1208e29f8f3c8fef134c96a44538b2e114a3cfc4f30f3d1ae613986b8875b00cc1d647f58b1a4d8a3a2c5990e891dae2c7876a889f163422747d98956208a3cbd03924e91e4e19193368f230c0c995477b8c3a15123bbd0ff0f211db68cb91868ed3034c0e54765826234ea3a2c30326011c8e33f8d5a8e430bf492a471f8abe476a04dc09b1e7d0d2e1a0834b092d1c362c187650b111c26029907c8e0f087c0774705899e1382188c5f90c020c4237bc4cf0b36115c1b6842c83bb096c0ee46a389ca154425486a28de7166468446f185fa4d2a367d08725411b360ec90cb09e21462365c2770d93165469146c58b66469a2bdc59904e615ec98046af8c3a456c7848ef704ba1d9a351c6a320751aae0e981aa8d530a0483b469f897a1252339c4d1060a3c940cb449f89a2138224ec47120f2131c1fbc10507ed10562cf8e00881f12c459742378c163c82046c6a9106e20d4046826d08d21a7c756408d906e1aa441a877d046e117455d86af158e118c55983570d5613742348445093a2bac2df8833146a169c56d8ad308e635ec308872b0e4a19cc38a90630e620e3c20a840f098e127c573808d030e4d043ec837f1fb51abe35586a908ba2aec26e84db0d3e182c357892d0d8a28d48cc808f1e420bf456d892d154205740aa8dd08d8b182c81246af8c161a7c35484db208d1aae35484631566127457584ad15a51aa634f8835106e414c2f046a39e161caa24ec69f106a20dc99f8ad320de12f4563846f09822acc26e84a515ce12743998727250e2aec351922d20522b8a351c4d909ba1a7c41a88370bc2169c06f8dea8d3f190c41a883720a60ccc18e864f0efa177a344d0530c9e0cd2343c10d0911)) (q (ReplayFast.packedGroup 6 0x294c2dc8577205a07e43238019060a2aa405785791299046e12281a308da046c1ae87cd06721fb48378b9b094a45843ce47cd823609145cf83390fd9046e0d18245069e18d42fa8339023616b683990450ad300a4955411b8b7215dc0fc80190052046a226cb3b0b5a2cd2122c2e104890fbe3fd8b40861b2cd42548b3685c334043cf82dda0621a12122c7e3048a355a123c155011e05ba122c1a3018e17fc236837f048a19043ea835d1e2a0d3c123858305ba193c7e142458346031c122846d06fe1f541ae8f1505c22ed45d682dd0c1e13947e18d6706360a0458342e18a5e3c543ce86530ea22e843968155090e200c4ad810502f1091659d87cd1669068e122864105c20c3427981732062068a186c2e10c360c345b98b3316de0fbc553430d93b60b84226835d061a15a45cf430d889a0d74186882117350c36186824505c211342d6835d06fe41bc78a84a502aa35ec395874f0f3a13444aa47e189b241ba2d6c35d16722d0459e92bd0f3911361708b3b06a32e6430d85ac85c3091431e864105c2188427985b702e619448188d0685c31f8c1228d57018e0dfc3ea835d1e2a091c5cf8b4102aa13444ac42478fba0d7478a87cd02aa194c268895a848b09141f69031048e181c30d83fd06a2181413d81a305c22dcc5998b7b16de2dd45bb84710a9e139419c8a51089a15d48d38af90d9f417c262444d8c8e0c14553894b0362043428441a38c0e186c30285b723ba068c83942e187fa0d4400d802d0c36181c2268b81166a0ce41708a531706191c182894d015e2aa40e28579811e0554749444d87da11345cc8b9f17364bb43ce87510e2e104c045833914ae023c3568950889b0fb4298844c8ad32eb483784a51af61cac3a786cf22f114c61ae847120de1294833444d87fa0d4400d802b0c36181c19c811b05c315d48d3884c82372964323830512a6453c08d80af1ab9091e3f182452062340412290310fc2355c12380c706fe11c42268b41176a2eb45d385690c1e139478a8f8705c2359a226c471048e031c1bf87d506ba3c547e68f870f9a0b840aa844d0a5f194c5d7444d997a13946b388030a5e191c2ba8fdc848f15fc2bc8d57048e2ed45d68ba70ad21a8c5ca4247818e0dfc3ea835d197a3c547e68fdd048e11347bb8531167a05544018646848f0d7465e9024848b091c4278245067218d45b98b3316f62dbc5288b7516ee153c27287e708aa06c408585088c6b213c19c863517322e045cf8b9b25da20863ce87510e5a36945c64635909e18d43f68b3517122e1452984e516fe11cc30a8aa904fe06c43e747ed86ba279c3f3d06f094a35ec395874f0f3a2cf452d8ab10362042c44546358c362cec5c185ad955e0fbe085863487472abc252921e848b091c3f1884f06fe1f8406387d51aae159c238835d1f0e3c547e983ef0f9a0b7c1708fc30c9e162c7ee84e309f209146b383a31f9a14bc2d68dc68f9b0d745a18b3d0d462cda123c7cd048e181c30d9073034e16e419c81f8848f1f8c3e687e70fc20fc4063837f048e1f540b187ed166a294c0aa808f1e2a3c5c6e9840723323c623f6c47106ba3f0c78a81550ff60b721f8c621231d091e1bf80c70faa355c226856708e20d747e18f151fa63ddc1f783f1048e0b7440187ed0aee3f741d28fcd0a624b2c2d6d2250b590b765a08bb5175a0b743078d6e9007194c182895a8ff7194c5a147f18ca625623f6ccbd0c8d1f9e3f183030b260dfc93085f30b0616dc0638ccf197a102c2038c571ae233423e6c2570f9a18ec2c9864d03c51f8e5be865316f51f865cf87dd8ca62e823ebc65317111f565d48653174d1f3612b87cd0c9e06a23e6d0250be6193c2c147bda0e615dc17b42ef97160bbc5d447a9924606c44a945d78026175a3d3cd4117151e662db8d5486470c8c3b6c5b90ca11cde27c83fc8d9f0c344f345338b1a4d9225fc10d12950ba62cd9012828b165c809413583a61cda08ec2d5136502f69088126815313a429940699a32052c7554067827204d469e406584fe110a031c5971a4500861828336803b0b6492d401380260b3478390710ff60b4c3e64013817a00740098021028a1fec32986cf11062264308882100c612c425f806710fa1334032876d022616642c685951006224c44482e90362067c0a9930910b5019e0109379209621147c9885a80cb008405e806900ce0074009860b00ca1ea405483030f320bf419380a710b6050408e86e115e214a444740a98042182c03287a9017a004c11b82bd0b3221e40548d5d1005019605e801300c912fe05e8013020a042c083887d23e2182c032c3052636338425f40638d9e05143fd802111060084783884510420194031801d00260484685916724b6226c089885b032e0c2487446cf8f4e05143fd86531076234436784b10976133430585e500ca018c00e801326061384754811308ae23741828473201a1d5c42a831b1f2603b48438f330df91d5e090827d24751b3e0a287fb0f4e194c468801d0eae0c1426887bd10aa3e4c36747bd8f4e05143fd865311a2230c9bc883a8eaf230c25487bd11ba11bc3ab81150e4a21548318f93098e055443847a7828a1fec3f086c311661f543f190ff0fda118c031806907ca0d542a887dd0fce40ec73b85950e561f5c2ec87630b4616c43d387f08fab05143fd846300c6) (ReplayFast.packedGroup 6 0x4c224477d80261df23e7c0131f811f3600991208f4f004c829479d8026407a062c01301891dee0098fec805f004c017477980263fa23a3c5990eed1d0e88d89e48deb20141624415882a16ac0ac452f8e5a1ee220cd21b0ef10b96372935b02f1046e009811b05ca165c20c86ed22e238ac99f89cf0dea2e045c1894d15f62e142978d448deb273c20c9171137e26a468689dc8ddb0c1495946cf88e2042c351c86b243d1a1608682d1154115f627181e10fe9106608d82e5099e117426184e0861b1eb4009859708ba414c2be864f0bb9095e009910504e6165c2d882570bba4094230841926620c342c1463588ba09a212bc0131b8216c42cb85f10be609cc14f87f50bba095c88145ad899e1174270456f89e64ca21cbc45d0b2e16c42ec42e582360e5c2d68b3517062aa45c0850314a606c413f861b16fe11cc2b7894d02aa041c14a86d10db61b8c29c8d1505ca2e145c385f586120fc22b7c1b104fe0c1493585c1170e07948ff86bd0dce45a435282610add140e30385028b830c1426b93748b5b0e5c83889cf059a26a482589dc8af3027c84380f32635140e1818ff8889b16440b990971a010fbe84b932887471d3c6ea43979aae1cd408d87d507de0e8c5d08bb508e22adc13f839714c206c42d685790a0611322d6c60d0c422ebc27287ce889b194419882cd089915e62388579161206c418485ad12b61e9c0aa865920f64e8a2d6c013063a0c245658153089115e60d8827f0636469c22682cd0662140e182895b0f4e14060aa8500889b06c495788f5176616dc5d7439786063fe455b8ba1072e256c3d3815502ba045c62d43a38faa0fbc3298b9f156a11c41d18b07063611341988303060a297c4ac81b102aa0434280c4c71bfa1962226c2cd096e2c821d1c4710c260b441d185010c5e112e69287830a063b121d1c4a917290e5e05288c88347167c0528232823727640d1811b0af20e5c5c08b3517062e1c8b88afb0a5e004c1f98881089611321cbc1a3023615e41d189df072e27921d1cb9916762e9423883f3098a1cf439483a309d2112c81791a916010e8e5d183a32165112e274844a8af3186c30385b10b1a370414f831d06a206a4009877d239506a612b81a9069e475a226cb85267e166452984c51b7644fa225c2810d9d0d4637a87370fe9068e08d81a316e62df45998b6f16ea11c422683510b661b8413a91a706122de457c84e70c261d1c373935105c629421a8c44d08e22dd45be8b7709ca1544307835116f2195c22587810b46469c57c8b71095218bc1688aa6889b09fc553444b8e8e195c3b08749256237540f081e5035a1ae4528435196fa2ddc3078b7509ca11c42d8858d07322be414088e91cd2252c1f683050b0617cc84e427580261b842d986210b1a13cc227844b20620d3c1fe8f7923864ca4683801b04ea34a431f909b0bb90ce629982450bb1068e08d837f0346278422686210b661b848d3831d06a20ffc4ef85b3234e0ce45c38b8b15f60fcc27382810c2614bc73443398b6611c42bc8bb307e6131439f93510ec60ce22bcc47106ba1b8418e85b3234e4d440fe89e507e6139c2628f850e7a079451d85238502184c3a3435189e6113c818835107f911364f0844d17022e849768b9b0d462e32226c9e1089a148c5c38b8b170a15443078579234e2bec140852f09ce0fcc3a387730ec21d3c2b8913f1e46078452981ad0d7115e65c384e70b4614bc817452388e215e45d98baf09ce19dc2d685a30a46469c9a88b0914c20a04730913e8b5b139c81745798aee19dc1ae8bab0d462e4a226c9db07320d74238844d175e2c2427282810c2e36146b3444d873216342d8844d0aef15444f1444d88e20d742268b030502184c6b384e30b060fb45c8814f0e4a14c68318fe4889b0d74272860f0d46359c1408afc86a300b49114339a27e2982038c0130b1a16c42ec85331b82160c038830d8bf20a7a122c01300e2079a0d1c11b16762cd459c8b4306ba11c40d18b3f07e60c3483341a3966a11c41868d7b0e4a418c59b86a3167a4b4c227411b93b2277c19c811b048a273c0d184e7072e22041a8894d02aa1134297c47316fd11362e18ff50b461d0c83991a70dda0c249d18afa872f0fcc29841a38672046c12289cf112e2e1c910847103460d444ab81092522121a1a8c0130c360c1493585a1265e45ba0d1c8970c0e054c0aa81a312ad0ce608d8245139e2e645c18ba5067249ec39e8729171e46bc5574339911a181c0a9815512a6068e182926b03461682122c7e31aae046c3ea8245173e2ec439a8676848b1f74009811b06fe1f541ae824502be30b41f983ff0b9a173c2e08fd11f3200247ea424586ba09141f988ab1026171c40f42458ca62eca0d1c01309a240948df83970dfa4cc47998332823727644ed811b0346091419c835d06a22e7c5cd879d0ea21cb483784a523ca2e321a8c33906ba046c0d1815308e241bc25292ee8673068c1a8811b034609142268b32848b186c30384f3213e3dc430241a38236068c2db84f30c42427c8438f71005618141fe863b0b05068e3f18d570236031c0a987d5048a0d745cf8bad034645e2122c52f06ba054c3ce87dd03471d248318471098d046e0d185ff048a0d3c08d85b70d0a1dea08dc9d9048a1f84122844d03460d3c2fa863502362e045c183390b5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbe30584cd0d420fbc556828103620b442218b9a87df16342d8862109e60fbc22743518c1613343508a56811b0b7c046811b0c16034426686a113c20d441cc85390f561eb4403888510f60c3444b4539a34e16d418d87e70f4e13ee3be937c86a3278404682df0236182c06884cd0d4233bc29c878109f615f40aa835108e62aac5c981b105a24c221a8c155050223741a889b7175606c416884428afb248c4a787a912ae11cc3e544fb85be03444f0811b011a133430586a10a721e041408cef09f605542be8473155606c416884430eba43322bec1550502034446e82d305021ef40d887c70afa41323dec7bd108e2ac227dc0d10b1a16c4491894f0f520b4423987c70886138c27d89548f0333bc544893515fa09fc0d8847311ba2c0c27291628a7333bc514891314aa28ec13f847305a2237452d84e50aa214e490784a50f010d4627381e506a1211e272855123111e063c0862e8bdf079481a430d82aa11cc2f742df96722a5408d8b3710ba182c06884cd0d42278423982df0c860c344a991a70a4716d43d3877d0bc10c3652281b10b620e64577827d05a21f1c22184e309f62cf216fc85d0d423c4c4a68952811b046c30580d1099a1a844f0830d060a3c4c4a88953011a09fc16f8a57171a2bfc0d882d52426110c3688b9b0dba211a16fc27f19de0b7c0d8852305a2484c22186d70da21d8c36e89b309ce44fc3e3847316e126ce5c98bab108f211c83b452395fa2be458284731fde44fa16fc27f19de29545288a5d14760b5423984e707e61c3c2d490350e7a1b7c26582df20ed02365558a29154e2ab40468a8908e644fc27385230ec1254e59b8a4516722a5459f8aef08e606c43e54951860a45144a6c31b0fcd252e305935691eb0fcc239815523aa132a46ec1550dc20c2483545398c2209fc27285510a711d764238b908bdf4b8c89f43519c9217ba0d4c29f03520d420f5c1eb0d51034608d80d10de312f483740d181a2046c305875d176a25645ca84b10eb60b5408385d7160e1bc42398b9e8baf25640838b950bae2d045cf88d1a1b2232623987d582aa4b1a3aec65313d1175e8d3831b0c460bf48f98283111e20147f592f1059515d60aa8ba089f705cc31083ee88ab16f432842178e921d7495840d1842e41bc068811b042e336c92d84d508aa138422f885a88ab034410b8cdb062e23cc22a4217823612f410b448d862e23cc422421781a2046c26a860b042e10543ea43538c4613ea10bc0d1062e23cc182811b09aa182c32388c90b42085c92d817f021e0444248848d0bae4d6418b88f30ca218142db8575074a0d4a10bc21719b52326068830502361354305864724b6336c10c8f2b05b122e613f92ae81a30344837811b097a034243cc0e91075034608d80d110f2043c45c48c3863601ac41d48bf8ca222f6129833291730c1426a860b0c8e227c45ad145013e031441d932f26b2065a43cc30509aa182c43c86469167421c0be4879860a135498d81790856427c24b485981da0cdc0f1c31b05b10346182811b09aa182c323887903c603440878858915f2d0c19190cc90b3193484388a10d5a037c42c489fa10e1ab20f1c30509aa182c32385a101a2043c08881e3210e12343568eff09c1078e8a285d7060a191c99781e30c0a22bc1468f710636227a457d1450bae3e7c7b8864f113f1ab479988a081a30c14068489b8666226618e87ec90f30c1408d84d50c16191c43c9145063621144504879860a13543058647119208943f8c2d900411ef655b84b115551d5e5d484b1171d14e629c8d670db60d546cf90d88de318643ab46bb8b6e3ffa191c323156d068e18381a28b831524925828d069915362ff86030a99034626a860b0c8e034498b8178864706c453040d189aa125c0688179085601449cc90868237046c17e831711e61f9c4ed811b062e0c8c839861b0c0e23cc17e85c10f2603141998845097e1bc43de906f09b244ca2e0c11b062e0c8c479925b05ae0b34839861b0c0e0bf493584d1265e228443c80c5111a037c252931b0dfa04148e880f3073e11f435d827b114a16f42e089a905221b4436c90630e5a127424492ed17310c8e4ed811b0646226418b86e10fe2223c16c4899862e23cc3d3832e912709bc062488f8c4647d407c815a8fe30c5c47982fd066609bc447446b8ca62c1a191c72306451156268888d09c202fc23543238faa046c19184550e6a130c08b87f102123a3a25fcfeb02b60a2c35d4455899e105439a84c319a90c8e3ea811b0e6a0c8c1bf84c3022e3f64747835d097e1152191c31711e6065c4498cda842f085c06f8d1f04f217f4191489389a2130c16c84e10012469a447c4c3111b1f3424f47f18fe2256a445c0df01590aee2cc826d0bc1004e00982ba83a3004c0e8488980264cca384c0130e111c36009870c9107004c5694881802622ba339c0130ce51a260098688857f004c15f453b802614ea22dc01308b50026009800890fb004c80e4879802635ca438c01325e521ae0098e0490b7004c9d0485580264d0234dc0130d352136009926c908b004c9a7483b80264cc2410c0132675169e00985a686a7004c1a9481f802637c2409c01320c1200e00992e48ff7004c96c47ed802645ba3f3c01325891f8e00992e08fc3004c72747d180261f423eec0131ef109b6009826c8893) (ReplayFast.packedGroup 6 0x57c99285172496074c1b4419d848a131c31185951e82067452c815f10aa049c18d829a848b131c07788dd14b61654122815f0a452a563d385e0836f20140db82ca94bb0c1c0d04a518c22183c568452786ce3aba1cad0df15290696311852681df0c6c0d28623098e18240af839501de256c7a0908b037a11f481048078c461f92077c0ef14b6006c02b8049119e0e9c26e83e4872b0694263860902be13ac1ca880712b7211406d48079e82422c23e8870872b03bc0d284c7037613ac02b85170c8619043118017156619442db801903f608bc1ca91f31d5e182400d847d0c0a09ec0af81ad14ba0b3415483332496098440384a512b6194c55b8add15920814413495b8ca60a3c36b86d90d7e1cb44ad8bf116a245a4535495b840a412424146c98c4616747a0908b037a1fec0e987e488cf013c029817e834b0c6c07781a514b6131c8cd86230c12057c247837506c61fec233850f0a4f02f41cd4467898e03bc0d28a5b091e0dd40af851910d60d8c3fd83552336149c5548623234e03e422a825d04a60b0c16689fb1562042c0768ab50e5e119c36d8ce6891f466c311851f0c860c9645f8454834b0c6c263860909d6057c192826525060d8c438846d06aa3bdc2cd86430c82466c077847d091e040407e817923e606941668807094a119e23389b7135a1204392865320c62b5455e866915b9119e2338653040a2f944b687cb16a1119e240810b0e5e194c36d90d913a90c9626392831dee166c2758811233603bc93292790d920c94233479789d63c241a0924a8d93131c77b859b250649e4077926509d620448cd934308cf07ec07784c709d620448cd8ef70c863cac4c8859b2506189c26187230f2e399c08589fd0ac2276a1d0c15f10aa188c30492a314b20a6c1d088ed08ce4ab436444219e8211f21d0c6090c46144c0af853b0c0a296442a829b01fa049a14dd0bd059503be263815f14a2131c077829a848b057c2ec82450bb503be52c833902be21542ca86230c120c6c0778ea5204228ec21083a11b12422a210c6010fca36247a040ef82be03bc02b836708421fec4ad8f410fc903be2ca860922f613bc077429b898e057c14d8a5194b21b2c062495394a226a214dc4c702be49fc2ca867514b20ce406284690bc2037c14d90192072049c52c815f0c46031423484c70b2a176442a84f1147618048c0439b8c461154328825d05950afe0878111057d0aee3118da681df057c4a982bb0bc203bc1cd4a59864a16d40f3436986d229624bfc4eb2506145c4bf870895f30ddc7574aef85aa042c25b874c95a713448234ab7957a26dc1f98adc956b35ec6d28a0093232ad42b0899113ca07944e74ab5a17226824fdc9fb0aaa27f2558caaf0aaa244a557c9fd0952281a556c561096627f2554c9b50aaa26e23d4c51b0a3e17fc3d448838b3a220a553c0bf05552a560ec824f04592976321833081cf093c073827894b7296c313917d13cd296e2b08559143900ee01d851a91bb13ac312815f25060df41b4924d11b91c26304815f0a2e19043844a5989d60df446e4a5582820ef41da8cdf19f5294e1de83b519f529462ac89b4948b057c3e8886b0a2d28ee0ec92cf247d28a61ea853d1e110e862ca917b074214624d9d1ef0461255e300895692cf017494d851e92b716546cc92cf26a206f24abc19d0a31254e23080c4884309a4181842122bd0bee3118f2b20860bea4a8c4e9205d1c7e43d85970e3e33224a7c4b1096e2f62489c4b709622f6a38fc5a312cd0ce60af858d0b620ce2344c4e71c250aee0af82ba898f0c6c26340ab802e02aa263c4c7122615dc231815f234e1a243f3832d26f915de38f85770e3e27824a6c999136115ee181857a926b0a0c189823e92271b14263423fa3ea36d48da823e91d30c9423348dd8c161de4438404786e60fac0238498807700ec1f2446788ce03122a0c39d08fa1502457c3250189228632185da913b18ec2f048978b2e33220d4c22d035208c2443cb8f09522e0a442c5970afa037c6dc487b8b2e41b242ec6410bb51c263848496908f12dc2588ac0898f189c05980910ab6057c3138735098e27f426684bb100f2acc3eac77b09c1131e048855b140e189c23787d513aa47d40a98f27235e1c9483184c7141d1f56048855b140e189c793827f05aa481a3e5c7d521b10bee14183210596201409382fb00523c020edc31303b51f1e40282ca8f7b074c98c47ab8b76031204dc09b0ff51a8e237810d0d451ea632084928f03037c010475d96060b44558467388e24b2486c457d8b2e4432172c281024241dc87486df020a0b922bad1450ce514e64e7899113be27744f288ff13b20a041f7c1e511e906a602781c2834f069c0ff411ba36a0b2a068c5b10b1a06a2046c11b0de2034408d83ef01190c8e13b9074811b02345a18ba9113a034408d8539172e2c24191895b0aea15f45d086e1175e139430c847311d115f655b860b099a1a8418482cf115d0c8e0468b4301a2227429c8b090502046c5cb86190c1613343508ba9060a2e847898ab7064611cc1678bb321ae139c8a4408d811a034408d83ef862e23cc17e860b099a191c3d388a086a3166411b42df8e7a3fd2046c9e101a20b7c0468351110e14e21a8c11b01a20d4457f83ef155a0a040d882d1051e110c36886e317361b8418493231739)) (q (ReplayFast.packedGroup 6 0x3c40af867b13f518ae29787010c5646643ad890b0dde043436c872d0f7229cc5df808f07411d6e297853a8e9b03bc593855116551d0e08687b88e030c0c38086090b3a4032380c0f10a5e189c0af87008e1312c456a4701816619ee232883b26861dea2ddc4cd02be1dec2dd934304b619ec2a385ff26d2206a364c4bb119e11e440d46b984fa2bd2342c37124fd19f630185fd000a312233dc5471bbe15149b48bde86e70dcc02984988cc3184c3078b248bdf0c0c2cc89b30d710a1e13982868b8317dc452455989d23a7a29cc28121c514be07880ef0c4e0b640af852f0c861f8a297c46302be2a52247c64f0fcd0676307819c854711c415142e985aa0b4c4d2419f850217ba0cec6110c262c62078c0f114b606742ac819e833b067c305819d0b320b920cec48f05d206742ca819f099a14bc30588db0a710676297819c85d3067c29782e9011914be078895301e2296c0cf852f0ab33a6c247452f81de189c97f80f1033e123c29782e90b2a09f426685590c1603c450d899d121227c446d89d3140a079447a8a0c8a5f156407789c685d3165422e83770afa404c870927e833f03c452d819f0a5e03c42e082e924ed1706078895285d30ba42e0819d04fa0b4430788ff13ca1bbc27486d10cae11bc4ee45c185d203c40778b030eba255437786d90e5a18a4086907917350ba607882e914b51586086913485d3067c07882e90a5f0c1c268915f091f03c42bb42e992a649dc2ac80ef138e09f416884b30ab22424297848e833f18a4078895301e2296c2b082e90b820c04268819f22be27822e0c0f124ee03bc07882e90ac217042a8819d13c2182416882fd057a23fc4ec86ef13be1d0c36884710cc11706581875d170a255408686ef0db21cb43dc907917f1158631480f112a603c452d82e901e21584268830122be15da2b0c56101e249da2b0c55905d203c407789c705a209f4297c5590aee24243048595021a44d41ab88db099e27c2174c62901e2296c2bb852301e2254c297819d04fa0b442bb8a5b24ee057c47f810d0dde44d436c83550e5a49fc8bd90791e8219ec435804f000e0ba44ec808f14ad0ba622e82e88a5f03c44a9927714b615dc0778559138e123c484852389a23a0a247c9d309661a14506419d81de26fa078c19d091e03bc27580f10712057c72187790b3a4c9430586210c0a0e7c452446b8c160b962669024833b0674077852301e211ac26a862b0ca6189c3ad801d172a2c1c182862716820b9418485d688d703c40ce8523011a131c305846b0ca62ec45bd89590a222e544c88b41173e0a0447a446b833a03bc235852382be2154247c08d033b067407884cd0c1645cc24742a18b3e348a0cec19d01de0726313801c833b067493280ef01e20674291852f0c16133418292f50ac218ac27585e50c4e09f431085c10392175c18482a10dbe1b4c14881051e960e7c75845d785b2065a2b0c561033a14ee07789ca8a5f0674291856101de272c51089f3132227544858281140e23d45074523833a15842af80f1098e285a288c2fd0c420c5c39084bf0ca1131e2758af8891f06742b0855f142d0ece67288951aee0efc6c14341a5ce35a41de8fb084230fcc0f2808f1bdd06760af85b30dc20c743d3877d0bbd03c607884eb033a0844932834113b603c4275819d042249941a0859d0c1203bc3148ed107650d062b08aad13fa20440d6859d0a2e0d5407789cb04fa19f448586091da108460ce82110fae08440ce856113f90ce6304859b1fed08463148339033a1c04329848f060a067419c862101e21824077815f17622c1c52f82d10682134482381ad08ce4cbc9068c7b0dae1b4435f86e304222d0418b908b109908460f28d150422022e0a9808b0d59123e0ce833901de189c3ad83b38ca62c1c4ac82d1021a1bbc36c872d20f22e7a19cc19d24ca0ce41828621033a03c4275860901de18ac1a081ad09a2119c323859b07660d5c3a6810526363ccc076833719b642bc2e043b38ac227ca1a0c6210c124a0c77b859b07660d0445283468767347499c83a780a24c6a19cc19d067249921d0c205022e001a19cc0ef01e206742b0862b09d60ce40d683a1241a1b6439683a715de0d5c4f943a79d5e0d541d98d7b12f90e8649f83b306aa0d5c7578b0a86734a0c77b83550b362b1c3dd833904fa44d4086890a8673290449f833916150e2e24f90f926350ce6047810d000d0676078815f10a903c6078819c85774cf4086852f0db103c60af87770b2e18ec04682bb0abe03bc07889f90c261b8431085b3268e096c50183d9000a0e2c3e042bb8abe091625684b317b106960af8746833b189c39a40f1938a03be263862301de03c42c783390ed60dc414d8a5a81e303bc26380f1033a1674470419d898e03bc07882bb063609140ce83710c4618247a0908b11c214440d286030e110aee26380ef01e20c6c891824502be1b240298ebc848b06741b892830636123a0cec37102be165442a853b24fe4c941d392a511d20e82078c0ef0c46131c304815f048a06742ce838903764c9414d87fb005e1de452d86051476144c15d80f12185067618d84c70c4603bc0ce8a5b0536190c19882cd048a145432084eb2116492c877849909ba3d044bf86030c120d348218f2b210e074c0de804f1166499402e86530bae2954485429b89d6) (ReplayFast.packedGroup 6 0x18bc57887831d0a26f25bec9a9131626d447d89af1356023c1c78dfa96f7194c5b9cb4113ce272c4dc890b0972041c5b94b79a2a60a448c18b1296eb2b2483c8adc96e709f4168829120fe121255bc73b15ba2b5455b8fe496e3194c5b7c4b909622e525afc64504690b9e69382e705022a4208dc11b1df92a9e3c88aa704012d3e86f928a9687193c3604b41a336011a4d9c58d13652cfe2c685af23f12cf6311845496770ecc1f2808c9673421c0bc47d3810e2cd23cdc79b0fa52cd60af808316691e3e759878e966f2d341f98b5e835706ac30241f983f207fa59ac0cb26dd2cce011802708f906ae0d58778964b165488e484f869e213a590c5b726cd1e3e3228643214a1e3a118d0a5224a08c258dd19909c1086610c80ec963324344fa808f134513f65e58c1307e6309201ec79f0079085e10b8dd486cf0d9c27e4b0ba04233e2584c5b9018915e6224857901890c36027830c96070d040464965863a4d0a037c3ed00dd258e581896308e62592461c4bb1185284e27384e914252c1e3298783155e1212582c65313f92c0e238846f12e12c063298be895ff29d40478bc095f716c48fc485d8b4e1e9c42e487990f20cca577c76b008d1a3e347876a95a3200c80c4a55a452121a177ca5505dd2ad62c485830b7240b20c7c623024e0b120abd19d068601ba003c18f02ae001a54ad109226d01c603880d1152a17e43fa476d9ffe071c328426788e2099a0fcc1f9208a1db239bc5f91569161e2c287370b0d04f60958d0e809b4964026813d239a10b21a3c3471af92ad632483fd0b050b0616082f48eaf189c25c8756956312c44694aad979a301c0a78bec955318443078bfe8e0346443804a958a664c3401683fc93d718844f54a8b8b223fda53fc5911a45297e9d38cfe84cf0d748e38266871b37b41c649eb89e634147b949e1955e2fd24e2c4cf0b22278227cc9eb138a33fa1fdcd751e5a04fc73d42f189f20bc41fd4a579c7608b252aca5517d60d5c1ad8bca94ab0d641ad8bbc8f0f1434791835d179905460a681511e5118a625b862887f70fec3c3406780ce35b479481331d91290611582350b264452502c653121527e632989a0883b34ac270441b883a106a4f8cf43076e3ce24f5c9eb027e4e72001cfab1e363e3c7e48e8f00063862144c28913e233ac0958a0493e304b44f889f8940b45d467d49fb9a62354c73e49f99c960ec472649f1827e04cc71183b11c4927862168f0f0765274e0158384938f3cc466e8d7e938b4d4c68c49b38b5e15ba4cec4dd076526468fa831305832014160497f8b260b924a9c279063a0cc2144c28912a633a4688497d874a0eca4acd097076525567dd8faf081a37fa32fc62f0cbe1aa2175cf4505d6364a0fdc26f065607ec68d405580aa0e12034c4e717f9019e0338068901f194c5854215842a4a123f9c80f1ba90ece1d987f2827304e4144895387820ec476d44af895e29d2000c0011e51244e2cd8d2286830d046b68fbb076e3ed2484c9f507e62842478c2530b79153e2a784e5192d22ae2588864802734bc3d8837709a6166c7a59259009e004c71c80a701c2100c82048558e961d7c455929316590dae1b5885491d326040aa8c10883312a420c48e1810e020c11948c78b32021c46348cf9dc21d4a443c6450c8646ea122c245110d1e76442879c918713348b248b38c120c1c2ce909c914b38c4285817e912b0444087886a911313548af485588ae206c8ef83e2909b135471a43238b2e0c8a41bc3171185105626b84148aef15dc6c247f78bee20da11ec02504791f661d487d88fc3149c3f0413589ee04d23f3c2cf22a9051622e81448a4f13bc29346cd88f21fda22dc3050fcd093e12786cc847b006422d40d781ae08f23ecc3cd1ac5111e48984468c2b498c42640a98c2a02a23ebcfaf1f6a0eac7dd47c18b3614623dcc4b709622d3a2a3c653155d0e361c685468ef701541c3475d862e11523adc4d1263603cc356474d8c82181407a8ff08e032d9c2a88b648d9325b48a88976808f194c023469d860205fa314c4b1176d0bb61408d1281e3094493340478c4e03bc078804705da14ee25d82d90ae914be478879511cd0bb629782ed13fa14bc29d86271e4e4de4503454185a6272a186c21f1e5d0bb6023830d09d6182407880ef0c4e0b640af84d10c420c140cb802111120c7432780df0cfa150c2a286ad05da1502207cff308f90c3629789fb09a20c14297853b140e1f64507418385a6103a092c1251f1211ec8c24115896e2c4a023c6290a5e2aa4314830d0a5e03c43138f2709d6045430484bb099a3af40c1804708110456297862911f603bc3298a911592045456a45559b3a2a2a1f7c3ef0aaa1a72314c62901e212ec18684cd09c118ae36c872d0f72281a314c65301de0b5431382d90a5e18ac314896d26f225da314c52f13fa03bc297862705b20b5431582050dde1b6439687b90c5241e45fd462b962624fc92d8b1b05762bd2186c62b0a5e03c42dd8aa90ca603c431585bb0976119418683711d7a1ea4364805320290c36297870101e218ac2dd84cd08ae182c313874d178e168413e88db07de0c34611855118510fbe4c2855113010c361868551180229ec60883ef16c90c3653f8c07182e307c1868b668c5703c422b86530a5e03c40af875b0c5619ec554475b8a5e))) (q (q (ReplayFast.packedGroup 6 0x3b4056c001063603e406d80ad021e4a042a3410f815a466c0008627234e223c2d18bdd06ca111c31487b909d240bc68b815512c502b607c8001015a0dc426684bb1d7a206c23d810f0632044c00a87d4821f03e405680db86e2206c3018ebd25061a148cd80010efe0e6a056c0010636036c2ce8ef7015a09ac139919b167a000206dc001063603e406d8117015a466c0008b410c12043c31191a704a616f42759283017a0f8427c410f81b602b400086090b2a4a0433a93110c0217e451d82c309b2360206dc0ad111603e48cd80011682036c98782be81b70bf47668db523ea495c12680290d321f52056d19b000202b42ce8303021e08b406d8319237902b607c8117164a466c0008b410636188c19983350c860bf41668ef7090a11543c180bf0dca1c9c39d8653015a08141d082a316ea1b2467988a7011e257207cc00101f22dc452c811b894a189c391931f099a04563be84e0821f0c0c1d340f9a3360004304811501f20c1418d91a704a606ac4448d090b7a09e40c2811b01be043c19841ab822a03e430486270355080642d925a83570c1426882b0830b0c1417d410f89aa0c1419586ad02fe043c11740aba10e02ac0ff40ff89a20c1442940f9822a000407c84eb01fe16741818271030a0aac119808710fa469a07fc0f9250213ac08a919b000224d498781a71de603fc1b4928281ff00048cd80f9126a0454987888b1682189c26182be81f304548cd8001035603fc2ce830304e209ac28f82ab06fa20441c482330bf2080404380f910d503fe08a919b000203fc15641fb85060bf41898db520860b0207fc1ab022a466c000860909fe165413b831b0c4649fc33a824f06fa180427880ff059607ec6c08bd50f3621720d5c001233604540d5826e857f045c7c78f6b1c323a3c104891684df469c13788f1004a1e9a0d5c62703560454304832d0a3e1904158c4c3083909be18d91a704a616f496782be835706ac8cd8115055a00020d5c1ab24f20454000826f03b20ac419482bf81fe19d2158c523000106ae81c9279022a466c000832b03560ab647891a68357000413781d9100e180433a41158f76000408a84eb233618240d5859d060608b411a818500a23c8493c8381154e0d147ac41ab822a06ac941800109d618948cd89350eda069c1be83690046044c000919b126a4a043298680835700048cd81151682189c08b8625126a1db418d84c302ba3bdc3208b1b0005069e14286aa823718948218fff0a9a069a08ac1150236342408d81152336000418284d50042451407682a706260ac415681c725fa06ac0fec51b0bfe0afc24541ab8c120df428781aa8237466c000811b233600045a081fd0636188c8d38455017e096405680cb13f107f62ca8001022a466c30484cd11b629640fe85e1166a1df208dc59d060608b41ca811b0bf2204244fd25124e50e562ce851f07122a9a08dcdb503de167417e831305060e5408d4115822a1eee000831b01d907fe268875b113d04563138001022a07fc08b87bb0b3a19048cd8b410c12146c2ff85f9034e130c7478b1b1bca245a3ddc643074f0c4c19941ff8a3e045600086092072045401080ed054e0ac493a83a71da5045681c92792336000430481ff0b3a0c0c1168115154d07fe5639279233600045a086270f76223c0ff80cb0986245c74745d58636256a08ac11511b5148e18d8330822b1a648fa40018002148c2a040018ca604540008905060a22244e54115800218242689173120a00048cd85231682189c2ea86531392189c54885e515ea04545788485020a248c3c14905920a000425290ed0ae9241600084d10c1245cc3298001120a2d04309862f0f061b4c2918627137228849198923860a1b94268817902a6268468a85d513a924162c784b30001225626a8185112a485a151ca8114c629ac1518a7691fb0b647ab462b86e24a0a259c305096515563298abc8a47148c00044b38c124272244c65315910006174800109122704259893f0c5512ce25980010cfd12ce259862b250200042448b1112022d0431787830da61f9a259c001135a12262aa84a909661224315893f15f91a1e08688a68aab1554244862b25022d04343835524fd229e45391b30c5d1a1e34387830c5e179c307856112751a1e393868711f91556244862b0aaa12cc49f8a888aab12243158b4125022a3c307862f0f061c9c93f83550aa91226482862b091224943098b41155618bc3c18727127e248c1ab903d1251122648286130c562d04555862f0f061c9c49f89ab13520d5c0848488955712cc2548aab127f1654231911d0d9609a441b8eb70f4d24168cd862b00024c4449f8b410c2618bc3c186d30dde1c9c93f83551af6241249fc67f0b2a118c88e867504d2495c3008d1f00d61e9a315c0011682194c3158b13152224fc55bc10d0bca045431787830da61c9c5bc462b8002194c4fe86530c56466c3098b41096e18bc55b87828c57194c48586ef021a18aa5bdc59d1ded1506329854096e7043496486ee92bb2ee45a291d312b91ea64fe86ef12150c4616c8336800300041b884bb0f510006266800103430c0c0d0400185d2194c000928116e506765668155125100065a0862705b206743dd80011bfd06762668b7b0c4e0b648af85950c12236c5a088870a3606740828c090bfe0c442498b7d094a) (ReplayFast.packedGroup 6 0x2fc42db879904650cb655b8b1285572fb459588cf0f0d02b632984431e4609f43a8875316261cb436d835d0159097e882874683d7046c0d6865304be06fc15582ad136e0cb457481eb09350cb618183508557194c03885e50659097e08d81ad0ca6189c3078f230e9e1e2431781bf25fe1c220a7c14f008e103c16e83ee829f23ec16a88fb029e046c0d6825f091609f4309920d0f6a1b6c3c682ab0c5d097e0d689390c22121c49e8dd50e9e1e24127c4b10c5d053e16a811b035a097c0a7827d241a1ed436b896b0e9e093a12fc11b035a053c13e8443241a194c36b874f0a1a0d7412f8969167e25b20a7c93706ba14343a8872d029e24e2246c60b099a1a840df448b8236121e15681be81b717fc06d446187da07842c441e7961222bc0f3445b86ba121a223c10709621844578440f8432011a08dc0650236072616a8df682370194166840f01de00048bb811b234e0e642d1811d05aa072216ec3f11a021e7c18b82dc83d71294266896503d5106618b83f0881f0ba403243e19142177c23488370665097e27f825e834f13dc0d3429ba2460a6a1d3c0bb12b50e562308884871709cc2f743658636201a195c62b11b90b068a2888c85630a14440422f9bae1c1a100c3b11975019611782c1000200f403282b106560d9413891a704a6189c10091450fd90d968d385b704a609e40c280df03fd0cae1178001007a01941958e990ba90cae11782c10562469c0008253063600f4032830504f2037c19881ff0636188c18281b7850647d45a781b6858308bc18d8001007a03b4032422f800200f4032822f05820c5c1b2832b196607fc1128ad286cb000401e80650c4e1fc216fcdc302fd08be000803d00ca189c11782c18c4e000401e85d700c90afe18286510be24272117c31700d607fc16c8781045d0ac6000803d00ca4514158831b08b50ac6000803d00ca189c8a28305047f0b643f1403d8c4e03bc0238219016600f431085b709e64e24328884f0b0a18ec67e406982be16c42c6877723f215da032c23f00020ac48d385a30636019415f82df0582194c4ea890b13e628845038069141d0b7e18185930baa021c00a8a56857f0afc18d82c10ca626045b28c11042e3002160cdcb12b50ac611f8065000202446fb82b10ca6272c4ea890b13e60b041568a21140e283c273847302aa1c3c16f42c1921627f43d4835d0dae2dcc3a785e90a0d08ce156862705820c24119827f21ae110c36886d90dc61cb43528adb15590cb6564841915a90b060b682c08623211418842c18606211496b42b18c4e123418c423f80ca08fc151c31b1b1108fe03280718c4e4bfa032c0710582019408d815d1bee27e42c081b10f06194c2428a0f13aa242c4f984a5155e055404784cd06c907ae5b78ab10fa9046e8d3888f0b6e08fa032c071234e168c160862700020e6419681c900ca06c44cc8993132e1a244cf406594b21b141cc91a70b4601942c0878303d61ed42f3827f0c5e12943dc811b11560e2a0f5c1eb04fe110c6028983182a085e08388d083d72d5c15186110c5d019603287b50fe609fc52340659496019453e41c9936e139c0e481eb1f9626ac4d789b117fa269a0f5c2170fe6079454b83f315390726515890f145e28c45fe8a2680e30b040e4807103d60ac4266815d13f216040d887830ca612144ea890b13e6283c252808f02aa0d9658d8dbe856327e40d8865313fa275429a89f284672d642548b5083d737dc038c1c900d6189c1b281c905620e9c1608071061207ac0d892af072a110c50d41eb931e26344cb81eb04650e9e13e827f137901c61588001039201ac160862700e20e841d385a303623f2c4c7899f132e264c2738bfd13310ac60e489a707c21b8415843e1934a184c18489af0962197a158c2c10c4e26d427289a50c2607244d3898b00d601c41d082b1136e168c31781e50f090e9e31388fc87431e9c45092d6872b01c4299832b1ead0e2e26687d4856312940358627108e133458d82b11ffe1e9c06542b18562190c3d392d680e30a7c2f88070847f0c6c141823f111d0b0600082c101210d1617e83170e420c640ad8029002e00ac92b8614858300041608627065a0d148d386c50b460e2c4f78a15120e280c5058a1317f90e2e5b18b4916c22d545ae838989d2384a1b2c9650b661df416c8820868b189c00082c1065a0d144cd89d113de2854483827f03ca280c47a8a0a868b189c00082c1065a28cc55c892b136e2a3454f81e505022b3c47a8ad8865f12a42379188865b0c5c37088f3111e1e9c18cc2d9065d0b06000821901210afe3298ae4856308dc3d388a0843337043d385328247048c18982191b690ab6305897e855712c44ba42a389622d5a146c38b1b3509be4cd855b1341097e1ac808c849f0d74286423391f2262c775898c845f03fc40980aa83fb097c19941ab851a3a52087c653040903e614187c705e9036e1a78582815b04346d14001800203e405680db1dee1904941836306e2099427583050c124514207887081b702b407c919b021e0dc406d859d109a225401280830f21036e07c810f015a000406d831909aa45140b0c4bb0fa9036e07c810f0d0a036c05683711de607f2087c0ad1166000418d80ad01f2466c00080db0c46469c12988f1030a165433a86cb24fe4c4451d860121920b2c3ef816081b7)) (q (ReplayFast.packedGroup 6 0x22a0c6c90d073206344d1432f850a02d44d181b1059a0cbc48686c306890cbe4d18107065e06360fd818c865f133430589a303623c4c17e89d70a12139450f82218c4a2cfc110418d944606344eb4139850a02d44dd82cd064602d41428139059a15d44868107134606c4504925b1422275c239850082730a1405a82cd027227fc19189bb094a268c0d8925b14220cbc4eb408b93ae0c240454139850a13fc16684bb0e6a0c8c14280b5097627a44dd84ff037e268c0d88345121a041c72f850b0a4a48f46a3839f0efe137409c4345859a00843f58f1f0296351a197c27f0d9d0cb605080e886470c0c2914319934206c44dc42858c3e47f2045c08b0cb1063e91e834a805300a4142818e8427041c48e408b8dae1b4435f86e30426022c85842ed82aa2b7a173c0bd209e049a172d23d0d990b5674a840085a3190c19b42bfa57e116a0c6c1b103190aee2539298838311bc25388b6816b0afc27f80b5002a00940e080c10176020c04380ef0576451408d87ad04f2032a15fc2cd0636194c14387a706690aee16a898a8557014c0e24221889e425c4d941c98b3e088408d40b5859a45dc0e440a381460dbc05a428785aa26e2140c015004e0e1421a4257810e2b9a0a7c6d30dca053a119c4570e09089e1ee8fbc842f43ac1d641b385d206ca100c42315a506ce0d9860b042e0044313894b082a22d40ff41eb840233120d9c011042e089c052859f036613746dc81eb03fd089e0088627044e05640ff809f106e175a113d1450b22089c04f845f21064c6c3ad9274844f20dc58482be842f13fc01e80650022189c10b894b04421fc210bc01109fe00f40328627042d06ce0d9826b0581087e01691ce842f134418282d9262a087c01041b3a28a03b466d8898829f43641fb90b081ff3b2c98a40ab815603fa01ec1bf00c900461748011008e157c2ad803d0c4e13fc0a781b30606164426782ad0c8e045c10282d918c506ce139887f0119053e01e814f002106be2d88458829f13fc2af808d008e15442ad815f00e20b7405c8bf3182e2d9c4c28217180d02e62db89ea802300f40a7860b0022167c17240118172159c313801103660d140d741b38c22184c1918a3e835f194c0a780b9007a00442698227015a4abc4d040118172159c3138345007a02e40a788c30ca6269493784d309ce1014113883d146e2b5476a88391546121424d81e505021e0c0d981af0eea1d7c23a847708e615b400886b4844f165c22e85ad094a18bc3c1920510a9053e0a782fd062e498c4ad814f007a067418c803d029e0b440cec2fd062e498c15e85f1091e19420a7c03d029e0674113863504ae2c12113c03d029e18d4502419d829e00f405c84e7033a18d424486130ca62a8c1198ad4833b00f431a86531521053e0ce8319033a02e4113814f04fa4abc4ca8257896e1a1a0a7c03d029e4abc0d8827f1baa2a1c905414f829e12942d64227844e09f495788f8844f244445c8932833b02e4273825724de26940ce8a2d15322b04561828102aa11cc113419d89ce067414089a6833b0cbc54d8a2f159a06742388227844e0bb212bd26f1242247c493892904670a0419740b9807a08cc2cf80b90c16134c81240b98466095c181803d0b3e133c18788db0bee0c5c9298719074e02e212bc233050e095c01e86530c6a2fc44c38b690576302a12bc2ab007a095c32985e5015a0b9c2a384850d0e1e0c58986d30f510b9e4b6894712ee12a4197844b090907ae2cf84cf101240942fb81ea850f08cc14389b685570c5c32e428785a2095c01e4233846600f414384ff05560b9c461808d065a194c540432d8b02194c3c18c0b095a1212173c03d09a6182c2c88a7f11b63e2c1738653149a246c2238a7285cf00f42c885810362194c3c180ad090a110c25282e716ce26142238c06855708cc14389b70556194c38442e78b6e18844b281730ade1f5484b42ab8c1600f4269859111b649bc24287830dca1cec32982ab15462a4456a8add08e605542d484cb05ce138c2304233846600f4143923500d6165c27f823703e60dac4e4808d0c2612e431787830da616048a9810712310c8e0d885e284670a1c4db803d246a08ca16ec2fd099e3e0c2f885f70b220c5c68f92530ca215fc4018ad1085a205c1994287850e0b7418cc3190a8e194c535868712350c662c08b0685bb0a1c168c5470ca612145648add0f0611c4393820509050aae329892e850f0a1c15589c905a224645348687095229c2168c6130b021e0c5ee862e85570e5c01e4287807a1eb40f989b6846701ac0f9c45d0b621b1c191889283d707cc6a58f4f1025053e4888687147900f627f814f008e00f408d862703d60b745e741eb8abe154402381bf26a20a1c2d78b76829f07ac01e814f04660aac08d81ad101e09f432987b517a108ce0a781eb007a08cc155811b035a194c4af83f106120c5c5e190d5169508ce0a781eb007a08cc155c2d1101d08ce08d81ad101e09f42218653179906360c68dd483d700f42aa814f8236189c97f81be80e3163457d403d807a01c408d8627037e4bfc2a04071829e07ac08d81ad0ca6189c038860b099a06fc156848d204a088418c80ad0f6a0a3c6058c1911922da2056c27f0d7101c608d81ad0ca606fc03885e5015a0aac196827d241a1ed436b86db0e9e1e34286862f06ba) (ReplayFast.packedGroup 6 0x50a088c4a308c2023426889a9093605044e789dd2096276c25e8305067204420a0c4a3060227744d48461036e26fc268926b02822764046915f0436163c4ef89e326e215644f241b7864206da0a0c301028202320dbc4610c3e128c1808221036e0aa404644a391fe11844ef849b09461e944ed810908c24044252925b13522a844e744a391fe118416b89a9137e086c3f389e30da2277c39886dd0c2e09f416689dd08e6048490782a50a5a128a259c283067511864f484610965086e30e89dd135226fc10d92c113b5121e24385272116167499285ae88c3029c046432385ae0c8a220c61d0f2e146a0a7c5b70c4246ac0a7437d86c6212a125c3f302aa43643689063099105a6276858f00360df4721800f07fa2ad2020c1b109ce09fc0f290d7209a4aec36b86d100821afc3b186e30e2645a42b685710d4a03340b4840b049611040c490c08157079403490d908c202ac36845db8f4220fc17143fb89f20abc1fd45699d1a0f04740453b854606fa28cc6b1093e0024076450f95fe25e2067cc45198e0ec465e403f819e00fa22dc0c91efe34ea20ec67b09c10c7e14b865900d22bda160cda115d90a361819260849b39c400041ff849a07fa088c60b22e60a34126811103ff127c77f81fe849b0c14305831701da498c24f82c100121074126831f20e614ea21ad029238a2eea218c34b00524b3a1c5c1f703650ad61b884cd1d7a12ec02980f68553186c900821b20e2181c27584310716116c15a92830f2e40e41548346856b3d04845847d073e0ad4925438b886216dc2758ab30c36480410d90710c66181c408859d10960b243cb82b516663a948ef856915a10e264b98929128a24b44ba42f38c36130a15dc12b1a2109b613e82ba828b4c1c28c40a785e6029c2ca826d0bb605142f042f3814e16543d385e107c205162da877c814f02ec043808505e6029c0a291450716469c3908e2a828b0e2401280bb002a05143278d8903790e262ca860920de41c426c84dd1d450bce22e87ad014e16543ce428b8a1e2a4a117c64505e60bdc145869884472cdc5b54145a502029c2d185a70f5a000450f88f71162238c1c488d4814f18d427684350c12133c7c18595028a088c11780df208e14741bd80a6828b10d422e8705028a0ddc27686831cc616c434d84c28c6b15f421a4629a11643cc8ce4435886a16c4360444587da111442042e98c52480c03482e9139918a690182cf05a626ea309c3bf19e9037606e84148bdf38c420a414f92ca053a23ac31708e9178e57580008b8301a40d941a388be420a0a7c4eb0b1e2c8481685188293053c3c140a589ae0c1c0528149034507a606981e9006e3f122d7c84b1dee1abc02b91468b5b133c268811a8b5309e441d8df48b130624832400590e20012041c15f0106021c77980cb10391616321895305a115ee13f87da8adf011c50c456989b23b2a2afc42f227a42fa07bc117022603dc249440da1d6025a01fc40d21ca00fa2adcc6b0c8d05f603481b3246d05260be81e1029115564808107135915463ee81d10ca101d673c8e411cba394c73680751ccd15361e588ea8a83035c854406f83c201bc265453589a20c143a284670af503fe07f81be8a6723bc0d98a488a4b46dc8e0450f9282043458a45098bfe18040814501892249d2278c0191b15111e22384f1077a0ed469c44f19e6a0f3469a44e3966206cc59344c7811628e225bc1bf0126323217ac467037907de189890305fa36d40fb828305ea2644311847686cf0d9c00044b38ca6279a256c3050281126e4d48069059e26fa245c58f096512268e490d8890f13ac30e924b0ece09741cf915a864b0c5c17e8475064911de17e81b688eb437432e446183ca36dc86c445b8c4a13ac29384c71d5e0dec9258c2b1a3911463e08000889f2acc062444b802a35e2223c9f11a7910d6347859523810cf62038451067a384215ac25d056a4bc415485c088471e3c199441582fe05ec0799382881f28a4425413b810602242194137826e04ec69e43f78b363ff20c5c4bb03150fbe21783e3227a05e405343ad8ad240820a1d3031c360eb43b281431a050eb670d8ced19e10e5e5849072870b005c4e9436f80ee0394270436b84a241ca1a8ce511a7204b4753434b8c460c6c44f43459a5e0002197c10f149107ee1628277103507be0f781a682cf167430491b880d301a41668322828318240fd4007800e05041d581671df6059c6e78e3e85eb437c97b82f2858b167427881b90a3909de2ff8e430ef10476303900480d309dc03482cd0a46469c18d82c5023909de13b82cd0a46469c18d82c58c86188c3048029113e4b3c29b80bd0a32210c1624285814e005c02787e082c313340b0427780d245c450c42618c4a338c940879700ae30aa110c2830dea0bd20fdc4d70d65063640f84328273117459740b585fe47ca055c6e30b464694352408b94da043448e4069850a02d44dd8139050a02d4166818d22ee268c0d880ab13fe042c045917700d207ec511826113ad01a627f8068815745dc27f822103f6288c4eb826100420c1413b8063015509864d181e509ce06c448681070cb21b5c35f876323ee1c7c4fa4221899a182c2c688db04421b0c2bb418d82720b348bb8139059a02d414284ff037e268c0d8832f13fe042c0c6808b804213440cb826103b6)))) (q (q (q (ReplayFast.packedGroup 6 0xc9e0fb8db50626085482c423d8f061b9439d875f02120d84193823d03650c9e03e807f11ae0cbc472923511463fd42f4913a847b01a4084804700c606b43af86e50e961e5411e83270b0247d440a91a10de6056a1b0c78300c606b43698399021206cc42891fb1061018e3af873b0dca0424031832f0f2a0c9c1a8c39903650cbe388883085db1cec372807d01020cbc17685d306a10bb639d86e510c2174c1974063821201f404082fd05da06cc3ca838b00d22364032868d00c62302176c2fd021201f404088d70d1a22ec03182ed02350d4e08488e70a5e0e2c43985d313710d463468866865f01f404088250d1a20b2193c9b70ba621b2190c65302110bde6ea8f050f290bc6053801080f701f4040807b0e71077e34688ba82131ff483784bd00fa01ec084882505ee1ebc8b89055109104263e4906f094a04240ef872f0db64ad417882f7860a083c93542f1a2e21e8a0efd06f094a042c71391511199042608486930daa1ca40ef810d090617b4174829083bf077c414410980fa01ec08442ed841e252a084c10902dd0bae00a8ae285cf2a541a84241802a0902172c615273e0bda169c2ed15490a9e87e82348483009473181ae83870a3c4dc41af8c82070c470413785d604dc0d74213942227fc4eb8673137507fe1098a3883db045c852841483cf045c7c690051e8106be68c814d1d55017e02f8e32831f11ac08b418b83c2347a08ad1a11f1903de0c7839e816b02d407b8653031503de07b81e7016a194c36184b1180103de0f388c3099a129414d8373056a297426681fe816b12c405a84b9035e079c46184cd036612940f689b70b82011c08d8975035a0dcc08380f7052e0d5412040b58ca6079c26681b3094a02d498f8b6f14b2045205ac1b303ce133427f84a5118607b408d82a7016a417420e42a7894a26e42588a5910561f520f6c4a5063614648d340b58366188c27f81e70c1617042528047023606b41b987b501ee09ec1aa836124622c2c7f581bf016a12c4083838883cf1294023862717ba1c8c0f381ed129e06cc423865313c2118c15186c5093e299c44792af04fe1ee20f6c0a70a8d079e313806905a62c3a0d7c4b113b9062e5b780a70ead0136172804c8137026c311861b05b20ba4094864908b202cc1c9409b88ae1c140d784cf03da17dc30080bd0316130417480b307260b641538ddd08ee0b9c17888090b22026c0f342e783da130426785f70c0202f40d782e901660e4c15382e70642030422a43218bee0a9c6ee85a9084613e2173c2e9017e11541c982a7854e0b620d7c4570b2e1eb40d741ed86a607b422b84cf0c8604ec0d7c321035e0e520f6d201099e115c1a9863f2546190c09d818b07520ba4059839b06d607b41978e8d1d0e39d4030843b1b020c9c8d38e6f1cf63954173840f09c22c243c780e8881f1014852841f19fe3a2c06a80810a8107b622b81ed214a2cea1b5c2e906d50e6e31f864315a50b9e05982e906a618fc1734353a4020ba41a982bd151602cc173c2e707260b6418d839a87273b24794812b1ce90dae16c85331ce90d4e26784570c7604ec900835306d606bc2678457240218ec09d8353072a0dae05f863b05d202cc2ad8cb305b20c6c63f8333210204fc62243538c760ba419080c5016632cc16c831b117a469a190c5a7018a194412885dc861b094c1b542cf8b9e004209eca95079a0efc09e8cf485533a84699812d1c9508f64db80471ba9075e275896522e2121c28d8441047a075a07bc0f709310a6e4068000850f0c0c48942218aaa042408588fa843714ec0d942018ca600420fdc40f1ded07d61b881fa83b70c1c8df41b783ee48220c2c4f70f79060e321874c829312fc0ae414187522712092c6250535029608684710f95004600881b7144a049425289b9050e060c4fe85e502920b64077862f0f061b9409189d515e2349408281ad00ca34bc052814082470c4c6da81f7024603b492b81f503090526008830509a204940db8a25050e26e40c189fd0bca182c25287f90042065c184825115a605240d98a170916244c0008515008e1f344f9830d12a9052618280ef03b618bc0a489d4824b06dc51285e5140e00442ba82cd093e26e40c189fd0c160b6425880ef0c5e1e0c3a5812506aa080403281ad15a6143428a8a16824b06dc51280110aea0b344dc818313fa0b640778a070962182c2f284d10ff2366c24981050bf62bc4569812513a906de83784bd13fa26e40c18069059e272a092c49f265e1f3484c40118022049437881168307060c0db8a24830711fc5038aaf0306242c3a186870e5e03bc36d86ef1395060e23f8aaf0bca060c023862f0f061c9c39d84d1060a12745074183836e28940c18a17091600420dbd171139609f49038a0683071fe40d985d50716275413f81b30632110c4818a1c8023289414385e5140e12c40db81051372045c266821b139600447c482d922a6285c0c186db09221e3457784848437182c14380ef0c5e2bc43c189d50da61d7c0fb88db052228842f58352836f242c5038a25036e272c090828713720b6408381291c4106de50384b10bca0a1c077862f13721e0c0838af10da61c9c4ea829703be0bf40d689fd00ca0a8419c81418632285a092c12522e2272a092c90b1372281c14c87e70db21cb40ef89fd099a12f409283932722) (ReplayFast.packedGroup 6 0x435c3dc806901021e0c36981ad0e4e03bc7a0828f1f1a17b490f81ad21ae0a5c55d894309a20c1406e8179100a13e2002c08700d202043c186d309d604240d690d70e4e4d7c9c58355019602d40028dcb10ca40ec43140058c4a16740fd84eb06fa020c9af80050c1221c4441901b24ba03bc27c40cba36e12cc17040af80ba4a6c28e408ba51a03e2043c0a71bed020e0dd8ed90001020604080830ca603bc03485e50c5e129405a8aaf16de469c26688c30b7200f473187d48103020c32980ef00d2175404088d2810703bc03483990d8a0a8c05a862f0bce18443078a5114de301405392af15510206308824e80c7056c90a808080bf018c02f404180c6010203ec06301ad0186031877080772f4c53281e51699001627580d506c600140af83750ff6189430484eb00c2061401d8a291eaa145452280fd01ea04ba030c625007628a41b1800502be0dd43fd8f5509d618241e980cb032a0b1a01dc00502be13ac304862525063bdc132881123360d8c32187fb10e200ec1e983d501961f440e981a7058646c40e3403b800a057c9418ef706c61824275826510e21fec321919b102218ac40080ef0c4a06143e88101030648e41aa80691492084a002d1b709d618243128069007600140c29319010e018433a880125063bdc132862b10220d8c321904301061f443fd8871020203d40c192391cea02bc16a807d1ef6022a030c06900760184073837107ba089c31c80eb11aa12ac46540eb80d20014073837506c613ac98c853d1ada061430486250fa20a3443840e789d6035628b86430a4501862758005263214f404380691f6a0fa403083e4810f001414d919a800b001429f834a800b00ec03491b709d618942a2917f026a075404391e3000a0f5c1e8863925064e2c8bd80e70d16410c26f918d1505021e8db823e800b3eec1ce84eb0a8a46dc8f1808707a60f5400240879f7246dc275938b1f5e410c203918d10022f4a002c4eb0a8a182431c83eb06ea021c00287d1019703f407a80fa810f021c8c688f68077032c2758109236e01a498c8fb501d63ef414d8061271645ec7d7803b01ce1a2c82184df1bfe422c2008fb90ca6102c531406180d214f46b683dd0a2a3eec03085251f71018606a843b00c20ea429080691b8e1c0c15f828305621fdc15c80851f023eb42c48f10857f0dc427586090c4a3d541a3828d80d20a3214dc06909d64c6429e8d6d03aa061430486250b1e398c3b5814506fa00143e8828d81fa03d47648187825a39d2075c4eb2632042429e81d500d23ed40c291b7075218243128299094a02d41f38e6306c60dd400287d101d603f408083fd1d923c440c38fb881970a342758069236e1824312839d0a7e032c7dd829b016a163c73182b1058d0a6e1d484ff00d23ef41e983db0ed63ebc6b68401007203547dc865306790a362758109236e0ea427f862500d23efc2a2917f0a7a0e740658d6d1f7610f41468fbd07a64e2c3b58faf2086100401c918d06be3ee2146c0b5047f40c436040cb87ae0f447de876b0169000e0658003016a12ba037c6e320c605540378d26801f0b1400792f883af26c483784bd03ae08fc50541d7a0de086c1d481d705360a344e1429b84360ba42528a0104fa186409089f708de44a439984a1071e2832149c4b5253908fe378823f13ee26c483784a5043625341748292847f004437889f70646270c10d835b0aba1bc427f821b075204a4281837f1dae0484500421b8536086c11f8c1d0b92279a11fc0a7011a01c414d821b014e023411f85c90b32165c56f8c1b182629e40d886c3178a2f9c913810b057d08fe14d821b014e02342e4911d11c61e9a10dca0f0c4e029c046821b060a451424791a7047d086e053821b0236165c3d6877705ef026c46181168437029c10d81ad05ee029c5ae8ad912f62fdc13f82fb17c612a435142fb814e123217bc0a7011e06cc58f8ad912f62fdc8fd86d90e5a1d0c3618be2842b0c5c459821485eb178c084800109de100c37b42eda342056a124c24902350a6e14d82ec842b0bf424580ed09a2085437d82f485db194c508429b8b920442146c31b234e0b5c21840e5860249aa03bd12f1f1900fe6c7807701ca3eec7188dff1f6a10ec285929b1cea3ebc3eb8d8d007d0a2e52480ef0a65090685283030fd601741688234847b0ca41468271048220ea108c17d1399083e00885a51445077e906828b063d074605681c282130fdc000408fa34e0c6c31182fd1b6a07dc141925303a20e9c17d40818caa057203fcabf1262023c51c407d936e2afc4988adf154a084451c407b8ca626e42f28f51052d01e6321842b0dfa05fc079850080c7018c3f4810903be011c040807b00f201f403f81b305ee01a48d389b7209a21b417e848e83bf01ec084835100c61fa2040c063021202040d987e8810301ec03e808100fe083c0ef882d234e0e642d189b725ba4ac2107c07b00c601f4040807f11ae469c1cc86c50b4623943f784e925ba15ca0efc1b100f60a8c3e2407b86420042031c0a700c60ba408481df1682019419088df107a12b424287bf094a01ec14d88c483bf0ba4304832100fa01fc0d680a711be077c41e82fd209a21ca0efc83d041e08dc84e88c500f61efa031c7830dca1d7c19082f106a61e0c39d810900fa0204031823d05da0c9c0d981df11ad)) (q (ReplayFast.packedGroup 6 0x2401e80010c4618842fe85fb0136133491780a3014246740ae8129016a011c2fd8001056a06b405385f905d201ec0829327218614544b380628143002401e80011dc6163c39b409b801200f400085f90142051417490f30135028e8798d1e8143045c004803d0002188c313858f008e04a427c912505b20b4204dc001035a029c8ce8047016a0246087807a80c7189c16c82e914b605147648d6d0226061a01ec0090b3617e428b800906720bf4267859b0bf2018c01e84a5016a13848048ab4807b002419c806305d20bf40d680a70c46188430685f9007a03543174063801217e4228403d86da296a017d08b233900960be803c801300241829145004a211484c889a804b00248a2817d007a009418e83170af1009631380090bae002418280690c460c6c8d3914501da023c2478141108a00f426b83050b52112404f82de801300240318025005e240c17b402f804a018c8d385b9023604040df40258366018c012800902fa024401785b70b72028404d806b0146133c3ea40a38366189c32989b909c626045b288e914f649045e4409b801200940d9817d0122018c01785b7014216e41d4821b055a026c4a780ac8137133c40487d4805f05f404881b300c6009400483a90436026c18182ad0b2607c408b894f015a3f5c40480a31fee05740948d95005d02b6313853302120b845808ae115421c02050c3a90436189c25284bb0a662c0483c872f0e5a1b6c3c58af315c2121204dc17d00c60094004803d01720bda048c0630012118c2d88dc11a6e07cc01e406380c6011c00483a90436024405a809b0366198417b811b035a0bec0d9862702fa14cc31787830da61c9c14b90791589026e004853b14b2046c3d6809b018a1e9c06e409180c6002404880690c460c6c8d3845505ee00f41818140812306cc048406380c60c6c056408984f6194c0e140638c421944031830301fa0e9c3d5406380c61914321800902fa00f4044845702750226370896502fa011c044800880c71b844b28047001205f40318089816a058424287830ca626e405082050632152a031c6e11de60cca012c2fd062e03e4012862112ca19442db8062804b03e400480250e42496c166803d0d2e026a012d25b059a03e418b88f305ba00f2004c0eb00120c0c0448025062e197409a830f004a03ac004830301120c5c32e81350bfa1c64176811a826b1e4c3ae40a1930226e43438be8804b00948d381b301120242012c0eb0112002418181410b7a0024012811b0142417442240a180120c0c3278332804b00242c98135060605041508025108a0314199832d1e9e028418d864b0afe0924217921d1b8a4e5a012c303004a00540d7813a826b002418181350283094c0fe41358112002407585bd020205b400481010366164c23580eb0c4e0224063880302fa0914084c11b035a039a044c009060609a44638d8908d220ea004c17d040200240ce803c80130804004806b0f4e042424785b509f500fe01f83408013002401280150112071408d88971de61f4a004c0eb074a469c0778069011a04d43d3887d001223c412980df01c600f42c8814115a22c0c714841a826b01a401e857d040103ae05686c5040102b60758965015a16dc09a82fd062e018e0318834826b06cc05685b7008e03ac2d9815d0d76194c4c08c1116ca308c7778a7a815b06cc07586210ca20c2418b806b015a04263d383e0815b194c4dc80ad130230445b28819180103ae4b280eb02030c0c18d83a7018a03f60128015035e3d240e4911081f30c5c479895a81d706cc12f882f0606189c18840e7890a03563c186530da6035205cc0b905c1037608b860b247a13c417580bf099a1a843be82ab0d8e138408d84030922114a06bc30510b103560e889b88117022c08840ab88e601ba020c0410155022e17384f9088e0f341da82bb19ed021e3048e1f0811020e041860909d61894141860501aa022c6e5808704ed0356002808b8c4a020c04581b6800b020c17f83390009021e0dc81ee800b189427580830c120a0c002859d2615020e06a8083091602d2041c0d5095a020c04380810f061c9c3698069000206b486b80d7168a2d1c81d8355000206b486b8ce30439035e043806901021e0c3698001035a0a3c043806901021e0c3698001035a435c04180050c4a1c9c13d80d70ca62d445ac928713cd035e27586090b2a338c0a28ed281ab020c04380810f061b4c03480d7000206b406a40d78106001433f808301ae06b49408b050b3613ac06b81ad0a3a0dec1aa8367010e02043c1872701de01a434384eb0c12120481d846d0f6621c206bc083010e01a404087830da6035686b82970ca6029c4544083800a021c275824d0106035413080810f061b4c0d68069052e435c3298107128d0356043806901021e0c36984eb049a06b486b80d50c1218940dc8277249e181206ac0810f061cec73187b110ca21bc434866910bd020e26a80d5060e457c275824d0372021c03480810f061b4c0d690d71c6e09dc27586090c4a01a41b480830c09035604087830da6021c275824d00d206b4182921909aa3d0459c40838c0609ec3338496800b021c27580810f061b4c0348005021206b414b81051d79001600284eb021246dc043808305063d54065d08b0841022e14181f706260bf4045408380d202043c186d3035a) (ReplayFast.packedGroup 6 0xa2c2a490af01d902260008529143d018e30382d9023e182c096813318ba018c08b40778a4202ca031c0ef02be18f430485f30be217dc303860b04523e3403b8549059603cc0ed8a1f0f9e224201cc0a1015a018c04180230c12182c1eb8c43195e32ec06981750cd6196c01c8c69045201dc64d82030476098a01cc0390752182430380b30a4202240968c728113008c65780a90252326c14c8088814302b40af80630c12181c05780a1186202cc0988c330252119422740af8c12182c08a814d028e3172056c0630752008c31e86090c7e182c31d80ad1aa23114658803901a602bc2ad8229193a08ec9b0866b0cb6445c03b40af80c602b41eb8cd5028e3112056c06309ba0f9a054c0230c1218fc31d819905664e24051c1a9037d0286304860b0229018e08880630c12026e10f839e812318243038734811b015c01186090c7e182c31d81bf043e06d41c38425054d020e17480831965022611d81cf26c1020e01182cf194902061e783c5197901ee01c80371905018e06780631ac230f2031c3af077a30ea01ec0010079013600082ee8047013401180150c163484819812702323174618813318b101660008a48809b013406286070c12038c13880630002024c63b8c3500b204fc3bf8c5e80e3152405940638c12417442281be80b31824305813f0266316408a8c6c809f0004049404d8be209446fa403d8c12181c25b402f8126317a004ca5f14a61eda001c0010c3626ec000861b007a000c017858f0012188c2fc85fd0ed6466c0a2835502ae06b487988b306760ba40ef86d90e5a2954086890c807b00bc2fc836d005e000c30d86230bf217c417981290b1e466c05782d903ce03ea017c003007a16c443d8003007a01c430d8621000600f42c685f90b62160c9c086230fea3f9c0179227143e002404682ef06fe0e3c7ba903d1f9e14ac392920f00b210d4586403d805e186c3108a1f007a02340638009074a130c027403d8752086c017861b244e188450f80030012188c30685f105d2042c8d784ab0e4a00f40268b291662153c586404d8e621b7413e8f6d02420a9429684a0807b0ba482584cf0b22236c9608af6805f186c50440038c42186c000802f007a02cc004803d009a186c31180010c42287c0178003244e18342fe807b02163034601806306920c3c5e0407b80020ba48d7904b0e561c943b1920f13922cc457b818b24e1018e58e8c0d18064adc53a404f894e4a5a01ec04f007a11742cb86490bb100f63118001005e0234026861b0c42287c001922700121834177803d00b32ca41368c02809f013430d86230002188450f802f0006489c2f883a9009e086c02c8b29180613f43878e1480b3186c3118001005e01349138009139a01642f88621009e186c0008a1f0006483c3a480931446462c4fa405988c60c0c69b82730c960cca027c2f70b2e2b4a026c61b008f00044dd403d8aa6359c13e89c903822c72017c02f0c36029c512402f8c3600bc01e8047009a0c3c51c404d8c36489c3108a1f0c4601341878a42809b13a4306827d0eea1dcc3aa876310160fb437b830f14ea02a453040478c360c3c541403d8c3600f460680090c46272496089b6807b186c9138621143e188c30689bb09d200f413e87730ec62424405403d96463534586402f8c36489c3108a1f014e188c30685fd005e2a4c56f82c1136e13a401e8abf07e6170c0cf81530e322a9201ec4e9067212b417e893105a614e4552402f8c36489c3108a1f0c4600bc4e48b230b4a353458683390c36188450f84e90c4612b417e89410af62bda017c61b244e188450f860d0bfa09f40178a2309d21dcc3b1927110160de40f08d1f044500be13e861b244e188450f860d067200bc60684e90ee61d8c1bc82fd16b500be96080098c36001600089fe800713942748c248003000400481a10b5a06ec4598303014e000c017831720b209c402c82e48007000c00480010342133418180a70c460c6c8d3800502821152017c003016a011c0048001034216b40d680a70105000e00080091cc6175431382d9001200041818609066208f419b40018012013c228807b00120004256802f009e013401e80630eda0574023862709d6020418d91a7014e115447882f5018202fc14284c300060442040c0090c0217fc03d8001095a013c031815d00d61f84094810280f7002400084ad005e013c08b804d8b360934269834506ee0132027c02f001200042568f41009e4404009404fa11600bc00480010b3600f430483ad037a0dec02784cf24b100be004814f014e00bc0348081234e1e0c2dc919b0da606b47a090bd01120d92017c009000212b401e8609005e0bf418b865102921c642cd8956805f00248cd8001001213b457c800909da01ea000c03d001218240008063005e02442c784ed156a0d3c0d5902103f24672048c0b50012029c0318047005e00040d6808385d2039a03dc03d0c1201ea017c009014e00040d6806901de0c6c8d38083013600bc05a88f101da0242017c063007a0024304800101360eb40fc802e81370024041831b014e018c000803d013611540b48628813713348d3831b018209748458f410fca180c91787fa80f73d041d680cb2571018e92d808f21d900f60318009007a0004304830509a2427410a84671bb23ccc32680ec80c7002401e80012116))) (q (q (ReplayFast.packedGroup 6 0x7c0188025022200341dd83c50796002c00c845d198500c60128081001b00942528111001a30ec0578c44801b003400586090c1621d2012c0250066310a012c025006200cc6378cba8067002c01184dd113900c60068111078e137466a402582221824305803106fe009401a801982221824305837f003100c60888031004a00cc01ac3c10762137466140338222006601284dd003100c60188cc509ba002c011863b0bba182c304863d0502044463c803319820d0c38e8055243a03a46278c6500861f3c0b5808c806731e4661800b004618ec2ee8ca901a6101402d85bf0872405c38d807d0c9e32d2018c6090c160e14088800b076e117463e8133024e31c2012c1eb078a0eec65b401f88c6002a00cccb719720edc61d400d8016008c44e400b807200cc01186090c0e02a4290800b0022003461c8ca11926376c0b890ab0cc6006485b8cb08033008c304860b0d6e01b46408031006a468408c8c60801b002c0548521007200cc01186090c7e18ec01281bf040606a40c8800d1bb6006464c823b1f2a356200cc0231bb618ec31f8609037e06a40c880190406468400885210c7a182c2e887d9003e01b401a81190ab5007e331866b2156196c6ac826304723242006c011006600f2005c00d21ea00cc0cd81b500ae014c0188609037e080c008801f007a18ec31e84370c12181c305800b18a632e463383d90752116c0008a348017174465e800b0cca19bc04b8c56803f008c6568c39189a329c206800a801b02a429080390066008c30485f30be218fc303860b0c7600440128cad187232046498037032615240068cb1040608d439a90b71066007c1ce86630a0a42ac65381cd00a20f4c05b8387195e10142a64025802200cc012803d9882174462240258072004401980251932174464e40258152181c008803d006e148401986091abe1a9c855866f0cc64d841d490b700e23344012800b10ae32f201ec03319121744646400d8152148401c8033004618243038011007a42dc03185d1188232646448ddb001a357a031c6070c12008c0278c808073008c304863f0c0e18ec01c80b321be018c646822d009d018e01186090c7e18ec0cc80a2808738bc64440398072010c031803c80e300cc7144043808600e4019853f19a233642e5801080c700e46228039198e010c01c85210066008c31f863b19a238a408883e500c608d4646871d006e4d8466786ff220d010e01c8023196100e60088023007200cc2e68cac807314840198039002217142e88cd30a7e330c1de811107ca010c031c0571a51010e0118ddb0c1218fc303863b191200dc0e58ccb0e3a314c11a820b04de024a01cc0331882174400840338072018c26e80330086310c05680708087137403180330072008c0218caf1902329c28280718c12181c305894f1431010e0318091006600e402183a90c12181c30580d300da198c855807100ee02cc290845700f628644ff89f506ba320c6af8c9480f718b4032407780e202441d480390066010c069806300da19ac3ac84dd0c12182c054852126e600442e28c8f197e14144a7856480e302441d480390066010c069806300da19ac3ac865b0cc642ac26e83e7191632ec2828071199a01dc03d80830b8a335c41191950ace07a465140838c12181c61380b101de3f9c651407b875214849b985630b8a335a03bc03909ba322c03186090c0e326c05985211abd01c601c84dd1916018c0198cbb0a0a02441d4815f0c1217cc303863b07da109c62a80e10e1a15ba019c03300c602441e880e100e202240af80c48067028404180950072018c04883d100f602d405c8c85189600cc03b40b98c76008c31f82350c12182c3e183a90c0e00dc9b086650cde01dc627820b225a058c64f811b098e319203bc6090c0e01dc3b440b58072018c01186090c0e32a4640803700ee072a050c4570121020e04a8091075200e401180a1080a105c2128c871956020c62840a180c602441e880710112057c0508095007202441d480b50072046c31d80230c7e08d430486070172024c62540b98072046c3038b18816b01ec0118163016a321c6558c510d6e43ac89640b58c7a182431f860b06861dec0bf40958072018c04883d100e2022431e86090c7e182c04a8c3f06861c7420b877b02fe02d2044c5f30be209742a18088812b018c0af80a1012a02441e88c3d007230d40118c390752018c3048607185e02d40b1912d0ce21c0c03b8dc6816b30d40118c39185e082c31d863f046a182430587c30c0e327c08d84c71861025604883d1187a0cfc21f8039186a008c61c80710752018c2028425185e0254338866d0e061be47a38dc707f2311c29085671e7902460488062815f0f0c1e38c42815b30d42828c3a81530224031407180c618242f985f10c0e01c2012cc8d004632c4304863f0c0e18ec11a8c5701260094202809480c7018c31e863f0c76311463f813f029604cc2ad8cb321f631d2050c0e1018902360118ca9196a1dbc6274081822231bc0404083842e025203dc02301a603246264063804618fc199404380f630ec0218c348073023405680830c1217cc2f880390142018c0578549045202a462c40af815a022630486070165018e04180ad0072028430485f30be2181c0318c3d186208a42a48089186d028601186090be617c4303860b0166) (ReplayFast.packedGroup 6 0x968d3804b0b32001c2fe80250c9a0e82025c405000e029c0008237009600e418182fd0d86024c13a81110bf203ac2ec84450b05012e07e800d07e6001c05380010096188407591f901fd012e006800700961b0c07583f30201012e32884050ace0ffc0068007014e18dc000811106b20fcc20281bf009e3d747d38c6f0ea2018c7b1871707064a9c02583b71a850406053800101ff04448f4884081fb1664181801b220a09cc13493510afa47b42348259018900060008a18802b000400a40fb80022732018c001006100ee000803a80ff000403f40f5800207fa079c001041d03be0008a2481db000428740eb8002287a074c0011509039e000922681cb000410340dd80024baa06ac0011161034e0008be081a3000460740cf80022d6a065c00115ad03260008b0c818f000453240c180022afa05fc001178102f600088ac8173000448640b78002258205ac001131102c6000891c815f000454940ad80021ffa054c00114d902860008b4c813f0004527409d80022db204dc00115ed025e0008b52812b00044a440918002275a046c00113e902160008a7480f300045044073800228e2033c00113450196000893080af00044bc405580022502024c00112dd010e00081592492286201fc4d10086376404f85a0807300045114037a0c64142016c001010a057c12a8876801748bc0054027807e044200fc30509ae023200dc4d10342006c2e480d704d609c48a280c48037001c00d801f013a451416c8027115e03b2013c01b044a020200fc4d10042089401b401b89a20c14452875b0a6a006c093801f0de21cd416c8066803f0c1426881231bb1006e003801905d20c1426880a100ca0dfc29a875b114a1cd41778127138d005e3d39098802b1b843288a1f0b462542004c59f099e00da003d06f098204449a2801f000e0ecc003801f001241bc9a284c1097a00541d2839f072200b400d91d1037a4a0c08884f907b204f41544007a0de13042258007061a4202003d06f098238c400f8009268a044425e801500ba012401c908d0a16005c00d802707fa05dc003891713f62452024d06f0982363a01cc04900720efc1d58e0f1ece082c7d14039816a00e41da8e0904163d82024c04900aa0ebc7cd8f5f0416381a02acfa91ed2082c70b40499c1a3e841058f64803f41bc26084bd001240e4093867905924d14759808a801341bc26c9345098212f400a829d001202fc186801f00923b9c9c780552032190c43c40558092002405f906f097a4d14260829d04860c741cb4049803e002483784bd268a130426c8111002a0124809842d217e2562024c0bf0222186c32185910f26057402490970806006c03983b28093045c088855f07de005c00d8127073e0a2200fc009017e41bc25e934509820a7426c801f0092190c2f780b08093007c8379345098204446e69013212e38c41d9401fa0de136400f40358a1221aa004d06f097a4d14260829d09b2186c0628009013e015c03c80e522ba36e41a1804902ee02a47b8909f09da00d2024c0550a0213b40244057813e10bc6cb81a323a216442014009a0de12f408b84d9268a1304088805701220b240044091822e088405740579d6642343c7855f00360254201400984420022028c1b1052d00e67ad820b1c05009e34c90870d3a056a00ad06f002a130402e84dd0982009c1d28c6f26ba0054260809b004f12f400a802709a20c1c01c9314804f005401384d90071009e00a861b097a025c2608111004e0ecc1bf8057070a133c2cf818c804f12f408b8015098204441d985130116186c03e401580a209c4837805109b2130408884bd01220054013844b073e01ec1c0899c81230c3406240518c360144115855120de024402884dd01d1024602880ad006e1304846801b00a2005c25e847d017e186c3219099012102d67ce83b51f2d014683784d900a102be05790270c2633ea057c56919fd014603d825720de02d42608e31097a1374057805106fe167497d40af82220ecc1c88117022202bc5bd84f907b2088409e8e4a816b130471884bd1166027408e837f09ba02c626080af12ca0312057c97d022102b63208b5e815305dc843909f0d3e0e12031c47909ea018a005c00b248d028e00581aa8143002c07f409780160eb204ac00b1515024e00580d08123002c520408d80163e0a044c00b0cf9020e00585108103002c569407d801602f203dc00b1bb901de00585aa80e3002c1a6406d80160af2031c00b1a0d016e00591d680a7002c5f74049801603d2021c00b213900f600588da8073002c76540378016409201ac00b0c0900ce005864680632b5c0838978805f1dfc093847b092d009617c806a803f002c03c8ad28033002c802400d803241bc25e89f7004a0ba4006811106ae26c4017802502220a4c13e89c2801b27b400f80190dda0032017d171003100962e480188047155c088401f83ae006200ec08f00390036006801980022842006d171000228444d8800d20de12f42e48111094a006458b897117ae2fec13e82e9014e15841ad8bf68033006496089c2803341bc25e89f6801b16fc0eb400b8016182431f863b001a01240df81b5033608c2006c00d020a0004303860b1492002c852931a801b002c31e863f0c1607b431d80230c7e003411a80010c12181c017400da14a002e0058023113a)) (q (ReplayFast.packedGroup 6 0xba4011801d002a011c013800e8047008c00e80150042436436886d90d2a009c002848b001a007401580b9005201bc2398084805702dc05580be8053008400682470171009e01082db0c4216dc1f884f312060c2424481e10146162a011c01d05b600540068027000a18841f889030612032c05780bb08e62b2c320864302a605540118064804f0084006801d0916019403f815502de032c01b8690803b007404840178012013a008c00d0b46008400880eb252a053c184803907e60ba413f8489052207943688531010900462d185a500724d9c0f086c107da003424580b9080a05542e38d270dd21bac38a87410822132c23980ec801f00142ce80270606005c116801111c207d4001800f0aa1005e002859d0606009c4708844801f0014008859d004e0c0c138822d01f20e9c0078363046a02640b3801b1ab623840fa815d07fa005c1578117006a204200bc2711ab60b341d3800502ce006c0468047002e193c3608038804f00142ce8303046e000c0068047035a006c0b380eb00420c94174829700a6037404686d11a9a418c01c8e6300510046075801100b600142ce8303046e000c02381a1001a006c01084db004e11d4015804c804f0c0c013884504d605b473185bd234d009e19b8333059a193c013805280b700142ce801b031d0016002800900b5001600080b300b603ac2728021011a003402e82670009017600682ad007203cc709807880b7008400080eb09ca02cc0278f230ea61b6c02ac04f0002019c023805d052a09f402d404180061942011c02302f5005e010800d21320fcc00b86d120c60154264804100ad01760d8915900a10156010800d213219a46fe8016805b0004174802101f60034239827d22a6186436886dd1a92195c83b80eb09ce00b2029c0b5013a234406840458162027c4688084806701842e685cf1186115c08b8e6a802f005c148403185d2045c26187231ce500be001883b117e0312016c5f5007100ae17e831524fa08ba014c00d0606131442283ed16860cca010c02100520882011c30509a20b640114029800e041498d802901be035a014c105002a13441828179263600ac0148805214a078c0974029860a4c6c26880230b921344182802909ba22940bc8805228a1f3c16b8631005a4d1c1d2808a805b0774029825b011217fc038913880570054182801b00420ccc13c808100064cba014c30500520ccc98d849f09a20c140bc808108520114402814280534c6c24f80e1228a22bc2ba906f05b1008600a802080470cdc01980df044a1612010c02b020a008c98d8021032e006c07840238056008c378810500520394094812f2536017412087eb066e221c01840298056008c082808f0636469c31180690de213341a580f7005209740ec89030a6e0e3403e802d018a0cd4071812e8057041437880550046133426e8063024e2014094802b056e00bc1cf929b00d604fc02f807d00da361a02fc13f05660adc082807d00da364469683fb1a9e036421d81650302017c867406d80221cd427580ea80d74a6c0358f351e86020c69c406b80d602840538d3c80d734d40498f3880c7041402a84dd0046018c86185fb0c0601c403582e700da0aa404d80a91a6901b609f812b1a1e02a4688406b8046041403190c30c0617ec03885ff0de2015426e805d1c624c6c072851b00d6000409580611dae3ba40548ede80d7146c00080611e863cc40548f3880c7008c94d8105004631bc02a84dd05ce13e404980a71a7d0156266849909c242249cd81428047041426684950976416c23d84e1024e0f7c011813680631bc400080f5020a00c417484cd05a20cd401e8309063a0c6c0ae806b025205840978e3100c2030c032809500aa160436f86a8804f3a3473785cb1d21008e0138da90045009e031837100da0b64013406d8046049428a832a80c7018c2dd802280c7005439a402789ba009a011c02306e2118c00380b28047001c031401180460042031c0eb0aee008c178402785d2422401380631ad6020c9b48fb280c70ba4844802700c601b49b48d64804f0ba401390891ada02f40a88fbc817b0ba48448d6d017a3ca2013c2e918de009a05ec491027e39d205dc1730147028c1fe40a987560442053c3b5022102861db811081370f040884093879a0442041c3bd022101b61dc811080c70f3c08840618aba044202dc0690421013600a875c809703e420c808280830554067403b818e028406080258362435c36b86d10ec61b8c13f85da802f09fc13e809a802b005403687ad043215f443d813901be169a00ac0fd000e029c00082190072139c00a800d0b7e02f406080c7017e005c050803b004a01a40204025814209fc23981b1017a139c06486190e1e067c35e86e707ea083438982e31a2a03340c48060802f001c00a80d5002d00562028025000600542c685b101b60a7c2c380fd062e016a00ac025000e029c000800d080a00e427383f301ce131439e873f0e161ca438a876322760054088804d17760c2c20992a71f4e03ac1e48209034a35ec0544015801a001c01c8025002a029c000804b0cee0012025c46302be1e9c2ef4015800e003401c80250006039c3278014804b003400380a7000200942d185b30b6203ac01c83f3165a1d843858bbb0d860442012c0070096166432180250ca220dc05d81e30fc5) (q (ReplayFast.packedGroup 4 0x13c000801511861cd46ea87530db6139c02a4009801e000c461844d000b0014001800f0b362be42698377050e17fc2fc800b0a3d001600a80048007011c0048023001a000c17480cf01a6029402b40098012003a001c00f0006002600c801b00320054256801f060a451401f802e8007003c0018457001a037400882e900b2045c0048023002e0ce400e80490f96025a00bc00f001200341748023008a00540298001002e001401681bf00a2240c72d86d7007217341d14023801e133c00a803d0096166c002401d8c86003c22b800d099e0ba400a91af104e481c395872f07da17ac3a786db0dee30841f18433052e000406f835501d200cc28340038022130c00e80590062045c001800f099e130c382845f0aa2002441b82d906de0104047814302ba049c4768f4104a601d200ec00f0e0a117c1829145005d006e03b80428023003c25282330e45003e00a80ef0022011c00780390606007400680210036023405c80ad049621148d6401185d2008c0078039002200e4023801d03ca008400690d909121b5c184876306f203ac94a85a31ff60232008c021001a007403980c7002243641f986d70da21d8c831856b0bd21312011c01d05b6003c01c801500021684174800d0042001404086210076008c039824b0161008e0128046801f) (ReplayFast.packedGroup 1 0x1c0018005001e0024000862109d612b42cd80870025000601080090072003c00184d300f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30030 : (runProg 6 (evenMask 217) (s30030,get4 s30030 0) p30030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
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
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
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
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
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
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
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
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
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
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h90 h96 h111 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4196,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1075,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1075,Z1075⟩,⟨(R Z1922 u109 109),(R Z5804 u107 107),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2962 121),Z7003,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4476,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z5307,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6358,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,(R Z7150 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4911 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1536 126),Z5448,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2563,Z6748,Z2563,Z2563⟩,⟨Z3644,(R Z7318 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),Z5044,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1760,(R Z5664 u109 109),Z1760,Z1760⟩,⟨Z2764,Z6863,Z2764,Z2764⟩,⟨Z3858,(R Z7650 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4266 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,(R (R Z5187 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1961,Z5855,Z1961,Z1961⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7043,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z289,(R Z4524 u109 109),Z289,Z289⟩,⟨Z1363,(R Z5336 u90 90),Z1363,Z1363⟩,⟨Z2213,Z6450,Z2213,Z2213⟩,⟨Z3491,(R Z7194 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z503 12),(R Z4938 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u127 Z1592 127),(R Z5485 u109 109),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2613,Z6769,Z2613,Z2613⟩,⟨Z3694,(R Z7417 u80 80),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5070 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u103 103),(R Z5685 u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2821,Z6890,Z2821,Z2821⟩,⟨(R Z4060 u90 90),Z7713,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z5219,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6010,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3207 126),Z7064,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4575,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R (R Z5373 u90 90) u107 107),Z1388,Z1388⟩,⟨(R u112 Z2285 112),Z6630,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3533,(R Z7246 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u12 Z558 12),Z4964,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1689 65),Z5529,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6799,Z2659,Z2659⟩,⟨Z3739,(R Z7478 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5092 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,(R Z5723 u107 107),Z1831,Z1831⟩,⟨(R u64 Z2883 64),Z6919,(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨Z4112,Z7770,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4383,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨Z2072,Z6126,Z2072,Z2072⟩,⟨Z3341,Z7101,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z364 71),(R Z4640 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1464,(R Z5403 u90 90),Z1464,Z1464⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z6716 u80 80),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨Z3579,Z7278,Z3579,Z3579⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5010,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1740,Z5572,Z1740,Z1740⟩,⟨Z2683,(R Z6837 u116 116),Z2683,Z2683⟩,⟨Z3805,(R Z7544 u116 116),Z3805,Z3805⟩⟩,⟨⟨Z1023,(R (R Z5132 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1859,(R Z5759 u107 107),Z1859,Z1859⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6941 u80 80),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7828 u116 116),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4211,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1082,Z1082⟩,⟨Z1928,(R Z5809 u107 107),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7014 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4490,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5315 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6382,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4916 u20 20) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R (R Z2582 u54 54) u58 58),Z6753,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3651,Z7337,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),Z5054,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z5669,Z1764,Z1764⟩,⟨(R Z2770 u125 125),Z6869,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3862,Z7667,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4279 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R Z5196 u90 90),Z1121,Z1121⟩,⟨Z1966,Z5863,Z1966,Z1966⟩,⟨(R u64 Z3088 64),Z7048,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z295,Z4543,Z295,Z295⟩,⟨Z1369,(R Z5353 u90 90),Z1369,Z1369⟩,⟨Z2245,Z6506,Z2245,Z2245⟩,⟨Z3501,(R Z7198 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R Z4943 u90 90) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u96 Z1634 96),Z5497,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2623,Z6774,Z2623,Z2623⟩,⟨Z3710,(R (R Z7451 u80 80) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨Z2848,Z6894,Z2848,Z2848⟩,⟨Z4074,(R Z7725 u116 116),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4331,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R Z5227 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2033,Z6030,Z2033,Z2033⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7073 u80 80),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4583,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R Z5379 u90 90),Z1392,Z1392⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6650,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3547,(R Z7255 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z562 12),Z4977,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u65 Z1698 65),Z5536,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),Z6806,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3775,Z7506,Z3775,Z3775⟩⟩,⟨⟨Z917,(R (R Z5098 u20 20) u84 84),Z917,Z917⟩,⟨Z1835,Z5740,Z1835,Z1835⟩,⟨(R u64 Z2887 64),Z6924,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7792 u116 116),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4392 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5273,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u112 Z2076 112),Z6154,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩,⟨⟨(R Z386 u80 80),Z4684,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1475,(R Z5409 u90 90),Z1475,Z1475⟩,⟨(R u57 Z2518 57),Z6725,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z7285 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z657,Z5016,Z657,Z657⟩,⟨Z1746,Z5581,Z1746,Z1746⟩,⟨Z2735,Z6843,Z2735,Z2735⟩,⟨Z3821,(R Z7559 u116 116),Z3821,Z3821⟩⟩,⟨⟨Z1046,(R (R Z5136 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z1869 u116 116),Z5776,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2945 57),Z6959,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4223 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5825 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7022,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z268,Z4496,Z268,Z268⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5324 u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2177,Z6402,Z2177,Z2177⟩,⟨Z3451,(R Z7172 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z484,Z4922,Z484,Z484⟩,⟨(R Z1579 u63 63),Z5468,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2593,Z6757,Z2593,Z2593⟩,⟨Z3671,(R Z7360 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z811,(R (R Z5061 u20 20) u84 84),Z811,Z811⟩,⟨Z1776,(R Z5675 u107 107),Z1776,Z1776⟩,⟨(R u126 Z2806 126),(R Z6876 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3868,Z7691,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,(R Z4291 u90 90),Z35,Z35⟩,⟨Z1126,(R (R Z5200 u90 90) u109 109),Z1126,Z1126⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨Z3107,Z7056,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z304 7),Z4548,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1374,(R Z5358 u90 90),Z1374,Z1374⟩,⟨(R u12 Z2252 12),(R Z6526 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3517,Z7221,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z550 12),(R Z4950 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5506,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2632,(R Z6783 u80 80),Z2632,Z2632⟩,⟨Z3716,(R (R Z7466 u80 80) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z882,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z882,Z882⟩,⟨Z1822,Z5702,Z1822,Z1822⟩,⟨(R u127 Z2853 127),(R Z6899 u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨Z4084,Z7749,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4347,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z5247,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,Z6078,Z2053,Z2053⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7077 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4610 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1398,(R (R Z5385 u90 90) u107 107),Z1398,Z1398⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6682 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3563,Z7265,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z566 12),(R Z4994 u109 109),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u65 Z1704 65),Z5548,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6819,Z2668,Z2668⟩,⟨Z3782,Z7518,Z3782,Z3782⟩⟩,⟨⟨Z943,(R (R Z5109 u20 20) u84 84),Z943,Z943⟩,⟨Z1845,Z5747,Z1845,Z1845⟩,⟨Z2897,Z6928,Z2897,Z2897⟩,⟨(R (R Z4132 u20 20) u84 84),Z7803,(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4410,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u96 Z1222 96),(R Z5281 u107 107),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2089 57),Z6214,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,Z7131,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),Z4711,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,Z5421,Z1487,Z1487⟩,⟨(R u121 Z2542 121),(R Z6733 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R Z7297 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z684,(R (R Z5021 u107 107) u109 109),Z684,Z684⟩,⟨Z1752,(R Z5654 u107 107),Z1752,Z1752⟩,⟨(R (R Z2744 u54 54) u61 61),Z6851,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,Z7591,Z3830,Z3830⟩⟩,⟨⟨Z1056,(R (R Z5143 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1876,Z5783,Z1876,Z1876⟩,⟨(R u121 Z2949 121),Z6978,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4174 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4244,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,(R (R Z5181 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1952,(R Z5832 u109 109),Z1952,Z1952⟩,⟨(R u57 Z3034 57),(R Z7032 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z285,Z4502,Z285,Z285⟩,⟨Z1341,(R Z5330 u90 90),Z1341,Z1341⟩,⟨Z2188,Z6430,Z2188,Z2188⟩,⟨Z3470,Z7182,Z3470,Z3470⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4933,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u96 Z1584 96),(R Z5476 u107 107),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2608 u116 116),(R Z6762 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3679,(R Z7390 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R Z5681 u109 109),Z1790,Z1790⟩,⟨(R u126 Z2813 126),(R Z6886 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4050 u20 20) u84 84),Z7706,(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4301 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z5206 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z5986,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3121 u116 116),Z7060,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4566,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1378,(R Z5367 u90 90),Z1378,Z1378⟩,⟨(R u12 Z2262 12),Z6610,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3524,(R Z7236 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z554 12),(R Z4957 u107 107),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1659,(R Z5524 u109 109),Z1659,Z1659⟩,⟨Z2655,(R Z6788 u80 80),Z2655,Z2655⟩,⟨Z3733,(R (R Z7472 u80 80) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z897,(R (R (R Z5085 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨Z1826,(R Z5709 u109 109),Z1826,Z1826⟩,⟨(R u127 Z2866 127),Z6911,(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z4104,(R Z7757 u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨(R u71 Z1171 71),Z5252,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2068,Z6102,Z2068,Z2068⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z343 7),(R Z4635 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5391 u90 90) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6710 u116 116),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3569,Z7272,Z3569,Z3569⟩⟩,⟨⟨Z631,Z4999,Z631,Z631⟩,⟨Z1724,(R Z5556 u107 107),Z1724,Z1724⟩,⟨Z2674,(R Z6827 u116 116),Z2674,Z2674⟩,⟨Z3799,Z7533,Z3799,Z3799⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5127 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1851,(R Z5755 u107 107),Z1851,Z1851⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6937 u80 80),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,⟨(R (R Z4147 u20 20) u84 84),(R Z7813 u116 116),(R (R Z4147 u20 20) u84 84),(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z194,Z4470,Z194,Z194⟩,⟨(R Z1231 u84 84),(R Z5290 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),(R Z6322 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7141,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4904 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u125 125),Z5443,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2550 121),Z6742,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z7301 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z701 u80 80),(R Z5027 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1756,Z5659,Z1756,Z1756⟩,⟨Z2755,Z6857,Z2755,Z2755⟩,⟨Z3839,Z7637,Z3839,Z3839⟩⟩,⟨⟨Z1070,(R (R Z5151 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1894,(R (R Z5791 u107 107) u109 109),Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z6990 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4180 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z5805 u107 107),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u121 Z2963 121),Z7009,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),Z5308,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6370,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3390,Z7153,Z3390,Z3390⟩⟩,⟨⟨Z436,(R (R (R Z4912 u20 20) u84 84) u107 107),Z436,Z436⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5449,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2570,(R Z6749 u80 80),Z2570,Z2570⟩,⟨Z3645,Z7320,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),Z5047,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,Z5666,Z1761,Z1761⟩,⟨(R Z2766 u125 125),Z6864,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3859,Z7654,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4272 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,(R (R Z5188 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1962,Z5857,Z1962,Z1962⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7045,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z292,Z4531,Z292,Z292⟩,⟨Z1364,(R Z5337 u90 90),Z1364,Z1364⟩,⟨(R Z2215 u47 47),Z6478,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3495,(R Z7195 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z519,(R Z4940 u90 90),Z519,Z519⟩,⟨(R u127 Z1594 127),(R Z5486 u109 109),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2618,Z6770,Z2618,Z2618⟩,⟨Z3696,(R Z7428 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5071 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),Z5693,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,Z6891,Z2825,Z2825⟩,⟨Z4063,(R Z7716 u116 116),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4316,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z6014,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),(R Z7069 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4578,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,(R (R Z5374 u90 90) u109 109),Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u107 107),Z6634,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3534,Z7249,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z559 12),Z4969,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1692 65),Z5530,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),Z6800,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3741,(R (R Z7481 u80 80) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1832,(R Z5729 u109 109),Z1832,Z1832⟩,⟨Z2884,Z6920,Z2884,Z2884⟩,⟨Z4116,(R Z7774 u116 116),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5265,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u112 Z2073 112),Z6130,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R Z4644 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5404 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z6717,Z2507,Z2507⟩,⟨Z3589,Z7279,Z3589,Z3589⟩⟩,⟨⟨Z652,(R Z5012 u107 107),Z652,Z652⟩,⟨Z1741,Z5573,Z1741,Z1741⟩,⟨(R Z2689 u20 20),Z6839,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3806,Z7546,Z3806,Z3806⟩⟩,⟨⟨Z1025,(R (R Z5133 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1862,(R Z5762 u109 109),Z1862,Z1862⟩,⟨(R u57 Z2939 57),Z6953,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4158 u20 20) u84 84) u109 109),(R Z7844 u116 116),(R (R (R Z4158 u20 20) u84 84) u109 109),(R (R (R Z4158 u20 20) u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4216,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1088,Z1088⟩,⟨Z1931,(R Z5811 u107 107),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7016,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,Z4491,Z247,Z247⟩,⟨(R u121 Z1280 121),(R (R Z5318 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6386,Z2164,Z2164⟩,⟨Z3443,(R Z7161 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4918 u20 20) u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1574 u32 32),Z5461,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6754,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3661,(R Z7341 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨(R Z2771 u125 125),Z6870,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3863,Z7673,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4280 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R Z5197 u90 90),Z1123,Z1123⟩,⟨Z1969,Z5866,Z1969,Z1969⟩,⟨(R u64 Z3089 64),Z7049,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z296,Z4544,Z296,Z296⟩,⟨Z1370,(R (R Z5354 u90 90) u107 107),Z1370,Z1370⟩,⟨(R u12 Z2246 12),Z6510,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3503,(R (R Z7200 u80 80) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z547 12),(R Z4946 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u96 Z1637 96),Z5500,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2626,Z6775,Z2626,Z2626⟩,⟨Z3712,(R Z7455 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z859,(R (R (R Z5077 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1819,Z5698,Z1819,Z1819⟩,⟨(R Z2850 u63 63),Z6895,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4076,(R Z7728 u116 116),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),Z5231,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2036,Z6046,Z2036,Z2036⟩,⟨(R u127 Z3255 127),(R Z7074 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4584,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R Z5380 u90 90),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z6654,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3548,Z7259,Z3548,Z3548⟩⟩,⟨⟨(R u12 Z563 12),Z4991,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u65 Z1700 65),Z5539,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z6812,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3776,Z7508,Z3776,Z3776⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5099 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,Z5741,Z1836,Z1836⟩,⟨Z2888,Z6925,Z2888,Z2888⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),Z7798,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4399,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u96 Z1210 96),Z5274,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2079 u103 103),(R Z6162 u116 116),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩,⟨⟨Z387,Z4687,Z387,Z387⟩,⟨Z1481,(R Z5413 u90 90),Z1481,Z1481⟩,⟨(R u121 Z2535 121),Z6727,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z7288 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z663,Z5017,Z663,Z663⟩,⟨Z1749,Z5582,Z1749,Z1749⟩,⟨(R (R Z2740 u54 54) u61 61),Z6844,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3823,(R Z7562 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z1047,(R (R Z5138 u20 20) u84 84),Z1047,Z1047⟩,⟨(R Z1870 u116 116),Z5777,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2946 57),Z6965,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4224 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5178 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5826 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z7023,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z269,Z4498,Z269,Z269⟩,⟨(R Z1312 u58 58),(R Z5325 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2183,Z6406,Z2183,Z2183⟩,⟨Z3454,(R Z7173 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4925,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u96 Z1580 96),Z5470,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2596,Z6758,Z2596,Z2596⟩,⟨Z3674,Z7364,Z3674,Z3674⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5062 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5676 u107 107),Z1787,Z1787⟩,⟨(R u126 Z2807 126),(R Z6879 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3875,(R Z7695 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4297 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z5202 u90 90),Z1127,Z1127⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨(R (R Z3118 u116 116) u128 128),Z7057,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4554 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1375,(R Z5359 u90 90),Z1375,Z1375⟩,⟨Z2256,(R Z6562 u116 116),Z2256,Z2256⟩,⟨Z3519,Z7228,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z551 12),Z4952,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5521,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2634,(R Z6785 u80 80),Z2634,Z2634⟩,⟨Z3718,(R Z7468 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z883,(R (R (R Z5082 u20 20) u84 84) u90 90),Z883,Z883⟩,⟨Z1823,Z5703,Z1823,Z1823⟩,⟨(R u127 Z2856 127),Z6900,(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨(R Z4088 u107 107),Z7750,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4356,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),Z5248,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u48 48),Z6082,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7078 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4612 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u12 Z1404 12),(R (R Z5386 u90 90) u107 107),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u126 Z2391 126),Z6686,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z7266,Z3564,Z3564⟩⟩,⟨⟨Z599,Z4996,Z599,Z599⟩,⟨Z1706,Z5549,Z1706,Z1706⟩,⟨Z2669,Z6822,Z2669,Z2669⟩,⟨Z3783,(R Z7520 u116 116),Z3783,Z3783⟩⟩,⟨⟨Z958,(R (R Z5110 u20 20) u84 84),Z958,Z958⟩,⟨Z1846,Z5748,Z1846,Z1846⟩,⟨(R u64 Z2898 64),(R Z6930 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨(R (R Z4136 u20 20) u84 84),(R Z7806 u116 116),(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4411,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 Z1223 96),(R Z5282 u107 107),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2095 57),Z6218,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,Z7133,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),Z4712,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1495 u125 125),Z5425,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2544 121),Z6738,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,(R Z7298 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z695,(R Z5023 u107 107),Z695,Z695⟩,⟨Z1753,(R Z5655 u109 109),Z1753,Z1753⟩,⟨(R Z2745 u61 61),Z6852,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3833,Z7599,Z3833,Z3833⟩⟩,⟨⟨Z1058,(R (R Z5145 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1879,Z5784,Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z6980 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,(R (R Z5183 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1955,(R Z5833 u109 109),Z1955,Z1955⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7037,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z286,Z4507,Z286,Z286⟩,⟨Z1346,(R (R Z5331 u90 90) u107 107),Z1346,Z1346⟩,⟨Z2198,Z6434,Z2198,Z2198⟩,⟨Z3472,Z7184,Z3472,Z3472⟩⟩,⟨⟨(R Z491 u90 90),Z4934,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5478 u107 107),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R Z2610 u116 116),Z6763,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3689,(R Z7393 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5067 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z5682 u109 109),Z1791,Z1791⟩,⟨(R u126 Z2815 126),Z6887,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7707,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4302 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),Z5210,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z5998,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),Z7061,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4567,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1381,(R Z5369 u90 90),Z1381,Z1381⟩,⟨(R u112 Z2279 112),Z6614,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3527,Z7241,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z555 12),Z4961,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1663 1),Z5526,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R Z6789 u80 80),Z2656,Z2656⟩,⟨Z3735,(R Z7474 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z909,(R (R (R Z5086 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨Z1827,Z5714,Z1827,Z1827⟩,⟨(R u127 Z2869 127),Z6912,(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z4108,(R Z7761 u116 116),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4374,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z5253,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z6106,Z2069,Z2069⟩,⟨Z3326,Z7090,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R Z4636 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1447,(R (R Z5393 u90 90) u109 109),Z1447,Z1447⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6713,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3570,Z7273,Z3570,Z3570⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5000,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1726,(R Z5557 u107 107),Z1726,Z1726⟩,⟨Z2677,Z6832,Z2677,Z2677⟩,⟨Z3800,Z7539,Z3800,Z3800⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5128 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1853,(R Z5756 u107 107),Z1853,Z1853⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6938 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4148 u20 20) u84 84),Z7814,(R (R Z4148 u20 20) u84 84),(R (R Z4148 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4472,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5300,Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z6326 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R Z7143 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1499 u125 125),Z5444,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2551 121),Z6743,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,(R Z7302 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R Z702 u80 80),(R Z5030 u109 109),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1757,Z5660,Z1757,Z1757⟩,⟨Z2757,Z6858,Z2757,Z2757⟩,⟨Z3840,Z7639,Z3840,Z3840⟩⟩,⟨⟨Z1072,(R (R Z5152 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1903,(R (R Z5793 u107 107) u109 109),Z1903,Z1903⟩,⟨(R u121 Z2956 121),Z6994,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4207,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨Z1924,(R Z5807 u107 107),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),Z7010,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),Z6374,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3425,Z7154,Z3425,Z3425⟩⟩,⟨⟨Z440,(R (R (R Z4913 u20 20) u84 84) u109 109),Z440,Z440⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5450,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2576,Z6750,Z2576,Z2576⟩,⟨Z3647,Z7326,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),Z5048,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1762,Z5667,Z1762,Z1762⟩,⟨(R Z2767 u125 125),Z6865,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3860,Z7661,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4275 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R (R Z5190 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1963,Z5858,Z1963,Z1963⟩,⟨(R u121 Z3059 121),Z7046,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z293,Z4539,Z293,Z293⟩,⟨Z1365,(R Z5338 u90 90),Z1365,Z1365⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨Z3498,(R Z7196 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4941 u90 90),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u127 Z1597 127),Z5494,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2619,Z6772,Z2619,Z2619⟩,⟨Z3707,(R Z7438 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5694,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2826,Z6892,Z2826,Z2826⟩,⟨Z4064,Z7718,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4322,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),Z5223,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R Z6022 u116 116),Z2030,Z2030⟩,⟨(R u126 Z3209 126),(R Z7070 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4579,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1390,(R Z5376 u90 90),Z1390,Z1390⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6638,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3545,Z7251,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z560 12),(R Z4970 u107 107),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1694 65),Z5532,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6802,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3756,(R (R Z7484 u80 80) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5096 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,(R Z5730 u109 109),Z1833,Z1833⟩,⟨Z2885,Z6922,Z2885,Z2885⟩,⟨(R (R Z4123 u20 20) u84 84),Z7776,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1205 u20 20),Z5266,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 Z2074 112),Z6142,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3352,Z7113,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),Z4679,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5405 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6719,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7281 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z653,(R Z5013 u109 109),Z653,Z653⟩,⟨Z1743,Z5574,Z1743,Z1743⟩,⟨(R Z2690 u20 20),Z6841,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3808,Z7547,Z3808,Z3808⟩⟩,⟨⟨Z1032,(R (R Z5134 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1867 u116 116),(R Z5765 u109 109),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2940 57),Z6955,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4218 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1937,(R Z5812 u107 107),Z1937,Z1937⟩,⟨Z3018,Z7017,Z3018,Z3018⟩⟩,⟨⟨Z263,Z4492,Z263,Z263⟩,⟨(R Z1282 u90 90),(R Z5321 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2166,(R Z6394 u116 116),Z2166,Z2166⟩,⟨Z3446,(R Z7165 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z459,(R (R Z4919 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1577 u32 32) u63 63),Z5462,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6755,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3663,Z7347,Z3663,Z3663⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5058 u20 20) u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1770,(R (R Z5672 u107 107) u109 109),Z1770,Z1770⟩,⟨(R u126 Z2800 126),Z6873,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3864,Z7674,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4283 u90 90) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z5198 u90 90),Z1124,Z1124⟩,⟨Z1971,Z5869,Z1971,Z1971⟩,⟨Z3091,(R Z7051 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z297,Z4545,Z297,Z297⟩,⟨Z1372,(R (R Z5355 u90 90) u109 109),Z1372,Z1372⟩,⟨Z2250,Z6514,Z2250,Z2250⟩,⟨Z3505,Z7209,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z548 12),(R Z4948 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u96 Z1643 96),Z5503,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2629,(R Z6777 u116 116),Z2629,Z2629⟩,⟨Z3713,(R (R Z7459 u80 80) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z864,(R (R (R Z5078 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨Z1820,Z5699,Z1820,Z1820⟩,⟨(R Z2851 u63 63),Z6896,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4080,(R Z7739 u116 116),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4336 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z5232,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z6058,Z2042,Z2042⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7075 u80 80),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4591 u107 107) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1394,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1394,Z1394⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6658,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3550,Z7261,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z564 12),Z4992,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1701 65),Z5540,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z6814,Z2665,Z2665⟩,⟨Z3778,(R Z7510 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5100 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,Z5744,Z1837,Z1837⟩,⟨(R u64 Z2895 64),Z6926,(R u64 Z2895 64),(R u64 Z2895 64)⟩,⟨(R (R Z4130 u20 20) u84 84),(R Z7801 u116 116),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4407,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1212,Z5275,Z1212,Z1212⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨Z3372,Z7124,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),Z4688,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,(R Z5415 u90 90),Z1484,Z1484⟩,⟨(R u121 Z2538 121),Z6731,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,(R Z7294 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5018,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1750,Z5584,Z1750,Z1750⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6846 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3824,Z7572,Z3824,Z3824⟩⟩,⟨⟨Z1049,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1049,Z1049⟩,⟨Z1871,Z5780,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6972,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4239,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R (R Z5179 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5828 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),(R Z7025 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z270,Z4499,Z270,Z270⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5328 u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2185,Z6418,Z2185,Z2185⟩,⟨Z3456,Z7176,Z3456,Z3456⟩⟩,⟨⟨(R Z488 u76 76),Z4926,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1581 96),Z5471,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2605,Z6759,Z2605,Z2605⟩,⟨Z3675,(R Z7375 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5063 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5677 u107 107),Z1788,Z1788⟩,⟨(R u126 Z2809 126),Z6884,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3881,Z7699,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4298 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z5204 u90 90),Z1128,Z1128⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R (R Z3119 u116 116) u128 128),Z7058,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4558 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1376,(R Z5360 u90 90),Z1376,Z1376⟩,⟨(R u12 Z2257 12),Z6574,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3521,Z7232,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z552 12),Z4954,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5522,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2651,(R Z6786 u80 80),Z2651,Z2651⟩,⟨Z3719,(R Z7469 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1824,Z5705,Z1824,Z1824⟩,⟨(R u127 Z2860 127),Z6901,(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z4100,(R Z7752 u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4358,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5249 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u48 48),Z6086,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3318,(R (R Z7080 u80 80) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z341 7),(R Z4616 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u12 Z1410 12),(R (R Z5387 u90 90) u107 107),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 Z2393 126),(R Z6694 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z7267,Z3566,Z3566⟩⟩,⟨⟨Z609,Z4997,Z609,Z609⟩,⟨Z1712,(R Z5553 u107 107),Z1712,Z1712⟩,⟨Z2671,Z6823,Z2671,Z2671⟩,⟨Z3786,Z7525,Z3786,Z3786⟩⟩,⟨⟨Z961,(R (R Z5112 u20 20) u84 84),Z961,Z961⟩,⟨Z1848,Z5750,Z1848,Z1848⟩,⟨Z2908,(R Z6934 u80 80),Z2908,Z2908⟩,⟨(R (R Z4142 u20 20) u84 84),Z7807,(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4412,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1224,(R Z5283 u107 107),Z1224,Z1224⟩,⟨(R u57 Z2097 57),(R Z6226 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3378,(R Z7135 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),Z4715,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1496 u125 125),Z5428,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7299 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z696,(R Z5025 u107 107),Z696,Z696⟩,⟨Z1754,Z5657,Z1754,Z1754⟩,⟨Z2748,(R Z6854 u116 116),Z2748,Z2748⟩,⟨Z3835,Z7605,Z3835,Z3835⟩⟩,⟨⟨Z1060,(R (R Z5146 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1885,Z5786,Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z6986,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4177 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R (R Z5184 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1956,(R Z5835 u109 109),Z1956,Z1956⟩,⟨(R u121 Z3046 121),(R Z7038 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z287,Z4508,Z287,Z287⟩,⟨Z1349,(R (R Z5332 u90 90) u109 109),Z1349,Z1349⟩,⟨(R Z2210 u47 47),(R Z6442 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3473,(R Z7186 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4935,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5479 u107 107),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2611,(R Z6764 u80 80),Z2611,Z2611⟩,⟨Z3690,(R Z7405 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5068 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z5683 u109 109),Z1794,Z1794⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4054,(R Z7710 u116 116),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4303 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z5212,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z6002,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3205 126),Z7062,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,(R Z5370 u90 90),Z1384,Z1384⟩,⟨(R u112 Z2280 112),(R Z6622 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3530,Z7242,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z556 12),Z4962,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u1 Z1666 1),Z5527,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,(R (R Z6791 u80 80) u116 116),Z2657,Z2657⟩,⟨Z3737,(R Z7475 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5088 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z5715,Z1828,Z1828⟩,⟨(R Z2874 u103 103),(R Z6915 u116 116),(R Z2874 u103 103),(R Z2874 u103 103)⟩,⟨Z4110,(R Z7764 u116 116),Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z5254,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2070 112),(R Z6110 u80 80),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3328,Z7091,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z361 71),(R Z4638 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1459,(R (R Z5394 u90 90) u109 109),Z1459,Z1459⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6714,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3572,Z7274,Z3572,Z3572⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5002,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1729,(R Z5560 u109 109),Z1729,Z1729⟩,⟨Z2678,Z6833,Z2678,Z2678⟩,⟨Z3801,Z7540,Z3801,Z3801⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1855,(R Z5757 u107 107),Z1855,Z1855⟩,⟨(R Z2928 u128 128),(R Z6939 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R (R Z4150 u20 20) u84 84),(R Z7817 u116 116),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4474,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z5303,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6330 u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4906 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5445 u107 107),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2556,Z6744,Z2556,Z2556⟩,⟨Z3635,Z7310,Z3635,Z3635⟩⟩,⟨⟨Z703,(R Z5033 u109 109),Z703,Z703⟩,⟨Z1758,Z5661,Z1758,Z1758⟩,⟨Z2758,Z6859,Z2758,Z2758⟩,⟨Z3841,(R Z7641 u116 116),Z3841,Z3841⟩⟩,⟨⟨Z1073,(R (R Z5154 u20 20) u84 84),Z1073,Z1073⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5794 u107 107) u109 109),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2957 121),Z6995,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4208,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,(R (R (R Z5162 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨Z1925,(R Z5808 u107 107),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7011,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4484 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5313 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6378,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,(R Z7156 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4915 u20 20) u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 Z1546 126),Z5451,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6752,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3649,Z7333,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z716 7),Z5051,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z5668,Z1763,Z1763⟩,⟨(R Z2769 u125 125),(R Z6867 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3861,(R Z7665 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4276 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R Z5194 u90 90),Z1119,Z1119⟩,⟨Z1965,Z5860,Z1965,Z1965⟩,⟨Z3071,Z7047,Z3071,Z3071⟩⟩,⟨⟨Z294,Z4540,Z294,Z294⟩,⟨Z1368,(R Z5352 u90 90),Z1368,Z1368⟩,⟨Z2244,Z6502,Z2244,Z2244⟩,⟨Z3500,(R Z7197 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4942 u90 90),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u96 Z1633 96),Z5496,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2620,Z6773,Z2620,Z2620⟩,⟨Z3708,(R Z7447 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5695,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2831,Z6893,Z2831,Z2831⟩,⟨Z4068,Z7719,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),Z5224,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2031,Z6026,Z2031,Z2031⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7072 u80 80),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z334,Z4580,Z334,Z334⟩,⟨Z1391,(R Z5378 u90 90),Z1391,Z1391⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6646 u116 116),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3546,Z7253,Z3546,Z3546⟩⟩,⟨⟨(R u12 Z561 12),Z4976,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1695 65),(R Z5533 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),(R Z6804 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,Z7495,Z3763,Z3763⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5097 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1834,Z5738,Z1834,Z1834⟩,⟨(R u64 Z2886 64),Z6923,(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7782,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4391 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1206 u32 32),(R Z5268 u107 107),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2075,Z6150,Z2075,Z2075⟩,⟨Z3353,Z7114,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z370 71),Z4683,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5408 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6724,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z7282,Z3593,Z3593⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨Z1744,Z5578,Z1744,Z1744⟩,⟨Z2719,Z6842,Z2719,Z2719⟩,⟨Z3809,(R Z7550 u116 116),Z3809,Z3809⟩⟩,⟨⟨Z1044,(R (R Z5135 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1868 u116 116),(R Z5766 u109 109),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2941 57),(R Z6957 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4220 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5169 u20 20) u84 84) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5814 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z7020 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z267,Z4494,Z267,Z267⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5322 u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2171,Z6398,Z2171,Z2171⟩,⟨Z3447,(R Z7168 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z473,(R Z4921 u90 90),Z473,Z473⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5464 u107 107),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2592,Z6756,Z2592,Z2592⟩,⟨Z3665,Z7356,Z3665,Z3665⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R Z5059 u20 20) u84 84),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1773,(R Z5674 u107 107),Z1773,Z1773⟩,⟨(R u126 Z2803 126),Z6874,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3866,(R Z7683 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4284 u90 90) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R (R Z5199 u90 90) u107 107),Z1125,Z1125⟩,⟨Z1972,Z5954,Z1972,Z1972⟩,⟨(R Z3095 u58 58),Z7055,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z298,Z4547,Z298,Z298⟩,⟨Z1373,(R Z5357 u90 90),Z1373,Z1373⟩,⟨(R u12 Z2251 12),Z6518,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3506,Z7211,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z549 12),(R Z4949 u90 90),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5504,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2630,(R Z6779 u80 80),Z2630,Z2630⟩,⟨Z3715,(R Z7462 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z871,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z871,Z871⟩,⟨Z1821,Z5700,Z1821,Z1821⟩,⟨Z2852,Z6897,Z2852,Z2852⟩,⟨Z4083,(R Z7746 u116 116),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4340 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),Z5233,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u48 48),Z6074,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z7076 u80 80),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4592 u107 107) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u12 Z1397 12),(R (R Z5384 u90 90) u107 107),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6666 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3551,(R Z7263 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u12 Z565 12),(R Z4993 u107 107),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u65 Z1703 65),(R Z5542 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,(R Z6816 u116 116),Z2667,Z2667⟩,⟨Z3780,Z7516,Z3780,Z3780⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5103 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1838,Z5745,Z1838,Z1838⟩,⟨(R u64 Z2896 64),Z6927,(R u64 Z2896 64),(R u64 Z2896 64)⟩,⟨(R (R Z4131 u20 20) u84 84),Z7802,(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4408,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u96 Z1217 96),(R Z5280 u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2086 57),Z6210,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,(R Z7126 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),Z4704,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,Z5419,Z1485,Z1485⟩,⟨(R u121 Z2541 121),Z6732,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R Z7295 u80 80),Z3608,Z3608⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5019,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1751,Z5653,Z1751,Z1751⟩,⟨(R (R Z2743 u54 54) u61 61),Z6850,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3825,Z7582,Z3825,Z3825⟩⟩,⟨⟨Z1054,(R (R Z5142 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1873,Z5781,Z1873,Z1873⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6976,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4243,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5180 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1951,(R Z5829 u109 109),Z1951,Z1951⟩,⟨(R u57 Z3033 57),(R Z7029 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z271,Z4500,Z271,Z271⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5329 u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2187,Z6422,Z2187,Z2187⟩,⟨Z3469,Z7178,Z3469,Z3469⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4927,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R (R Z5473 u107 107) u109 109),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R Z2607 u116 116),Z6760,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3677,(R Z7386 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,(R Z5678 u107 107),Z1789,Z1789⟩,⟨(R u126 Z2812 126),Z6885,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3907,Z7705,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4300 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z5205 u90 90),Z1129,Z1129⟩,⟨Z1976,Z5978,Z1976,Z1976⟩,⟨(R Z3120 u128 128),Z7059,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4560 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1377,(R Z5361 u90 90),Z1377,Z1377⟩,⟨(R u12 Z2258 12),Z6602,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3522,Z7234,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z553 12),Z4956,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5523 u107 107),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2652,(R Z6787 u80 80),Z2652,Z2652⟩,⟨Z3722,(R Z7470 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5084 u20 20) u84 84) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R Z5708 u107 107),Z1825,Z1825⟩,⟨(R u127 Z2862 127),Z6909,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z4102,Z7755,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4360,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z5250 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 Z2067 112),(R Z6094 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3321,Z7084,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),(R Z4627 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1427 96),(R (R Z5388 u90 90) u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2394 126),Z6698,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,(R Z7270 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z620,Z4998,Z620,Z620⟩,⟨Z1723,(R Z5555 u107 107),Z1723,Z1723⟩,⟨Z2672,Z6825,Z2672,Z2672⟩,⟨Z3793,(R Z7529 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5113 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1849,(R (R Z5753 u107 107) u109 109),Z1849,Z1849⟩,⟨Z2920,(R Z6936 u80 80),Z2920,Z2920⟩,⟨(R (R Z4146 u20 20) u84 84),(R Z7810 u116 116),(R (R Z4146 u20 20) u84 84),(R (R Z4146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4416,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 Z1228 96),(R Z5289 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2099 57),(R Z6294 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3380,Z7139,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),Z4716,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1497 u125 125),Z5429,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7300 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z699 u80 80),(R Z5026 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨Z2749,Z6856,Z2749,Z2749⟩,⟨Z3837,(R Z7610 u116 116),Z3837,Z3837⟩⟩,⟨⟨Z1067,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1067,Z1067⟩,⟨Z1893,(R (R Z5790 u107 107) u109 109),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z6988,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4179 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4256 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5185 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1957,Z5854,Z1957,Z1957⟩,⟨(R u121 Z3048 121),Z7041,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z288,Z4514,Z288,Z288⟩,⟨Z1358,(R Z5334 u90 90),Z1358,Z1358⟩,⟨(R Z2212 u47 47),Z6446,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3489,(R Z7192 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z493,(R Z4937 u90 90),Z493,Z493⟩,⟨Z1590,(R Z5482 u109 109),Z1590,Z1590⟩,⟨(R Z2612 u116 116),Z6766,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,(R (R Z7409 u80 80) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5069 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5684 u109 109),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4056,Z7712,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4304 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z5213 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z6006,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z7063,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4574,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1387,(R Z5371 u90 90),Z1387,Z1387⟩,⟨Z2282,Z6626,Z2282,Z2282⟩,⟨Z3531,Z7244,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z557 12),Z4963,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1672 1),Z5528,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6794,Z2658,Z2658⟩,⟨Z3738,(R (R Z7477 u80 80) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5090 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1830,(R Z5722 u107 107),Z1830,Z1830⟩,⟨Z2878,Z6918,Z2878,Z2878⟩,⟨Z4111,(R Z7768 u116 116),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z5255,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 Z2071 112),Z6114,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3339,(R Z7093 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z363 71),(R Z4639 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R (R Z5395 u90 90) u109 109),Z1461,Z1461⟩,⟨(R u112 Z2491 112),Z6715,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3574,(R Z7276 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z650 u109 109),Z5009,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1735,(R Z5564 u109 109),Z1735,Z1735⟩,⟨Z2680,Z6835,Z2680,Z2680⟩,⟨Z3803,Z7541,Z3803,Z3803⟩⟩,⟨⟨Z969,(R (R (R Z5130 u20 20) u84 84) u109 109),Z969,Z969⟩,⟨Z1857,(R Z5758 u107 107),Z1857,Z1857⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6940 u80 80),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,⟨(R (R Z4152 u20 20) u84 84),(R Z7825 u116 116),(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4475,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z5304,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R (R Z6342 u80 80) u116 116),Z2136,Z2136⟩,⟨Z3386,Z7147,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4909 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),(R Z5446 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,(R Z6746 u116 116),Z2560,Z2560⟩,⟨Z3642,Z7314,Z3642,Z3642⟩⟩,⟨⟨(R Z704 u80 80),Z5042,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1759,(R Z5663 u107 107),Z1759,Z1759⟩,⟨Z2761,(R Z6861 u116 116),Z2761,Z2761⟩,⟨Z3854,Z7646,Z3854,Z3854⟩⟩,⟨⟨Z1074,(R (R Z5155 u20 20) u84 84),Z1074,Z1074⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5802 u107 107),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R u121 Z2961 121),(R Z6999 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30030 ok30030)
