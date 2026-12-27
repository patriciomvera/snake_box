import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s29459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 117653516058668) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 1117015860944044104) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856716849) (lf 6494019610548032061466) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 1144026464867303500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437260579116744491030) (lf 981884780365168694) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136353804877976) (lf 9150666041026793046100) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712130793) (lf 7674701309857208188966) (lf 16712130793) (lf 16712130793))) (node (node (lf 100615985504407) (lf 12214288438) (lf 100615985504407) (lf 100615985504407)) (node (lf 15235326147) (lf 117653516124218) (lf 15235326147) (lf 15235326147)) (node (lf 15101321377) (lf 5534689831825006821388) (lf 15101321377) (lf 15101321377)) (lf 3244315)) (node (node (lf 10625612834976808763408) (lf 126458065109076) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8634058124478226456714) (lf 1117009263874179136) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136355080093924) (lf 8781415872393642328084) (lf 136355080093924) (lf 136355080093924)) (lf 3342673))) (node (node (node (lf 1597579) (lf 360455) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 136347495497772) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 8412670172889455689804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958515) (lf 936849888300892192) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 126454038577176) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 954863182198407222) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 9372026971011221946454) (lf 122060489244826) (lf 122060489244826)) (node (lf 14093884496544902398014) (lf 855785096081817648) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805780629) (lf 13690830906) (lf 10805780629) (lf 10805780629)) (node (lf 55531042021381) (lf 1008922871206674490) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 5682272791614206427148) (lf 15772442787) (lf 15772442787)) (lf 3309867)) (node (node (lf 3422904355) (lf 131956025983066) (lf 3422904355) (lf 3422904355)) (node (lf 112713566560397) (lf 1080989262411497536) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857655943338) (lf 7674737328758622568468) (lf 130857655943338) (lf 130857655943338)) (lf 3178845))) (node (node (node (lf 11074117765) (lf 15033171979) (lf 11074117765) (lf 11074117765)) (node (lf 7583703085) (lf 1053958868151468076) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 8486529206778466173004) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7010528450110397169700) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 963853888912949272) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 9371900852629469298742) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451415) (lf 8855473106447699329120) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326211) (lf 1044949474571059248) (lf 3326211) (lf 3326211))) (node (node (lf 981871590588432522) (lf 15033172032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1630279) (lf 1144039658134208570) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7010510422517748121612) (lf 1892455) (lf 1892455)) (lf 3277119)) (node (node (lf 15369281669) (lf 139653412798566) (lf 15369281669) (lf 15369281669)) (node (lf 14027448523) (lf 1035940071326974024) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929871) (lf 6494019608349008805910) (lf 62129856929871) (lf 62129856929871)) (lf 3359079))) (node (node (node (lf 352267) (lf 128652189450284) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 1080987063388209196) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 8412724220483030745172) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114800375) (lf 7305766427282834440228) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876933) (lf 9150666008041444212760) (lf 10268876933) (lf 10268876933)) (node (lf 139650796011678) (lf 9371972910223507357750) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202699579599) (lf 9150666053121420951658) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 127557308973136) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 16643981384) (lf 10805829783) (lf 10805829783)) (node (lf 180325276262468) (lf 131948912115776) (lf 180325276262468) (lf 180325276262468)) (node (lf 127008828350631) (lf 936849886958714892) (lf 127008828350631) (lf 127008828350631)) (lf 3293511)) (node (node (lf 19864616996) (lf 1116992771199516716) (lf 19864616996) (lf 19864616996)) (node (lf 62128917192777) (lf 1026938369496236104) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 7305766419586253045782) (lf 140203907735759) (lf 140203907735759)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 11068262641749675245580) (lf 126450682822700) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 1080989262411497544) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792527724592) (lf 127555698114586) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695889) (lf 981902375839809622) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503480342) (lf 1116992771199549494) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398278171) (lf 8634058128869695373398) (lf 51133398278171) (lf 51133398278171)) (node (lf 1040507) (lf 1044943976341749798) (lf 1040507) (lf 1040507))) (node (node (lf 963857191877664914) (lf 116560447045686) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 14161633475) (lf 126450682888250) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483)) (lf 3211553)) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388921925) (lf 1117010363385823296) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084331) (lf 7674638249566820237332) (lf 61030211084331) (lf 61030211084331)) (lf 3424597))) (node (node (node (lf 873787397950750852) (lf 12214255627) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11745452199) (lf 981896874993221676) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879364) (lf 9150539935839179931724) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974899) (lf 7674701306558673305632) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 139648178307096) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 1026920777310076982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 8855446081551400173658) (lf 6510321755) (lf 6510321755)) (node (lf 140204243271902) (lf 936849889374634032) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12416393365) (lf 15033172026) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 1144030862041055290) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426148) (lf 7453160222693544607756) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457325)) (node (node (lf 15235063971) (lf 126458870415456) (lf 15235063971) (lf 15235063971)) (node (lf 114362968211596) (lf 1080990361923141696) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315742821) (lf 6125012669280108625942) (lf 7315742821) (lf 7315742821)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 15704342539) (lf 13221798021) (lf 13221798021)) (node (lf 7583703057) (lf 981902372551442476) (lf 7583703057) (lf 7583703057)) (node (lf 14967038163) (lf 9371972922318135263308) (lf 14967038163) (lf 14967038163)) (node (lf 958549) (lf 828759099465662500) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 1080947480969412632) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 8855401025763917086774) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 9372026976508780085344) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3514795) (lf 909831590682116158) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 16107044928) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1117021358502264890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 7010528436916257636364) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440961)) (node (node (lf 3691372583) (lf 136355548954736) (lf 3691372583) (lf 3691372583)) (node (lf 13893198023) (lf 1144026463994478664) (lf 13893198023) (lf 13893198023)) (node (lf 61030076833871) (lf 7231916392896497319958) (lf 61030076833871) (lf 61030076833871)) (lf 3506535))) (node (node (node (lf 1400971) (lf 125351036928011) (lf 1400971) (lf 1400971)) (node (lf 1515699) (lf 1117018059967332396) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 9150593983432754987092) (lf 16711868629) (lf 16711868629)) (node (lf 17114783975) (lf 828759099599880230) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 589868) (lf 1237015) (lf 1237015)) (node (lf 1441187619047604256) (lf 9150666024534118629430) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918371161194654) (lf 127554087198752) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195157) (lf 1044942878440718398) (lf 3195157) (lf 3195157))) (node (node (lf 12819095707) (lf 119860458373196) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 981896874993221696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394278) (lf 7674737324360576057356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490121)) (node (node (lf 58827831894059) (lf 112155286781996) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901350691461298487312) (lf 1117010363385823304) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407411994799) (lf 7674728322658879438870) (lf 131407411994799) (lf 131407411994799)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 139646432968748) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1080990361923141704) (lf 14698586323) (lf 14698586323)) (node (lf 132506789224625) (lf 1044926383752790048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 981884780365217846) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 8486511197877514797142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007709) (lf 7674638261661448142890) (lf 1007709) (lf 1007709))) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (node (lf 55530236715075) (lf 139646433034298) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504023779) (lf 7010429357724455305228) (lf 15504023779) (lf 15504023779)) (lf 3260711)) (node (node (lf 123156108132504) (lf 126458199326806) (lf 123156108132504) (lf 123156108132504)) (node (lf 59928551710789) (lf 1117012562409111616) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288176133265261609002) (lf 936849887495585812) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 524295) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 1053954470104891436) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509764628) (lf 8265123241897275113548) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 811059) (lf 1044942876427452448) (lf 811059) (lf 811059))) (node (node (lf 1450129) (lf 819738699897421848) (lf 1450129) (lf 1450129)) (node (lf 16711622839) (lf 1116992771199664182) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 8634112174264247173210) (lf 6510321741) (lf 6510321741)) (node (lf 1148553160883421374) (lf 7453340386469849055280) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1515673) (lf 16107044922) (lf 1515673) (lf 1515673)) (node (lf 125907840311429) (lf 1026940568519524410) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 7010456379322219577356) (lf 128108474425509) (lf 128108474425509)) (lf 3424567)) (node (node (lf 12013887651) (lf 139653010145376) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 1117021358502264896) (lf 6376005711) (lf 6376005711)) (node (lf 7584194637) (lf 6125039690877872898070) (lf 7584194637) (lf 7584194637)) (lf 3490145))) (node (node (node (lf 10268844165) (lf 17046683659) (lf 10268844165) (lf 10268844165)) (node (lf 131953275027600) (lf 1008926169741606956) (lf 131953275027600) (lf 131953275027600)) (node (lf 16577716439) (lf 9371999943915899535436) (lf 16577716439) (lf 16577716439)) (node (lf 8121147479) (lf 1044931881579446308) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 7896161310237346398232) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 8855419040162426601526) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 8855491123045232099428) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195149) (lf 909834889216999492) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 14227767368) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250626) (lf 112155286896704) (lf 126457663250626) (lf 126457663250626)) (node (lf 128108608643239) (lf 7010555458514021908492) (lf 128108608643239) (lf 128108608643239)) (lf 3547567)) (node (node (lf 127005875298467) (lf 100059853537324) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1026937269984591944) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332299202606) (lf 855785094336987158) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3457387))) (node (node (node (lf 9887797105876965343236) (lf 116557561364552) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515685) (lf 1080992560946429996) (lf 1515685) (lf 1515685)) (node (lf 16711868569) (lf 9150611997831264501844) (lf 16711868569) (lf 16711868569)) (node (lf 16577781943) (lf 891813892429758502) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 14630469676) (lf 47830836387863) (lf 47830836387863)) (node (lf 175926222913568) (lf 116553870213178) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 101166881923120) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 8781650082664010203198) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 128656551526476) (lf 14966841503) (lf 14966841503)) (node (lf 129206509478091) (lf 1117004865827602496) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 7231844334202947633172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342667)) (node (node (lf 95668988559498) (lf 125351036928044) (lf 95668988559498) (lf 95668988559498)) (node (lf 132506252353741) (lf 1035947767908483144) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 8781587010278994346006) (lf 140203773452463) (lf 140203773452463)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 125351037042732) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1117021358502264904) (lf 14430134467) (lf 14430134467)) (node (lf 132507124760752) (lf 7231916398394055458848) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187857) (lf 116558433779736) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 1080963973643763766) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 9371981935014948159574) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 127555698245674) (lf 2089087) (lf 2089087))) (node (node (lf 10805780631) (lf 136351656640566) (lf 10805780631) (lf 10805780631)) (node (lf 55530505183301) (lf 1117004865827602490) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772475619) (lf 7674512144379207122956) (lf 15772475619) (lf 15772475619)) (lf 3522857)) (node (node (lf 1335331) (lf 123159932829786) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 1080987063388209216) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411962027) (lf 7674701299961603538964) (lf 131407411962027) (lf 131407411962027)) (lf 3391835))) (node (node (node (lf 1220741) (lf 13691347020) (lf 1220741) (lf 1220741)) (node (lf 35737416622125) (lf 981901273039798316) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295802005) (lf 9150566957436944203852) (lf 14295802005) (lf 14295802005)) (node (lf 2023635) (lf 8191291205416773091360) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1116976278525132824) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 7896161326730020814902) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 9150666044325327929434) (lf 53332690034775) (lf 53332690034775)) (node (lf 3219847) (lf 1044942877501194288) (lf 3219847) (lf 3219847))) (node (node (lf 10404224882845061103626) (lf 13690830912) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026932878448541828) (lf 1144034160575987770) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603428) (lf 828752500785184780) (lf 127558718603428) (lf 127558718603428)) (lf 3391803)) (node (node (lf 6778298403) (lf 139653278580836) (lf 6778298403) (lf 6778298403)) (node (lf 7449731147) (lf 963882476215304264) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 828752501456273430) (lf 7315497005) (lf 7315497005)) (lf 3424613))) (node (node (node (lf 1245316) (lf 9328656428) (lf 1245316) (lf 1245316)) (node (lf 3959873587) (lf 1117012562409111596) (lf 3959873587) (lf 3959873587)) (node (lf 16577650839) (lf 9371909876321398472788) (lf 16577650839) (lf 16577650839)) (node (lf 8523800631) (lf 936849888569327652) (lf 8523800631) (lf 8523800631))) (node (node (lf 1243006692703223812) (lf 8412679151501408124952) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 140200551833775) (lf 8486511180285328752694) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612375) (lf 9372063007504822370404) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326221) (lf 127556637884486) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 15301640264) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 123151745351744) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 855785093665898508) (lf 135805324288199) (lf 135805324288199)) (lf 3162439)) (node (node (lf 126456052433063) (lf 981884780365135916) (lf 126456052433063) (lf 126456052433063)) (node (lf 53331750395977) (lf 1117009263874179144) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 936849887629803542) (lf 132507192090831) (lf 132507192090831)) (lf 3375473))) (node (node (node (lf 918813498284261508) (lf 139647305891912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101167016476820) (lf 1144046255204073516) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711950489) (lf 9371981933915436531796) (lf 16711950489) (lf 16711950489)) (node (lf 206716307161204) (lf 127555698212902) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279848181766) (lf 15704342572) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033746499) (lf 131948912050234) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348688) (lf 127555160940592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326231) (lf 1044949475913236548) (lf 3326231) (lf 3326231))) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (node (lf 129207314800843) (lf 1008922871206674496) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 828753600833699860) (lf 136905372803301) (lf 136905372803301)) (lf 3178833)) (node (node (lf 1053937981793255562) (lf 139646432919596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898670284) (lf 1144034160575987784) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762365821102) (lf 7231844337501482516506) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 59926403964965) (lf 119852807749676) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 1144037459110920264) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171728) (lf 7010555466210603302938) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187979) (lf 1008922871206674439) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1008906378532044854) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354475983000) (lf 9372062998708729348180) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130745) (lf 8191210143922015158310) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782161559) (lf 12214337590) (lf 118209782161559) (lf 118209782161559)) (node (lf 13624729795) (lf 119852807815226) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 5682263784414951669772) (lf 15101206689) (lf 15101206689)) (lf 3277083)) (node (node (lf 10625756950164884619280) (lf 128657088397396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8634058123378647646346) (lf 1144030862041055296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355549880550) (lf 7010555462912068419604) (lf 136355549880550) (lf 136355549880550)) (lf 3342675))) (node (node (node (lf 1335443) (lf 360459) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 139646433034284) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 8486457149184428113996) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 127555698163744) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 128653061865496) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 963870381587365942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 9372062999808240975958) (lf 122060489179290) (lf 122060489179290)) (node (lf 140204310388959) (lf 882806693846089776) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805780629) (lf 14227767354) (lf 10805780629) (lf 10805780629)) (node (lf 97926090784102505085681668) (lf 1035944469373550650) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 6493929530858903093260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326251)) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260804) (lf 1117018059967332416) (lf 114362968260804) (lf 114362968260804)) (node (lf 129207784521898) (lf 8781541973183208931348) (lf 129207784521898) (lf 129207784521898)) (lf 3162463))) (node (node (node (lf 13221601413) (lf 15033524320) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 1080980466318344236) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672326) (lf 8634103159368411021388) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135255098540210) (lf 7231889378995314442276) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 981868287690866712) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 8265105215404137693238) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909938719) (lf 9371981940512506298464) (lf 52232909938719) (lf 52232909938719)) (node (lf 3350935) (lf 8781587024572645507120) (lf 3350935) (lf 3350935))) (node (node (lf 119857371897994) (lf 15301640256) (lf 119857371897994) (lf 119857371897994)) (node (lf 56630687899719) (lf 1080990361923141690) (lf 56630687899719) (lf 56630687899719)) (node (lf 65428391780423) (lf 7453232280287582666764) (lf 65428391780423) (lf 65428391780423)) (lf 3350935)) (node (node (lf 125355399856260) (lf 131957099724906) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 1053954470104891464) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929839) (lf 8781415873493153955862) (lf 62129856929839) (lf 62129856929839)) (lf 3408231))) (node (node (node (lf 614411) (lf 131950724382764) (lf 614411) (lf 614411)) (node (lf 1466515) (lf 1117015860944044076) (lf 1466515) (lf 1466515)) (node (lf 135804653068439) (lf 8486511196778003169364) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 7674701308757696561188) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441557) (lf 12214255660) (lf 14295441557) (lf 14295441557)) (node (lf 139650795946142) (lf 8855473083357955145782) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202699579551) (lf 9372063010803357253738) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293455) (lf 1071971072872398928) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 17046683720) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 136347495497792) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 127555697999884) (lf 135805726941351) (lf 135805726941351)) (lf 3342663)) (node (node (lf 1400875) (lf 1144014369366392876) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 1035945568885194824) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 7674701301061115166742) (lf 140203907735727) (lf 140203907735727)) (lf 3539313)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 11068532859376786292772) (lf 128649974513708) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586627) (lf 1117018059967332424) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074449) (lf 1044942876024799258) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302667) (lf 1144034161448697946) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 100060390490166) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398212635) (lf 8855419057754612645974) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007723) (lf 828759099868315690) (lf 1007723) (lf 1007723))) (node (node (lf 963870386017198226) (lf 117659958689846) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 15235375299) (lf 128649974579258) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 6272559594774731063308) (lf 7181475939) (lf 7181475939)) (lf 3244321)) (node (node (lf 123705863905425) (lf 119861129461846) (lf 123705863905425) (lf 123705863905425)) (node (lf 51132727140427) (lf 1008926169741606976) (lf 51132727140427) (lf 51132727140427)) (node (lf 59930565173291) (lf 8781442893991406600212) (lf 59930565173291) (lf 59930565173291)) (lf 3473749))) (node (node (node (lf 1089541) (lf 12214951990) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 1008918473160097836) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509879316) (lf 8412679180088710447180) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007715) (lf 8191210140623480274976) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 1026904284635430936) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 1035927976699035702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 9150593986731289870426) (lf 6241869909) (lf 6241869909)) (node (lf 140204243271870) (lf 127555698294832) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12416458905) (lf 15301640250) (lf 12416458905) (lf 12416458905)) (node (lf 125908377182403) (lf 981902372551442490) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 7674521151578461880332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522861)) (node (node (lf 11476983971) (lf 128657893703776) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1117019159478976576) (lf 1695823) (lf 1695823)) (node (lf 7315742797) (lf 828747003898052630) (lf 7315742797) (lf 7315742797)) (lf 3342687))) (node (node (node (lf 188423) (lf 16107044875) (lf 188423) (lf 188423)) (node (lf 62126769446929) (lf 1026938369496236076) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134471) (lf 8855473095452583051340) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 7010555471708161441828) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1143997876692123672) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 9150548930943806783542) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195735) (lf 9372063005305799114848) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 16643981376) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 1144042956669141050) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400238163494748198) (lf 1044928581433901068) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473729)) (node (node (lf 6912663591) (lf 139654083887216) (lf 6912663591) (lf 6912663591)) (node (lf 14966972619) (lf 963886874261880904) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324303) (lf 7674638250666331865110) (lf 69826438324303) (lf 69826438324303)) (lf 3359083))) (node (node (node (lf 1663115) (lf 112159514787912) (lf 1663115) (lf 1663115)) (node (lf 12416606373) (lf 1144039658134208556) (lf 12416606373) (lf 12416606373)) (node (lf 14430150809) (lf 9371954912317672259668) (lf 14430150809) (lf 14430150809)) (node (lf 17114783959) (lf 1044931881713664038) (lf 17114783959) (lf 17114783959))) (node (node (lf 30238247673875) (lf 13690830892) (lf 30238247673875) (lf 30238247673875)) (node (lf 175926223028272) (lf 9372062982216054931510) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 855774097408770084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227925) (lf 8191246185913173721150) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 123158993305676) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 1035940071326974016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8781695141208057757862) (lf 8781541968785162420236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162443)) (node (node (lf 58827831861283) (lf 116553870164012) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901350691461298454544) (lf 1144031961552699464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773485263) (lf 1044942875756363798) (lf 140203773485263) (lf 140203773485263)) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 112155286896684) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1117019159478976584) (lf 14295916739) (lf 14295916739)) (node (lf 132507124957392) (lf 6494019613846566944800) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1695903) (lf 10201022488) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 1008906378532094006) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 8855446079352376918102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 958557) (lf 1044931881982099498) (lf 958557) (lf 958557))) (node (node (lf 18143619768341) (lf 126456051843126) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530505150531) (lf 981896874993221690) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772459235) (lf 7231790286609372577804) (lf 15772459235) (lf 15772459235)) (lf 3309863)) (node (node (lf 123156108132496) (lf 131955757547606) (lf 123156108132496) (lf 123156108132496)) (node (lf 42336231399437) (lf 1144034160575987776) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261412394) (lf 127555698065428) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 524299) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 1080976068271767596) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 8486484170782192386124) (lf 14295916741) (lf 14295916741)) (node (lf 679987) (lf 7674737335355692335136) (lf 679987) (lf 679987))) (node (node (lf 1712273) (lf 9150404799263056248856) (lf 1712273) (lf 1712273)) (node (lf 136901614297241) (lf 1144014369366540342) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241820749) (lf 9371981937213971415130) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 7674701315354766327856) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 16643981370) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1053962166686400570) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 6493974566855176880140) (lf 125909316706469) (lf 125909316706469)) (lf 3473719)) (node (node (lf 15235113123) (lf 128658162139236) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 1117024657037197376) (lf 7449747535) (lf 7449747535)) (node (lf 7584194605) (lf 7010483406417541988374) (lf 7584194605) (lf 7584194605)) (lf 3514795))) (node (node (node (lf 10201727108) (lf 17046790270) (lf 10201727108) (lf 10201727108)) (node (lf 131953275027600) (lf 1035947767908483116) (lf 131953275027600) (lf 131953275027600)) (node (lf 14967038103) (lf 9150666036628746534988) (lf 14967038103) (lf 14967038103)) (node (lf 8121147447) (lf 855785095276511268) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 8412670144302153367576) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 9150566945342316298294) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862871) (lf 9150639028225121796196) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 936856486981271620) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 14362001480) (lf 2080595991) (lf 2080595991)) (node (lf 126458200121538) (lf 116553870278720) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805726957799) (lf 7231916387398939181068) (lf 135805726957799) (lf 135805726957799)) (lf 3178821)) (node (node (lf 100067236438178) (lf 100060390408236) (lf 100067236438178) (lf 100067236438178)) (node (lf 16040845519) (lf 1035944469373550664) (lf 16040845519) (lf 16040845519)) (node (lf 110621361574202983892762670) (lf 882806692101259286) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3285391))) (node (node (node (lf 81000834017446539126980612) (lf 117653516124167) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515669) (lf 1117021358502264876) (lf 1515669) (lf 1515669)) (node (lf 16711950549) (lf 8634112170965712289876) (lf 16711950549) (lf 16711950549)) (node (lf 16577650871) (lf 909828290939273254) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 15033172012) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 119852807749690) (lf 1597507) (lf 1597507)) (node (lf 53332690051105) (lf 855780694075883568) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227927) (lf 1044943978355015748) (lf 3227927) (lf 3227927))) (node (node (lf 8191210140627843104918) (lf 131955086458956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410282221763) (lf 1144026463994478656) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789404901) (lf 7305631310497920057364) (lf 132506789404901) (lf 132506789404901)) (lf 3391821)) (node (node (lf 1053937981793255562) (lf 128649974464556) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709085556881) (lf 1053962166686400584) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017742) (lf 6125039693076896153626) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 126450682888236) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1117024657037197384) (lf 14430134419) (lf 14430134419)) (node (lf 132506722107568) (lf 1044931881311010848) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 2214731789) (lf 119856968712216) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1116992771199598646) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 8855491115348650704982) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826438225983) (lf 1044942877098541098) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780631) (lf 139650191573046) (lf 10805780631) (lf 10805780631)) (node (lf 55531042054213) (lf 1144026463994478650) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 8191020978444014092300) (lf 15504007363) (lf 15504007363)) (lf 3162411)) (node (node (lf 2617548835) (lf 125358956118106) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 1117015860944044096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411765419) (lf 1044939577087213588) (lf 131407411765419) (lf 131407411765419)) (lf 3440987))) (node (node (node (lf 1351813) (lf 14227767307) (lf 1351813) (lf 1351813)) (node (lf 7583703087) (lf 1008922871206674476) (lf 7583703087) (lf 7583703087)) (node (lf 117112082825364) (lf 8412724216084984234060) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023603) (lf 8781587015776552484896) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 83567716073496) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 8265096208204882935862) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034767) (lf 9372026973210245202010) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227907) (lf 8781532981377116962864) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033136959498) (lf 14227767360) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1026937276495052932) (lf 1053967664244621370) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1044961022799544484) (lf 7010501415318493364236) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473723)) (node (node (lf 3020201989) (lf 128658296356966) (lf 3020201989) (lf 3020201989)) (node (lf 6375989319) (lf 981896874993221704) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7010501420816051503126) (lf 1957999) (lf 1957999)) (lf 3457381))) (node (node (node (lf 1245328) (lf 112159514787884) (lf 1245328) (lf 1245328)) (node (lf 3691405347) (lf 1144034160575987756) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631495) (lf 8855419056655101018196) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 127555698196516) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981044251920580612) (lf 8634040080386325397528) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200551833759) (lf 8486529194683838267446) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245099679) (lf 9150639029324633423974) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162383) (lf 936859785516154954) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 15435874376) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142154308) (lf 125351037042752) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 128108608413863) (lf 882806691430170636) (lf 128108608413863) (lf 128108608413863)) (lf 3211591)) (node (node (lf 3288653861) (lf 1026920777309929516) (lf 3288653861) (lf 3288653861)) (node (lf 62127843418185) (lf 1144030862041055304) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 999900282413105174) (lf 132507192090799) (lf 132507192090799)) (lf 3408241))) (node (node (node (lf 112159850864778) (lf 1026932874555457612) (lf 112159850864778) (lf 112159850864778)) (node (lf 1499191) (lf 1144050653250650156) (lf 1499191) (lf 1499191)) (node (lf 136354475983060) (lf 8855491114249139077204) (lf 136354475983060) (lf 136354475983060)) (node (lf 206716307161204) (lf 1071957877524906022) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279781031942) (lf 16107044908) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 136347495432250) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348640) (lf 114361558278224) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3490073) (lf 1044957172494745668) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293663) (lf 119860995244116) (lf 53330676293663) (lf 53330676293663)) (node (lf 129207314768067) (lf 1035944469373550656) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117024664621465828) (lf 7010510426915794632724) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3211601)) (node (node (lf 26941055131685) (lf 4832362540) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 1026943867054456904) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372026984762097385646) (lf 7305631313796454940698) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 59926403964941) (lf 123151745286188) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 1035953265466703944) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171696) (lf 855785094605422618) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1302673) (lf 1008922871206674443) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 1026920777309962294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354475966616) (lf 8412697199984778100822) (lf 136354475966616) (lf 136354475966616)) (node (lf 16712016057) (lf 1044939578295173158) (lf 16712016057) (lf 16712016057))) (node (node (lf 118209782145171) (lf 12214403126) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161600707) (lf 123151745351738) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 5903624713299868942348) (lf 123709957996704) (lf 123709957996704)) (lf 3293467)) (node (node (lf 10625756967207516225552) (lf 131955623329876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8634058124478159274122) (lf 981902372551442496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880548) (lf 7231916391796985692180) (lf 136355549880548) (lf 136355549880548)) (lf 3375445))) (node (node (node (lf 1597587) (lf 1138732) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 954875276826345516) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 8634031101774372962380) (lf 51132995625029) (lf 51132995625029)) (node (lf 974947) (lf 7231979448788838760480) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 131951596797976) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 981884780365283382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 8486511200076538052698) (lf 120410617757850) (lf 120410617757850)) (node (lf 140204310388927) (lf 891813893100847152) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416393365) (lf 14362001466) (lf 12416393365) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 1053958868151468090) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 7010438364923710062604) (lf 1876069) (lf 1876069)) (lf 3375405)) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (node (lf 114362968260748) (lf 1144039658134208576) (lf 114362968260748) (lf 114362968260748)) (node (lf 1071985919098699946) (lf 8781587009179482718228) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3211615))) (node (node (node (lf 11074183301) (lf 15301640203) (lf 11074183301) (lf 11074183301)) (node (lf 4362477585) (lf 1117009263874179116) (lf 4362477585) (lf 4362477585)) (node (lf 12618104422856248672278) (lf 8855464088253328293964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 991349) (lf 7674611236765148987428) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 1026904284635660312) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 8412679167994082541622) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105784551419033653416149022) (lf 8855491120846208843872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3449251) (lf 882809992917844030) (lf 3449251) (lf 3449251))) (node (node (lf 119857170497674) (lf 15435874368) (lf 119857170497674) (lf 119857170497674)) (node (lf 56630687948871) (lf 1117019159478976570) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808136231) (lf 6494019602851450667020) (lf 61029808136231) (lf 61029808136231)) (lf 3375425)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 1080976068271767624) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 828759098526138390) (lf 69826572574823) (lf 69826572574823)) (lf 3424615))) (node (node (node (lf 1155211) (lf 139646432804875) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 1053967664244621356) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 8634085149367948017748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 1044939578160955428) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 475180) (lf 14295408773) (lf 14295408773)) (node (lf 1144019320927797406) (lf 9371981917422762115126) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918371161194702) (lf 9372063014101892137072) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326223) (lf 127558248497246) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 116561923440716) (lf 14966595743) (lf 14966595743)) (node (lf 50033081294923) (lf 139646433034304) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805189808295) (lf 1044939576550342668) (lf 135805189808295) (lf 135805189808295)) (lf 3408201)) (node (node (lf 32438747504683) (lf 4295442476) (lf 32438747504683) (lf 32438747504683)) (node (lf 101553310987325458780586000) (lf 1053959967663112264) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773485287) (lf 1044939577221431318) (lf 140203773485287) (lf 140203773485287)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 11068532859376786292748) (lf 131948912050220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102157552558725185994768402) (lf 1144039658134208584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192074417) (lf 1044925284241145888) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433739) (lf 1144039658134208523) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 918834384642506806) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905995) (lf 9150566962934502342742) (lf 52232909905995) (lf 52232909905995)) (node (lf 1007707) (lf 7010555475006696325162) (lf 1007707) (lf 1007707))) (node (node (lf 963870386419859607) (lf 119858981978166) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8338874188302428700867) (lf 131948912115770) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 6493920523659648335884) (lf 6778806339) (lf 6778806339)) (lf 3277089)) (node (node (lf 88521290481808) (lf 123159664394326) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535388921869) (lf 1035947767908483136) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 855785094202769428) (lf 61030076604459) (lf 61030076604459)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 475143) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 1026932871938015276) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 8855401037858544992332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007699) (lf 1044939577892519968) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 1080947480969183256) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 1053942375476953142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869901) (lf 9371954915616207143002) (lf 6241869901) (lf 6241869901)) (node (lf 140204243140798) (lf 7231979457584931782704) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1319065) (lf 15435874362) (lf 1319065) (lf 1319065)) (node (lf 125908377247941) (lf 1117010363385823290) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382180388) (lf 8781325796003048243212) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3359031)) (node (node (lf 12013854883) (lf 131956428636256) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 1144040757645852736) (lf 5436465227) (lf 5436465227)) (node (lf 7315742765) (lf 7010456384819777716246) (lf 7315742765) (lf 7315742765)) (lf 3375457))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 11879694480) (lf 1080981565829988396) (lf 11879694480) (lf 11879694480)) (node (lf 14430134423) (lf 8855491109851092566092) (lf 14430134423) (lf 14430134423)) (node (lf 8523817079) (lf 7231916400593078714404) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 7896125281440327368728) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244527) (lf 9371909859828724056118) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195727) (lf 9150621013826612281444) (lf 123710025195727) (lf 123710025195727)) (node (lf 3383707) (lf 999903583229689918) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 17046683712) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 1117024657037197370) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777123) (lf 8781415867995595816972) (lf 131407277777123) (lf 131407277777123)) (lf 3506497)) (node (node (lf 30239724199971) (lf 139654620758136) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714443) (lf 981901273039798344) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324271) (lf 1044931880639922198) (lf 69826438324271) (lf 69826438324271)) (lf 3391851))) (node (node (node (lf 1155085) (lf 116553870278663) (lf 1155085) (lf 1155085)) (node (lf 1466533) (lf 1080990361923141676) (lf 1466533) (lf 1466533)) (node (lf 16711950551) (lf 8486529211176512684116) (lf 16711950551) (lf 16711950551)) (node (lf 17114783927) (lf 855785095410728998) (lf 17114783927) (lf 17114783927))) (node (node (lf 47830433718291) (lf 14227767340) (lf 47830433718291) (lf 47830433718291)) (node (lf 175926223028256) (lf 4832362554) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918370892693662) (lf 792724801734443046) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3277077) (lf 1044943977952362558) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 125358016593996) (lf 12819095703) (lf 12819095703)) (node (lf 113813212455107) (lf 1053954470104891456) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 8781587004781436207116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195211)) (node (node (lf 90067113590792198824411146) (lf 119852807700524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085573325) (lf 1008926169741606984) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485231) (lf 8781532967083465801750) (lf 140203773485231) (lf 140203773485231)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 3288719399) (lf 116553870278700) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1144040757645852744) (lf 14295916691) (lf 14295916691)) (node (lf 132507124957360) (lf 8781415878990712094752) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1695919) (lf 10201071640) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 1026920777310011446) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 9150593984532266614870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 893021) (lf 909828291207708714) (lf 893021) (lf 893021))) (node (node (lf 153933305790484) (lf 128655075131446) (lf 153933305790484) (lf 153933305790484)) (node (lf 55531042021443) (lf 1026932871938015290) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 7305577262904345001996) (lf 15369789635) (lf 15369789635)) (lf 3424553)) (node (node (lf 1008894837821472912) (lf 136353804124246) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 51132458688525) (lf 1026943867054456896) (lf 51132458688525) (lf 51132458688525)) (node (lf 109412288167125515646877738) (lf 7231979442191768993812) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 589831) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1117004865827602476) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 8634058123372137234508) (lf 14295916693) (lf 14295916693)) (node (lf 111830139851395718072385586) (lf 8191246169420499304480) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 83567716024344) (lf 11879587985) (lf 11879587985)) (node (lf 16711622809) (lf 8486421108292781178934) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669900) (lf 8855491117547673960538) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3187075) (lf 8191210149419573297200) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 17046683706) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276964839618) (lf 1080983764853276730) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474179749) (lf 828750301761896460) (lf 128108474179749) (lf 128108474179749)) (lf 3522871)) (node (node (lf 8338730055520019054755) (lf 131956697071716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 1144050653250650176) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 1044923084546768918) (lf 7315693645) (lf 7315693645)) (lf 3375461))) (node (node (node (lf 10201727108) (lf 3892674567) (lf 10201727108) (lf 10201727108)) (node (lf 16107577488) (lf 1053962166686400556) (lf 16107577488) (lf 16107577488)) (node (lf 16577650887) (lf 8855401042256591503444) (lf 16577650887) (lf 16577650887)) (node (lf 8523800679) (lf 882806693040783396) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 9150539907251877609496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 9371927874227233570870) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 9371999957110039068772) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 127556503666756) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 14630469704) (lf 4228112411) (lf 4228112411)) (node (lf 126458200178887) (lf 117653516124224) (lf 126458200178887) (lf 126458200178887)) (node (lf 131407277777095) (lf 1044931879968833548) (lf 131407277777095) (lf 131407277777095)) (lf 3227973)) (node (node (lf 126455515504802) (lf 918834384642424876) (lf 126455515504802) (lf 126455515504802)) (node (lf 1712209) (lf 1053958868151468104) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 891813891356016662) (lf 132507192090855) (lf 132507192090855)) (lf 3309935))) (node (node (node (lf 9887797121270329483274) (lf 125353654517832) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416491669) (lf 1144042956669141036) (lf 12416491669) (lf 12416491669)) (node (lf 15101239449) (lf 8855473099850629562452) (lf 15101239449) (lf 15101239449)) (node (lf 9372063017957162926262) (lf 936849888703545382) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 84022336846697872777953286) (lf 15301640236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 125351036977210) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 936845487368699952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 8781541999571487998020) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 136353133035596) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 963886874261880896) (lf 129206375243971) (lf 129206375243971)) (node (lf 136904835916005) (lf 7674566191972782178324) (lf 136904835916005) (lf 136904835916005)) (lf 3457357)) (node (node (lf 128654538793098) (lf 131948912001068) (lf 128654538793098) (lf 128654538793098)) (node (lf 132505178579089) (lf 1080983764853276744) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017710) (lf 828750302701420570) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 10200743943) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 128649974579244) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1144050653250650184) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 8781442900588476366880) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 123155503644696) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 1144014369366474806) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 9150639020528540401750) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 7674737340853250474026) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393367) (lf 524346) (lf 12416393367) (lf 12416393367)) (node (lf 55531042086981) (lf 963886874261880890) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1044916486805815308) (lf 15504007331) (lf 15504007331)) (lf 3195179)) (node (node (lf 2885984291) (lf 126458467762266) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082885) (lf 1035953265466703936) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857656139978) (lf 7305793440084505690132) (lf 130857656139978) (lf 130857656139978)) (lf 3473755))) (node (node (node (lf 1613957) (lf 14228217940) (lf 1613957) (lf 1613957)) (node (lf 62126769446959) (lf 1026937269984591916) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 8486511192379956658252) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1116976278525181976) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 8486457137089800208438) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 9372063002007264231514) (lf 69825498701915) (lf 69825498701915)) (node (lf 3252619) (lf 7674737344151785357360) (lf 3252619) (lf 3252619))) (node (node (lf 120407194820755) (lf 14362001472) (lf 120407194820755) (lf 120407194820755)) (node (lf 8412670172895966150788) (lf 1080989262411497530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909249589412) (lf 1044925282898968588) (lf 125909249589412) (lf 125909249589412)) (lf 3506491)) (node (node (lf 6778363941) (lf 131956831289446) (lf 6778363941) (lf 6778363941)) (node (lf 7449731143) (lf 1008918473160097864) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 828753600967917590) (lf 62129856929895) (lf 62129856929895)) (lf 3506533))) (node (node (node (lf 106507) (lf 125353654517804) (lf 106507) (lf 106507)) (node (lf 3691405331) (lf 1026943867054456876) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 9150566961834990714964) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 1071957877390688292) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876947) (lf 8855464059666025971736) (lf 10268876947) (lf 10268876947)) (node (lf 105015575691422) (lf 8855464076158700388406) (lf 105015575691422) (lf 105015575691422)) (node (lf 140202699612367) (lf 9150666050922397696102) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211535) (lf 127556906319946) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 15704342600) (lf 6375858207) (lf 6375858207)) (node (lf 180324806475844) (lf 126450682888256) (lf 180324806475844) (lf 180324806475844)) (node (lf 131407143526599) (lf 891813890684928012) (lf 131407143526599) (lf 131407143526599)) (lf 3227975)) (node (node (lf 162730942447652) (lf 1035927976698888236) (lf 162730942447652) (lf 162730942447652)) (node (lf 62128917192781) (lf 981902372551442504) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 127555698081814) (lf 140203907735783) (lf 140203907735783)) (lf 3441009))) (node (node (node (lf 112159649513604) (lf 1053954472319729740) (lf 112159649513604) (lf 112159649513604)) (node (lf 30239992635415) (lf 100060390441014) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159665344664) (lf 9150639019429028773972) (lf 123159665344664) (lf 123159665344664)) (node (lf 206716307161204) (lf 7231979452087373643814) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 100615582834835) (lf 16643981356) (lf 100615582834835) (lf 100615582834835)) (node (lf 13624713411) (lf 112155286896698) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401323032608) (lf 114361558327376) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162395) (lf 1071984267817238596) (lf 3162395) (lf 3162395))) (node (node (lf 35736342700049) (lf 123159530176596) (lf 35736342700049) (lf 35736342700049)) (node (lf 8043708269824413548682) (lf 1053958868151468096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 6494019607249497178132) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244369)) (node (node (lf 26941055131661) (lf 112155286831148) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360118928) (lf 1035951066443415624) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372022478413690945710) (lf 7674566195271317061658) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 125351036977196) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1053967664244621384) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 936849887898239002) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1433745) (lf 1008922874092453972) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 1035927976698921014) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 8486484176279750525014) (lf 1794139) (lf 1794139)) (node (lf 136905708339384) (lf 1044942876830105638) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 819742003801809042) (lf 112162400469046) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 15235342531) (lf 125351037042746) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (lf 3178785)) (node (node (lf 87046201075363972919787536) (lf 136353669906516) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679437) (lf 1080981565829988416) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 7305703368091958116372) (lf 1925227) (lf 1925227)) (lf 3391829))) (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 963882476215304236) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 8855392030659290234956) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 7305766425083811184672) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 136349643374616) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925142) (lf 1008906378532159542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 8634085152666482901082) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140203773386943) (lf 909828291610361904) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1253525) (lf 14630469690) (lf 1253525) (lf 1253525)) (node (lf 117111747289283) (lf 1117009263874179130) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426180) (lf 7231799293808627335180) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391789)) (node (node (lf 12013838499) (lf 125359358771296) (lf 12013838499) (lf 12013838499)) (node (lf 112713499443340) (lf 1053968763756265536) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194667) (lf 5903651740395191353366) (lf 7584194667) (lf 7584194667)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 7583834161) (lf 1144030862041055276) (lf 7583834161) (lf 7583834161)) (node (lf 12618104419007622332438) (lf 9150611993433217990732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958565) (lf 1044928583044513828) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 1035911484024619032) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 8486466144289054965814) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 9150666047623862812768) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3482023) (lf 891817192172601406) (lf 3482023) (lf 3482023))) (node (node (lf 981871590588432522) (lf 15704342592) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98530627489893313900199942) (lf 1080992560946430010) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219142) (lf 828755799320117260) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408193)) (node (node (lf 3691307043) (lf 139653681234026) (lf 3691307043) (lf 3691307043)) (node (lf 16040730831) (lf 1117004865827602504) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324327) (lf 7010555464011580047382) (lf 69826438324327) (lf 69826438324327)) (lf 3457383))) (node (node (node (lf 1269899) (lf 9328721978) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 1080989262411497516) (lf 12282388627) (lf 12282388627)) (node (lf 15101255893) (lf 8855446078252865290324) (lf 15101255893) (lf 15101255893)) (node (lf 16712130743) (lf 828755801064947750) (lf 16712130743) (lf 16712130743))) (node (node (lf 954846693886673028) (lf 524332) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356162593) (lf 8855491097756464660534) (lf 35738356162593) (lf 35738356162593)) (node (lf 8265145767599913156766) (lf 855771897982861344) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178773) (lf 130857454469230) (lf 3178773) (lf 3178773))) (node (node (lf 10671579287) (lf 117661435084876) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 954875276826345536) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394310) (lf 1044942875085275148) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457353)) (node (node (lf 58827831877675) (lf 4832313388) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901283135817486237712) (lf 1080981565829988424) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411994831) (lf 7453367393773962166294) (lf 131407411994831) (lf 131407411994831)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 11068532859376786243596) (lf 136347495432236) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14430150867) (lf 1053968763756265544) (lf 14430150867) (lf 14430150867)) (node (lf 132507191877809) (lf 828753601639006240) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695883) (lf 10200907800) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 954863182198341686) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 9371927891819419615318) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007675) (lf 7231916403891613597738) (lf 1007675) (lf 1007675))) (node (node (lf 963870386419851410) (lf 123157516910646) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1613893) (lf 136347495497786) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 828743704692031500) (lf 7181492323) (lf 7181492323)) (lf 3227943)) (node (node (lf 1008894837821472912) (lf 125358687682646) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 51132458688581) (lf 1080983764853276736) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133265261609034) (lf 882806691967041556) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 475147) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 1035940071326973996) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 9150548943038434689100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 8191237162221244547104) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 1116976278525018136) (lf 1319057) (lf 1319057)) (node (lf 12416639129) (lf 1080963973643829302) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 9371972930014716657754) (lf 6510321749) (lf 6510321749)) (node (lf 140203706269886) (lf 7305766433879904206896) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12416458905) (lf 15704342586) (lf 12416458905) (lf 12416458905)) (node (lf 117111747289221) (lf 1008926169741606970) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 6125012663782550487052) (lf 128108474425541) (lf 128108474425541)) (lf 3408183)) (node (node (lf 15235080355) (lf 136354475212896) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 1080992560946430016) (lf 5436465223) (lf 5436465223)) (node (lf 7584194661) (lf 6051252714582900473878) (lf 7584194661) (lf 7584194661)) (lf 3408225))) (node (node (node (lf 581639) (lf 16644137080) (lf 581639) (lf 581639)) (node (lf 16107577518) (lf 1117010363385823276) (lf 16107577518) (lf 16107577518)) (node (lf 14967038151) (lf 9150639015030982262860) (lf 14967038151) (lf 14967038151)) (node (lf 8121147495) (lf 7674638258362913259556) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 9150503878454858579992) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244511) (lf 8412697182392592056374) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202833862875) (lf 9371981942711529554020) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178765) (lf 127556101013566) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 13690830920) (lf 4228128799) (lf 4228128799)) (node (lf 117661570228418) (lf 1144050653250650170) (lf 117661570228418) (lf 117661570228418)) (node (lf 128108608643271) (lf 828759097855049740) (lf 128108608643271) (lf 128108608643271)) (lf 3522881)) (node (node (lf 88859811120685952352403462) (lf 100059450884140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 1008922871206674504) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 8781442895090918227990) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3441003))) (node (node (node (lf 9887652990688889487364) (lf 116553870278667) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466517) (lf 1144040757645852716) (lf 1466517) (lf 1466517)) (node (lf 15101255833) (lf 8855464092651374805076) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 882806693175001126) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 14362001452) (lf 30238650343447) (lf 30238650343447)) (node (lf 1441187619047604256) (lf 112155286831162) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371950412022486253726) (lf 101166881873968) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162391) (lf 1044949475510583358) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 126457528238156) (lf 14966579351) (lf 14966579351)) (node (lf 120410416455883) (lf 1080976068271767616) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 828747003763834900) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244363)) (node (node (lf 90068884478223274941366282) (lf 123151745237036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178595533) (lf 1026940568519524424) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 7674755344256643710998) (lf 140203773452495) (lf 140203773452495)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 117653516124204) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1080992560946430024) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367650955440) (lf 828759099197227040) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 927837191354318986) (lf 10201137176) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 135802102669479) (lf 1035927976698970166) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 8855464093750886432854) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1711434936395595868) (lf 936849888971980842) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10268893333) (lf 131953610063926) (lf 10268893333) (lf 10268893333)) (node (lf 46734412161093) (lf 1053954470104891450) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 7453151215494289850380) (lf 15369789603) (lf 15369789603)) (lf 3457321)) (node (node (lf 123156108083344) (lf 139652339056726) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388872717) (lf 1035951066443415616) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 7305766418486741418004) (lf 131407411962059) (lf 131407411962059)) (lf 3359067))) (node (node (node (lf 1155205) (lf 589835) (lf 1155205) (lf 1155205)) (node (lf 3288719405) (lf 1144026463994478636) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 8855419052257054507084) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 8781541979780278698016) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 981868287690752024) (lf 14027202705) (lf 14027202705)) (node (lf 136351858475160) (lf 9150503894947532996662) (lf 136351858475160) (lf 136351858475160)) (node (lf 1826911) (lf 9371999951612480929882) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 1044939578966261808) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 589888) (lf 50031738707987) (lf 50031738707987)) (node (lf 954875284410613892) (lf 1117012562409111610) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127558718603460) (lf 8781370831999322030092) (lf 127558718603460) (lf 127558718603460)) (lf 3359035)) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 954875276826345544) (lf 6375989323) (lf 6375989323)) (node (lf 7315693613) (lf 6493992586751244533782) (lf 7315693613) (lf 7315693613)) (lf 3391845))) (node (node (node (lf 1179780) (lf 3892674571) (lf 1179780) (lf 1179780)) (node (lf 1466419) (lf 1080983764853276716) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 9150548947436481200212) (lf 14430036119) (lf 14430036119)) (node (lf 8523800663) (lf 891813892295540772) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 8043744270026546003992) (lf 1220629) (lf 1220629)) (node (lf 96111964126363120197550110) (lf 8412724203990356328502) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862815) (lf 9150666049822886068324) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293453) (lf 936857586492899398) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 15033172040) (lf 6375596059) (lf 6375596059)) (node (lf 1035945575865442498) (lf 119852807815232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407277777063) (lf 8781442889593360089100) (lf 131407277777063) (lf 131407277777063)) (lf 3342661)) (node (node (lf 126456052375714) (lf 954863182198259756) (lf 126456052375714) (lf 126456052375714)) (node (lf 62127843434569) (lf 1080980466318344264) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 909828289865531414) (lf 140203907735787) (lf 140203907735787)) (lf 3342703))) (node (node (node (lf 79174300680324) (lf 126453166161992) (lf 79174300680324) (lf 79174300680324)) (node (lf 1351829) (lf 1117024657037197356) (lf 1351829) (lf 1351829)) (node (lf 16711852185) (lf 9150621005030519259220) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 84023517438318590189256710) (lf 15435874348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 128649974513722) (lf 5033730115) (lf 5033730115)) (node (lf 53332555735073) (lf 936845487771353136) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293463) (lf 1044946177378304068) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749209) (lf 139651667968076) (lf 35736342749209) (lf 35736342749209)) (node (lf 129207314784459) (lf 981901273039798336) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 7010501419716539875348) (lf 136905372803303) (lf 136905372803303)) (lf 3490125)) (node (node (lf 128654337392778) (lf 136347495383084) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353681) (lf 1117012562409111624) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 7010483408616565243930) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 10200743947) (lf 1335435) (lf 1335435)) (node (lf 7449600047) (lf 131948912115756) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 8265096220299510841420) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 855785095008075808) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 918834384642572342) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 9150666042126304673878) (lf 122060489244874) (lf 122060489244874)) (node (lf 14093884496544902529086) (lf 8781587021274110623786) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253527) (lf 589882) (lf 1253527) (lf 1253527)) (node (lf 55530505150469) (lf 981901273039798330) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442819) (lf 8781316788803793485836) (lf 15772442819) (lf 15772442819)) (lf 3260715)) (node (node (lf 2886000675) (lf 128657491050586) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1053967664244621376) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857656139946) (lf 1044942875622146068) (lf 130857656139946) (lf 130857656139946)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 14630871130) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 1035944469373550636) (lf 4362477613) (lf 4362477613)) (node (lf 52232641470535) (lf 9150593979034708475980) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 828755800930730020) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 954846689523990552) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 9150539923744552026166) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 8486529217773582450784) (lf 69825498701911) (lf 69825498701911)) (node (lf 3318163) (lf 1044943977012838448) (lf 3318163) (lf 3318163))) (node (node (lf 86871821664394) (lf 14630469696) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026937276964839556) (lf 1117018059967332410) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127558718357668) (lf 828753600296828940) (lf 127558718357668) (lf 127558718357668)) (lf 3522875)) (node (node (lf 15369281699) (lf 136354877866086) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 1026932871938015304) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 7010510428015306260502) (lf 69826572574827) (lf 69826572574827)) (lf 3539301))) (node (node (node (lf 221195) (lf 126450682658823) (lf 221195) (lf 221195)) (node (lf 1499315) (lf 1053965465221333036) (lf 1499315) (lf 1499315)) (node (lf 135804653068487) (lf 9371927890719907987540) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 7231979450987862016036) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 9150638986443679940632) (lf 14295408787) (lf 14295408787)) (node (lf 139650796011694) (lf 9150611981338590085174) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202699612319) (lf 9372063008604333998182) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244303) (lf 999913478834339920) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 16107044936) (lf 10805829787) (lf 10805829787)) (node (lf 180325276262470) (lf 128649974579264) (lf 180325276262470) (lf 180325276262470)) (node (lf 131407143526567) (lf 909828289194442764) (lf 131407143526567) (lf 131407143526567)) (lf 3260743)) (node (node (lf 19864616998) (lf 1080963973643681836) (lf 19864616998) (lf 19864616998)) (node (lf 62127843418129) (lf 1008923970718318664) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058031) (lf 7231979443291280621590) (lf 132507192058031) (lf 132507192058031)) (lf 3457393))) (node (node (node (lf 385055) (lf 1080976068271767563) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 954863182198292534) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867253227672) (lf 9371999948313946046548) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 25233924212) (lf 7305766428382346068006) (lf 25233924212) (lf 25233924212))) (node (node (lf 118207768879251) (lf 17046683692) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161584323) (lf 116553870278714) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 15570763899) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 8781587038866296668234) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 125358553464916) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634004080183119200394) (lf 1080980466318344256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 7305676346494193844244) (lf 131957033582820) (lf 131957033582820)) (lf 3260753)) (node (node (lf 59926672416811) (lf 116553870213164) (lf 59926672416811) (lf 59926672416811)) (node (lf 1080987069898670224) (lf 1053965465221333064) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 828753601236353050) (lf 1974385) (lf 1974385)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p29459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ade35b80128d671acc0094759817e012c3ac502b829640aa01bc0a7006e014a350c6890d413d9e0348f669ebb01a47ae437d80d60df203ec06500f90dfe035837e870701ac1c141f180d207c20f9c06903e507d603481f49e4b01a479241f780d207da03cc06500f101ee032807a8283019c0a0413f80ce04fa0a2c06702893d361818f4c9e7f00ec79f502f81663eda816c03d0f453f4e1198fd2a057017c05e8138a053147c01447298fc21ca203bc06500ed04660b08119020d409e08e8058a04b044402c5023808201940548076a04313ac276901f882e12927f2c5d70d5d1c0e7f287029baf39cc13f8dd68ee31d0c3b84f5b80763d6a37ec7fd0df9407602e809d040e00bc037501b8176044c07a50198346070a793c0691e4d3cd601e8f34a02f08b42fe46e1879e15c2040c6e10101405605b9013878a025a808cfbd00e5403e48082d312391bb63e986eca01b18041f3500b85ce0602804c75b0edb1ffc3b6438180d60e020c7c0b5031d3ece0408fb301ed0e160358384a00f0b9c49b5005878a13ba372c6e50101400e13a82a6a0030b2c0c046db8db602023f3c8050fce18d27ffc2af054d3ff627a83ea9ff70b4454047418fa61d02380c6f30e011c1e00980810e0e1ada390c7a90e4107e603481f89ff3089c2fe4ff782de114c08447558fda1d523b1c7430ec53ef67de80808dbb1b740404f3b81020f9479d86da9feb089c3094ff39fc20bc20f6c2bd03d93fc603081ec9fdf3f6c0ee8fed8e2e1fda7edc6451fb53fae11f82f09eef3ddc38a4fe985a20baa7f3c8130e73201439c4fe58fa61c7a7f1c7810e861b6236bc7210f521b5a7e0c06501563f027f0c7f30e911b0e36187808cf719ec7efc6970fe2201440147178fc21c5a33ec645080e12ac33e46c98d921e327eec2231f453f6e326867a8f3320143cc4f91848e0baa39bc73710223e423f9c7f50fe51b8e37180809fb31e543d988188f0f20143c34fd785d61b3636687369fab0fc430c46a18cae12fc35042e582d20b927c5c25905aa0b0a407c811101e3e2a7e9c3c7012d3eee0538fba9fa302bc0c6471b8ffa1c6a7e7c03b00b13f360cf8545039d1c3e3f6870e9f97012c0408fb301f53f2640887369f8f024c172405580720152368c7ff0da13ca631a86971e521f927e2c6a11f871a5c794880e9f5318d47d487b49f83010403b471d8ffe1c727dfc14b010201c47dec6db0ffa1b3a7ddc065006e01da361c0810d861b9236fc6df01013ee604083490dbe1d763f6875c9f6f00ec02b4fb580d60f0404b4fb19f620202379c7ed0de53ece37987ed0dbd3ec63708f5501e93e9e0328fa68ddf1ff437746b580961ad27d7c7d30e051d660a980f48dff1ffc37f41f9834a07e2388c7fd0eb11c1e3ff86dc8d7b1c1c0c1414380ce050a35cc08504991ad605f80810db61b7436f86b50d721af438386ff0de6060c09d84b901ed1bd637a87d30e213eb60c080d90e121ba63ff86e89f5320443f24f4b80d23ea2389c06b1e951afe35f87129f57204c3e6c8050f993ea611581f4828f019c06581469f4f00fc03b4fa5810a021c1724fa38346074a7d0c2b10d0d3e7e1178f9d834607523efc6050d8f1b1c3ef4f9b8c9a1a7c7cccf130cf13e5e01e8f389f2b0f541d14f1580ce051a170c64d1e290b7e170809105bd1cd62ee86aa8d971b2c39a4f93835a06bc321467d88561e3433e86c98d921fe27c8c74505d93e3e08182a89f1b193c33c4f8b8c9a3de27b8cf710e6d1b163f986c50e920baa7c4c23505d53e1e32d834308853e160b882e3012a13b27c1c1a700511b3636687449f03091c5334f7f8cb21a827bec2ed050a3dee3a2872d90221cb27bcc6890d413dde36287489eeb03cc14247e98fd218d23c4c7f50f113dce33086aa8df71b2437d473d8f3e1ecc39e479790221e5a7b8c8110fdd3dbe05a824c9edb1b1439882849ed7110c3c2879190221e427b4c643004600942914f67845607c27b2c24b02fa0bc2200c37707450fe61fc808908013d8e32c82d305053d86324840508513d7e00b8025066d3d760d281f09eb702c402944e9860613a27acc06b07920c0c1c2412186a219bc1a74055815e048402a4f578ebe3d563e986f49ea70d442a785590c853d4604780289e9f191c29681a98d2e1ee43fa8806834f069c0d486429e9b0f241a74f4b87960e127a4c6610cca13927a3c6130c36089c7a2c3d3012d3d0e06484209e830eb41f447a3815e04b402a41978ffa1e8a0c8c197010a064279fc0b100ad3cf63ac8f3b8ffa1de2274c06b07920df2272c4e90126139279cc0b300ad3cde1e183509e6b02cc02a4f3387860d3a798c69705d6200c40287469e5f07040df80289e5b12b434683670b563cae24886970f2e3ca640888009e4f08b40fa4f25835607c2791c68d0b560d9c2c94f218c8a19ec2948f1f8fe21ede40287b69e3b082c78dc6970e521f844044f198d1a12b41b384969e2f191432686890ae216ec78ac67b0d3e3c4e3f78f119022203a787c6450ca219f20a0c0d302813c3631e86390ada159c11881d28cff191433f4f0b8c8a194c33e4f09882610540144ef18b66090c3044eeb8d1e096416582c09d073bc477585451d053c1e254868d097210242484f058b6212c41cd4f03848616cc1054f018396077233cc6450cf130fe1ed83e1187d) (ReplayFast.packedGroup 6 0xa043148288a2a7113c18386a90aba0d428a8c48f06d11b5e0fe86d68e471f4c39146d780de1b5c7f8514f9f5e1b54038514d845e0b728a5c7b11001452611781d2a28f089416e40d181a23c528a2c16305b93ece0258fb2a2870124014480785ba0b7c1198806a283134c16f513f8a3644f63388642833b084c0ce81fb03dd44ee04a808903aa006402b5139889e44de1e78354a2470f24891425582d208ac16e424f84aa021c1274f1385aa3c2c7898f78a26b0ff428251338a1214a2898c40508551d0e3a187b4a25f1ec440c512d8f122052895c6670af21a1a894c4170941449e1878428a24b08b47ae512386060d4219fc7b30f9d0cd619a801b067d44863d086c70c11447e0568078a23b0bf419b511b8af21e7288cc78d100143562d490d4a22f1e1c3db85270c5e10a288ac4110875444e16882c4a21319342898377093e44242ce51118822443e196843aa21b19cc232510b8ce60a9a884c5bb096e1a72883c7a10f96165217fc63d0a7214dc02482ff066d441612f8278a2070cb429e5101818a04fa87fc67302060a9a87ec4b7094143ee289859ca1f30ddc24f50f78f0e12fc3d784f8a1eb145c014479b8f3643ce3c4842aa1e308ac17150ef8fe219e2876c5170a2a00a2875c411093d43a631c849e8b27018c03085a70b25439e0b4813e892f12ac24b50e58bc6025a871cfe105d943860ba8504a1bf08cc2fb50dd894618e435690db82d2034a86cc7cb0f41435e34b86230cf11e7628985388eeb1dd43ce50d580c6018486650d38fe61f3a868c79b0fe619e2867c3c507ee025a866c50b0b29432e1e685f6892f101c24b42e584560b92864c66b0d61431e03280a9012d419617d834e83030604832806ea18b0e041c282fd0751430e368875aa18300b4025809b00de1fa485fc6ef0d9d42f628c859ca177105c24f50b982ce032c09f449b8936050285bc06f20ca060a85ac0d1027d42ce05890b1807a015a857c15904fe03d2856c4170996127a855c0c52153057c09f50a7813e00c41cb807281a704fc0a180d3093d4296058805aa053148481445238a46190a851c0b503194286048818ca13f19b4354509d816a0634048824c9d930c1c18286429baf375c764509b901a0cda84cc5e10d51425e2038490a12b024435c509381620932848c11d00b5423e1d886daa11b02ac7d3508b82da025a844c66b09a61ab2843c16f020d42167bd82eaa10717ac35450818162049283fc01700a51af637786bca0fb144c29b507b8bae1682092c039024941e601c8056a0ef089c1265075844a3dba839c17105b941c615e815502714056112817120293d160b88f44a0df14642d1506d85ea0d1a835c5d9012d41a6112824c9fa705b47e95067830601c4832c6d10e11418e406833a85430a84830c29b0c853d161198f44a0bf144c2d1505d8a3215b282dc5310c85410e82180d8a0b300e402c5057872e01c282ac01700b1409601c9024a0a71e5c3d684f8a0a300ec0988058a09f09ac321504d87860fea825c2fb2093113c1a7504785f60cda822c1a70385410e37786e6a0831b6c35e4125824a014a380c0f70e0204ea81fc43d09cd40d681a82dca07b1a9c16f503b857e3ca281cc03b00a540de16f82dd0cd640d611986a8a0670bd41a450318cd61aa280dc74f0d2d4046016806e9ffb16bc3b94fcd8f2e12427e2c0bf02961b4c37980f504f60b727dfc0bd005a3e6e0378f8b8da61bac06c4f7f8d9618d2782c69710231d3c176480d86020bfc321480b82ae1b6a404c66b100f134c35448058072014a401c8010f6213e23bbc1111f9d1d063bb88008e3f02b403b42ab808201da151c2a30c760aaa16bc71f0e820b5a35ac1570d691ffe02e90108ffb1a247e247f581363efa0f6c06103d91fb61d88ffc8fd7013c7e642e18d120b823f4c14d20351f863478f8a8faf1a247cd47d58d123dfa2c9c68b0b25165634585948b231a2c2c8458f8d16163a24ac68d0929124634684908a57191c295413980be04e2039c05d00e507be03081ee8277017c09d4349809e0d22037c05d00dd0dae031836a868f013c1a3434b809e0d2a0e7c04d039d03ee02580fa81ef012c07b40f9809603e207ac04b01e90da6031836880e30174038407580ba01d23e8c3dd1e0910b6324842c88631924218442f8c9210ba215c64908551a76344869c85831a3c16044978d1a125a249c68d09250b1e34782c6858b1a3c16242c38d1e0b0a214c64908511a7e344869e8a5b191c29645278c8e149a294c6470a511f163fa87e88f731fd43e247318fea1cc238ac7f50e291ece3fa87b88ee720143f5476b900a1dca393c8050e4d1aee3f686ba8dd71fb437546db8ffa1b6a359c7fd0d651d463fe876a8e9f1d443a7473f8ea21cfa395c7510e551c663a887188f631ecc3d8479f8f661e7a3cac7b30f291e363d9878c8eef1ecc3bb47698f661da23e5c7e10fa11f1e3f087c68eeb1f843ba47678fc21d9a3ddc7e10f751b0640886c08f8320443e5474390221f02206c74308191f4e3a187d68f571d0c3d547818e861e023abc7430ead1ea63d487d48f4f1f4c3d3470d8fa61c3235bc7ff0d6d1a5e40686969003202c34b47eb90061a5a3f2c8010d2d1e8640486968f07201c34b46358fd618d2360c7e50c6912d63d084b4881b1e0c20640138d82004a35dc6bb0025)) (q (ReplayFast.packedGroup 6 0x16ac2d48c44a4b729042d98c7a888f10142235259896625a292bc65b0ca2195c66f52558ce214442b342538162094a929c8eb11ea0c744765251834a070a927c411094149360b59100a49714740144f998c9a3e62924c2fb1e65491e17b838906d149162aa9172a48702bc02d509f85c6427c16e524187961274275523f856a1a1a2fac51f06ea16722f9c5f3012a17d2318c5c50d3e205439887b9050618c42a4523d808601da91dc03d00a548e602d80590112006c1a752378b6a149a8eac64f0a12475433c52358956101c2144f999f321a72833c02d20cd452e362867e89fb452c27e52338da201c2918c14d01423eca917c27b04a9060604d81809a8701740318d42a45b1084321474d8f621d32910c47503190736016805d01760534910809b0da61b3c37986bb0db6073407a522b82b6110407b5229840e01ba913c24305e14896168880e9f1702ec7c592208d6f01840cf86b6a44700b4910c09b00e1487e29b921d8c7a10ea901d20306b9486e1038072a433144429b52178fee19fa361c6c307d148560f38eeaa42717142a352118d9219fa907c1e31dd5203e4078fdaa41b1d9c1b0519989564662905c6790d821fba904c75f0eba3d5436f800901ed481e28585a90a5148162888538a4071da43fc52018b0a160c288853ca3ff127478a47f580be1fd22b7c5090a4d15ae2b786370ad537ce0a68df2a3fb14d40e151fb8c6618a422151f986ee16728fbc2f906d137a633086868deb16dc6f440fb839e1bd407d51f585a61f548f9c2eb23e31d3c40d51ef85923dca7c3c5110ad91eb67c384f90f221eb28f6c05700b600540c480969efb054c0aa8f7c9ef73dec17651eb82ce477e22b811f0211476e01e8058a2e70f441a850e18a321692845c089010e1a9c2fe506185fa0df2390c0bd02751c1633686aa8daf086404e86de83db3e4c0e94005857a07f400281390006003c36b40058e0a3ebc39086d503da001403746d784261b5a371c04b02b61b8a5d7c41915f30c2c3214ae78436073a431c153017e044c380480782fe1f2e871867e8e7724c432789bd23b6202439d85e513851cee39d91db21120b2432986290c4619148b989df23b6422431486450c460b2439d91731012193c3e585ef14d91f2e8ed90890c52191431182c90e7645cc431864b23b64224269880904661f2c2c382db0bee201c31486450c460b2439d91730b762b9c52b91df14652b9e57383f3012d2b9e28290c70749201e1c28f590a36106483084648f971cec8ed9089101208cc16484d30c52188c3229129026605a416187390e8e1f2c8b982dd211614140ba82ed14191f2e8ed88090c9e1f2c5d485e5175d1f2e8ed908909a644a40b482c90c964384403473ba3b6422416484d30c9e194432986290c4a1a5423391e5090e44a409982c30e761ce43e5874715f22b9c870d08b21c20bb2845d1db0c96467420b84d32252202485683cd211205a4119908b08ca471c18185e5012e0fcc1bf508ba3b620241e690890466192c14d908b07e647a632191e7879a165c185837ea3cb26842558984a3c7105c8f0c6290c4a128424f813306c60b0c8c9858e8e7b14643148627217a167c1b181e309221cf416051df8c4618941b385ab23bb1e843e5858ea3b719444c951d982660b0a57ccb87101216ec5d485e5175e2be42c881e714192b9e40485bb15c62b442f290ad15ce0d8c2c751d783aa007c04b51d58fe21edc29351d38bba474633486a8a39f103c8e6c6730c8547162da91c4a3970c6c8e4c50b0a4d471e20b849f224611928e2c3190a4d4496289905f224a16728e1c377074d447629c8537009244723a0c4b10e821f428e0c5bd0a1e163a8dfc5b7037a08fc10751bd85a60bb2837c06b00d241ba8ddc4bf1d9946e63d987dca36f141c79051b59b8a39a413f8ea0a3673a646b181fd1d5546c63c28791088946be32e850f1e511cd63348734a35b0b243554d47840e351a6f4c1bd0a5934ae1ed86029a4f37a469583891a4d37a61c683931bd146ae3318686a3530f7440151a7a29613ea430c06b00d2417c0328021002a2182698c78d085121ee2dc887a9a5f175430a486186760e9a42ec06b00d216d42d5885d20be2182170c64505aa0b82690cd211a5e09fc69851a5840207ec6a84e4b9a7607f472551a380d601941f883a4a343191433d519f8a1614a28cec06b00ce133c251487b80d601a42d685b710f5466e1b38490a333101c215519780d6019c8cb4f758cbe3dd28cbc411094915362a68642a32b1e843638602a3271f2c39d47df8fbe1e8286cc7a10f76149a7e1d0d90b2121f67e1869e8c0f1e84363860690f721f482f887aa32301ac034907aa31f1a3c8b9518d8ca646227b6cf6d1029462e8c38284a3130a1433c91878d961fea8c2c3ff0749460e0358067203d4606364842aa2ff1b1c3d050f3a1e61e0a8bed119085145ee2eb8618a2f3191433c87f122ef1edc3b9862b0a5145d611481ab03a945ce2d681e70fca3f2416046b3836206cc321419b809a066c35951718caa1a7a8b7c0b522db058c04b516b87a20d528b4c2211eb9459e0b19146a2cb02bc81c51639ac600b46c951618b5e44ca407c80f0fdd457e78f867888bf106422f83070c8545761c683891a25456e3228fdf1e1545661218f30a2af18148aac6c70fed0a261e886a88503) (ReplayFast.packedGroup 6 0x3d82743d1db1d0d4bf632b84bf25f94a7e25f929ea76f12dc16492889e330d9c78c84950c5e12dc2c785bb26014ed61879234a76716fc95c53b18caa2f8a9d7c2430c094eb6187917ca75708fc8fa53a9834615b29d3c6890d16338a9d2c3cb06fd4e8e18b8f60a74316ec354539f8fde19e29cec4b723a54e6e9cd85b90b5629029cdcc250b5a28929ccc019004e0cda9cbc62722f944f6288913ca72b2edc2588bcea4b7496c2d385ad14854e4e329864f15794e46120820a8c6319643185211a42210b29c7c23f05d54616032806b0106023c8c2538d880a45f29c5c34f0ad54e2632686530c9e2b929c3c3cb079a4c029c2c50f0b7a16429c1c2a30ce94e0620792d0a6ff0224273537d8a2e06d286bc7fb21ad4dee11081f2a6f31f943cb8f18a35312c48d44c5185fa0dfa53aca750b5616b451b4a7594ea16e462850538972414c7834c4d989a16ac2d685a7146532d69bc8cb50b5a295a9bcc5a70b6629529b1d3630b5a169c53b5377a6ee16ac2d68a34a6ef29cc2dc8c4ea6eb16b42d389dea6e747cc34f5277898249da9b8c5a70b5a29829b7d1571fb54db62e28602a6d715b42b483d1069d4b2e20492caa6331a3498c53698e8e0bc29b3c5bb0c094d961858536a6c733842d98a72989b4d8c62685b914e10e0e17e8382a6c716c42d98a3094cb4d8c2d985af14c94d8e66885b714e14d862dd8614a6bf26cc2db88f8a6bb102424846a185a61a8265ecad317220b4c65e535b8ce214743214c95898212f464a5359935e12a44d153578fe63e329a7c63d0c724d3a9aac2d30ff928065028a031e0e28029a9c3d909f14d4649f84a912814d3e0e88570a69b0c3c99a52ada55a4bc29a5c5110ae614da9a4c66f0c854d1e2d485ad11e94c4e2d49312a68b25d425889aea5870b4c78592c30fde13cc78887d4a687269c258896ca68325042588938a67f26c42588976a67b1044024804508754cee1698f30a67308fc7984fab8b8e4bc47d5917092fb25ec254897c8d8b1b1433c53378b7608d430c53358b52457c8e453338f7649c2998c5b70ee54cbe69891c8a65b0c6c8e58d319a621ef2995c4072653101464641cd809a0732993c7a90ec14ba618e831b17850e069748380a5fb1a7497e84f8a64b16d418e917ca6470c6c2145321895612bc4cc531f8f661d2298ec04906754c6e2e386550d394c66203917ca62f0c7488b5315895612bc65653138b5a281a988c1db1a114c3e20286c0a61b12bc4874f218a12193c79052978a1e171c94b50f58a7e14e419890f49f130b247c44ff59fea186a94dd1f325713fe67fc861a8f2b1ec43ca878d0cae101425f929aa61719c415453098e9e3faa8bec64922f94c1e1f88504a60b15dc343530387e2184a980c6610d514bfe32e86470cf54bf61ea85bb0c254bee2dd858ea5f34ba41bf52f7808201f257cc30915f14bd62bc8612a5e704cc25052eb8b524baa974c09501124ba2978c50f0b8e163a977c0b704994bb61e680969887310c2db85b51461310e53285b918854bae2d685ab14594ba612692dca5cf0cdc29e52e5a5ca2594258897ca5cb12cc257896aa5c74b741bf52e1826644a296fc5110ae614e296ec3c1079a186296dc3c106fd4a862d592a09023204440d52d9880e482a96bc68b0a1616a496ac1a90a514776345850b0b524772969c60b0d514b463358642a59f198c2b852cd8cde15c2965c4c109214b2632b84c10ff94b1e079918ca58b0b2c87152c385a6438a960d2010a7d4afe328867aa57b05a4171474d8e9a0bc295dc5af25553fce7f98678a19b16a486652b98cb20b4c34f520b8d16143c327920aa56f19a42888570a56b1e343de52af879a08b495752b38cd215c2958c30b05fa14da939c5bb24e54abe0f980270709434e32790d32381051e0b38146a55b193486952ab8ee64aa63f8867e975f2ebc1c2529d8aea144494e52a78f1a10ba952c5090b5e436290cc57524314a8e3ed8602a543143c883529f8caa171434e529d8cc6159a94dc42908860d6427c52998836190a648c4c11921406e80d82eea52f0d0c2a347cf8f8a1f3c2ca529586363d82871d0e31e154a4e2e29170a523057c04b51078d16441a947c6890ee61fc47ed528d8b4e335a943c647250d4a2e1168614a513198435652878d1616a42859106a45333842d78cd2800b085c002515388aa454a789c6591e2542de04d90b6a427028491450678136419a8f6c6552425469605791ec9c97469472546d780ba1b5a223c651088d486e017921a8d6f013435b51cb8b52472a82bc09f20ad45be112916e8fdb028c3f647eb843a1faa146c1ad0519491e1d69246a50b04b4921524182d64902941c16b23fd47ae06591eaa383169c8e0528185a61f523f4c04b0fd149fe1158f5c90bb16e442e449b82d6126a792c2291e4949f61c0837f08220bf421d504b879e412a93dc3dd09f149e62ba86870ad2159c1178291079e113c8328fa30a753c6e78d820ca4ef195c34e52758e4e0832939c2c90e0949c60de85b7226549be11181d8851b0a340eb526d8346075a935c5af0a4d434e8698678a4d31824933d1550cfd499632082a8a4c70f34116859b0bed49861e981710d4e13aa573c19f15cd497e26c9128a4b312ac92c458d9dba3b9c2c68e98a4bb497492f85b10b5e310a92fd25d19a216d4626525d8b4e))) (q (q (ReplayFast.packedGroup 6 0x9641658282a9db18fc15654eba43a14f2a74c2410b664dbaa73c6b303e5484e0169212a7eb044ca73458f8b52163a990c5a927e925f6990897ca55f166c95751c98b52472290dc09d2435404604d901096731a2459c4b4b8d122d2a8d7c68b235d3ec60258fb09efb052c7be46b580be1ad2904c04b241149e63319278a9cf0534a484f8380763e0a998c647266144be27c912f1ef145de3239176a9cb12b43c154e389a61412a70c0471ebe039aa6fc6610d5208cc94454dd8fa6174aa6dc6690be21aaa8aad1550cf153661238f30a9af474c2ee87350ae6405430a5403a8061cd29d1c4b3274553560238336a9a7135c28254d182c640d28a2c6a90d5a08cc8a242ef84860bba872c5e121c9533e26785049ff33fe430954cd8b3e3c942b854cb80ca01ac1d354c980ce01ac25250f7895e43daa63d46128d5531607e82a8a98718e431d80d4a9671454195853696d352cc5b484b316ed001604e8004a98314fc29c8515066d4c6625593188ac7158c32154bf82e20b8a9cad395095e12cc5de4cab89625062646cc95191a32aaa42d48517694b9e28b92e696d7072c5b553c18ce64f02a21d257288552f6a328618a977068c7c7513f84be44faa5cc5db29521862a5bc1e7041552d62659128a96712ac2568b66a9170d0c6514b4b8d1e1a2c5a550538952414a59cc68d0d1e2ce294cc32b082610ea58bc5b90b5a2c5a725c5d50b3d2db62dc85ad16d9390633792989c7f078ca454d479d16351c71f4d499c963a346a482071c8152660359498939f0b4c16889cea9630b4416154af878a13b2a56c083011a0932a55c56b287a3d32110c22103e9473620b91cca71750f49c5549f812a527aa54c221044e167aa53c22103e152960e58b8ca7a302149e854a382ce0422a50cea11ab2081c7294d2f8ae634baa4fc0890499415e0189056a93b059c0658106a9370fec30c549985fa00a2a4bc2fd25ba0df2a4ac38d0fe94b9e00c802725cd524e0e58c62a92302ec07b548f86120df2a46c2a9054a05b408453cba8fa51ac9e55421810a5082a45c5bb0b3d442e0818f8f2216522611781d4a90f0f3c1a85485969e0b2c57552ab8c8a4aaaa41c2d105d9520628990fb0b460694a34547f895e463aa3ec25f239951ee79b91730c2d4ca6a0d932918b9462e326918b1fb5516e33894610c855146a28945aa8f3519c321547785a229f2a3ac7c10b2151ce11f8208a7f32e041688b26a62b4fe498a5471855251be0678642a8db021c04282e2a8d719cc94c52d98c8a4b62a34c5a30bb607c2a33c26104c600a2a30c26528c1116622c844d0c85519604380890bf9518e322920aa8c3099c014545f878a0feaa2ec23103a9516e57d82d51535323625f8c8c95071a7c34e92b905a22a0c25e8a809f1f19cc7c754598c820a92a2bceeb164d2b4e59b8eeb15a5515616882c0a8a72bc416a8a8ea8a30b4c1688a88902b1cc440a40c7818e032432154238c9a508aa27c16305c551360e58f62a897091c8fa54498d0a3b4aa23c2d12525511625692c899eb33d489054438c9e3262862c41d06fd0db61d290c506da1c4aa20c5bf287f0b4c3eb4493880e12ac249543d8cde15a2a1dc50b238950e63268651194150de17d83528b1f142c2c7543588ea0adaa19c2d305d550c62038405170950be32392baa83b0c74a0e542d89a6474aa15cfe307d1509e32c82d3284d124e24987e49fb3195c7ec869ca8534fc410754278b7e50961219372a847195c32c8aca90230b4c40892b8a8430224277541fa83e12ac2568c28a83f31742598c38a83b0c6c5e346f586361bd26f5c31d2839374e6e986851bd5507618d8bbaa837101c2048c5687db0fcc1f68096a833191495f53798d1612b49bc54178cde190c925c51b249550569ad8028864f0c9c21d5413881e10eca08c0490672503e01381c29fb33f6422252fd8f0e4bf2a06d19f0a514e8625b93a09e3f16a478f540b82220ada987d30f0f6950263938746a80f16dc2d48a72a80b3f8c1f246c584861b12a01c5dd23a6185480a8612a42f1d44367519f8f76485a78fc6791e3e467aa00c31d06362f129ffc31d06362ef23bac7bf0e323c021cdc77507353f367e687b4a5370b4c2df929aa7fb02043d384c4a3df1efc3db874f0fb60bac8f78604a62b4c5463553e3a5124f8c27353fb8f6645829c6c31d27191f1632f87c4a7f312bc2548c5ea7ef198c2bb82b30d0d4c1633382b1260913f61ee84fc94cb29942d385ad0b52299a645c4bd097e322a9fac50b0b214fce34581a923914fc639587be9e37090c78d53ef895e12a45e653eda7a618229f5c2431de24f4c17553e9848645643b982c90fb64d9c7b953e78a1e19742de93e5839615229f1cf7307a64a229f0c3cd15f20e129efc02708414bae3de876906c1310e9758c42a5af191c96b53dda56a14b29edc31d265d4f661ed839aa7af08c40f653d5811213b29e9c6c70e954f4604983faa61316e498453cf847e3c0293cc51124f14f362dd84b726014f2e20c8f2ea4d3091c93446078486181a9e4c6690d55181e3038f3123df16ec8f753c7848e27ea9e2c41925a13e561b18f94a2ab455430446078486181a97ec7af10264bf2984c17f26121a5a9e1c2410c094f0620c8642a77f090493453bd8b7e4dba9ddc2430fbd124e3cb8492a77305fc8d350f7a1ee) (ReplayFast.packedGroup 6 0x8d4896878f0d3a204c40d87870e9e48d45ee8b57080a0bc47ec8113085944b65e98bcb0cb61a7440d874f16a63fa457f46b9ab92184c30d830f2b9617542dd8235096e553435c84e508d244b4aeb95d50d3a2064ae387b1179e4fbc27d817f16a5575e3c795d598062f6c5fc9315246a1e1c3d784fb2b8305fc5b2478f8caa2f4c5f892350f1e2d74ae08b08ab8f20643d888130f0e48d45f693ef09f605fc5ab512d918e22fc46588c30caa408634e912d24691ae630985d91fea186caa690212b8e1ae4ae75577866a199428995770d0d5726309954d2b9211dcae384790bb23fd4810861aa5fb2ff45f18c1517a612bc20292fd0851572e30d90b32b95400605f86d30d9e1b5437986fd0e1a1d648008138ab97186c30985d52272572cae98ee106b23b52ae9c0b12ba304c402d55cf88e611a427655cd802a0084ac695af0675572e30d80b100b604c476c55c988f211c427255c58c26186c23984d11e8e02acae295c786ee479cada55c5874a0cd4892879cab6b447419a50218d724082aa6d1912a99559e1689566a6f316ac9bc45678a22177433495b50acd56de28885dd23a619a4adb8566a693103c9a455c38c8a3cc2ae0c74f1fd156fe1579104ab7b0964165918eab77079c74544fd896213f296ec63d0c724b727b8c1e71087090ca9c483f9e163dc47754839908620fc25684a91071210e8cb883d907a12cc25788399072468c42155b9865a532aadbd04b269556d604780210bba20241a751dd8c8e4772870c06b00d24382a3ac63b0c7e159a392d4b703ce51d439251598b664562ad9c1e72a7156c67e48eeaab5f023c045919708e611a427355ad9b7209fc71e55ab824e039aad4c083002a015aad3c4a509cd569621c833aab47023404582dcaab719a428c955aab43023404582e2a9d316fca74559f865a4874881559d925212bc491559b804a1074accc4a52a3a127a949c949129a4a4c4a25597930e12bc4d75595895e25faac9c9270956248aac8c927095224a2ac7c4b112515636034806b20bd562e26c90308fbf19143ef5589896e43e207bc0bb02b603da206c40d00253ea67d485268ea71b4491147118e221d4aac3c50921b156162d493f2ab074394404558189c24262abfc671055955f62c2943caaf7196434482d510f955e628c859ea7cb19749f2554d8bae553430955778a6e14e41358049037e190c406841f005155d62bc92f52a9b553430a526fa97649bc30a5573856244aaab8ce791bba09fc767556f8a3255b62f2859eaad705c427355698596559e3478f30a7e3079c90393f11e0555960de9206aac7113c7a64309861212641c25449894a493424f51ad85d616ec8d64ef9a8923be2ab0d11721dd557e321857100fb3e4c03e555d8b764652aadc5e50acd01f6117829903a500fe01f807caab315dca01519f837a467c90352799ee649e4980555787b61822a63d4c70051535e2ee857329ae184aaaac5e52601554e33584e30d59554616a865329e6461c7ed554f8cd217942b454f3839653ca0c2c4f50309553698090151ee5552e016809b00de16e4911511f8082447a7e6c4ab080e142c18e923706ce3f328afd15f23953dae7b084051ed5552616a954784b20b028cdc409233554ce1e995329c97146472540c9818a0324250554587e20e8aaa1c5d52179516631c9458aa83068c14f9148aa7f053c05186e48be717cc2fb83d30d5954f632e81cb29dd54ee1e18354aa733bac1658fd6aa6f396c75581db1cf141768f891bc8bf317e482e85faaa6b3ccc00d8056aa6708cc2fc429783b2075414b8f92aa6302fc07b552f8d6607c2a96c3cb20c106ae0d5855703a90c061808338aa571acc7b34dad829e36b2a94c2f9076a0d22a93c5b30b5e2862a92c6530ca22a8a1fec08501260ff2628c3c118a1548e1b1849eaa4304fca8cc0172a31547e12c82c2aa3b05ac09f551b82de0432467c8cf185e03cc55b5519804a0ce2a8bce7104fe3b1a3abc7570db15456059805aaa2726a4450817f128954464b18957097a2552a87c0b307fe3eec1fc83c1074d543628885750a7108a60d5822903a5528e06594a2832b02bc0ca507f821a042c042907e86af0f241818356a3e74a4c12391f2aa1725344d8817f1151542617e93a4850f012c0268286aa0f0ddc2525505899e1282a5dc23103b14dbe0b6810ca5bb17742b3528f8562199c343520b8a224f2c96f51c1855e097ca5d910aa2f3191c8bc86250c464b527f8c64d0d12468240bc64f0b8e1a723d2c63d0942129418593a48ee319ac35484d90b270f2c1be448d898a04ec37f87a4871716ec3eb42d7a5ba17642ce42b98f8e205a124c37b093d06862df864d0c8a143c7ed87d71f324dbca7487f10fee0574123823b04921f343e386c70b2647042c885470a924db41db804f05f2072c37281a10ee2482c947848d07160da20d0c2b903420b5c7f8510b855e442a77fc3b707620efc77f4f6d8cb23db43ea500d814a4032a81cf9303ad404e0b89012aa030ed417c834683eb02f40a5813a836707d40f881b30b3942fe91190bf0fd1517e05984ff28bd53fe289859e9f133e2430c54fd8bae1852a7dc5d70b3d53e63c387648e8316c43a054f786c61672a7ac59b06fd49ee258927aa9e7096414154f1882e1364232540d8b6e50323a1c7430a9546068c08678a9df)) (q (ReplayFast.packedGroup 6 0xa34030806300be342c68b8d031e9a448c21e85410012002c9178d10851b1e9c686828d1792346a146d1431a323d5c1d9811d1a02012c3d38d0d035604ac682814d0dca1eac687860109ea1b0c1c3828d1a2e3d3490484e8851b450c68c915d0262476a0d6c55b20a244ec14681ad060e0d549e081d6823b047468c80b315090476147812b1a0a4c548f4811d02a2052c68d8d0308c2345410a91ff1a2d047608e8aa4868f0f34113903e851f4c548f489cf0211047698a91e9068e3454687811d212248e4083805901121174147801b1ea50d1e1a38d13007a409c687434785ea0d641d781ab1eae343c027931523d20474084843d068e1d7436f805f1e912bd65ab8af4a0670ebc1ac903295eb04ac68282151a2e0ebc852805b23b601641a48d0d010e0224689801900361d843ae82190c020d640ea87a90efa40342a08af486930ebc02d91db00b2021c689801906b20bd40ea8541069153b6342948582620adaa3bc5130a7951be17d9244981b303468453ef878a4ec627f84e6a69f1a9ca105315802e3e82552caa51a194c262cb84a1070915962b085650c85158e2af8562a5fb1a942cc8642a4831aa431b859c835b49040d681af08a949060138352a47709949a7935aa41310f424384c4a3fb126caaf501fa4120d1a5e4d01f17913d5e0518f56a0db0d6483651e9810a57446875143900a343a7abc12b1a0903e67ab80f8a25b044402d50e7860a10ea1a5c44106953f2e0b6810e8e1f068c8fe40cf853a190c40680cf1e1210820e7c3ad05ee0daa07dc01903a9003e096805a80170564025827f00121b7c7e5870f001e073a004c009001603ea79bc0cd28dd28de51b8f36a0a3156c89d8350a07f02c404b5021829e085c36d4f49827e340a799c3031e651fb64069142842b3f64051804f075a018c3d38d0d0356085436f8151029a052c68d8d011a06032e065811f1fed1e9eae98d0e82df05bc08444c7823e429210ac3ad05f21d741a485412a0210f4051804f00c606ac10a8d1b02a213d422086db010234043bc87a7023e1fb47a494a30bfe180404380891a06347c2fd848f0d32131a10ac75d2a0210f410a814d0296340468189cf294508560d5804f00c60eb405186dd0eda1b6c3ae8b571f9e341c80f8d15042a13c48ed805b1a2602140448359248e5404243903ea03f44e42ad9310842b0eb43bc91db1a2645741ac83e48357084410982150432342c68481ab1a3d3f661ac8d13007a3e865ab80589e930ebc1f2950122ba110491d811f1a0104ae057805b0256343a391c21d03de1c8c2e7430987960c22628c101054d30360ed8bc99a0e41446874b578262343a599c39d18a12bd62e783870b0e0dfa555c0cb21cd2a960588a85939e016a51bc01b1e71273e08e8d0e88cb1404232454d8aa61532465c09721ca42641e2861890f31a2c43c48c78b6e16d451b48c395c22e941658b409183230454a82d515e9230616982d11509115622a844b0c8522fe45f89d113ca0b5450848bf939e278c16589f891775144a4248798d1a1a3c59948778b02184a43ac01b06a121c605d8fb090d7135484c479b9fc60f9a008cfb3241200441a342f1880e1e6c24842238446093214bc29705e21a1c402c1312a291ae605988048d3b16dc79842f1852e553427f82f08ccb0b4ca3b45d995822ca41658b8289d710242214445a952176c30a42f18cca18e41e28f4909da4f440b59506852f572c30985d50b7612dc178907d052e11b4239847909d61a2435c869d1026176494784b70d3a204c3448445118e22fc46288b10c92101428487e704b222d22eccbcb17c217649988a168bb312cc2558bb908022f72222c4b70d3a204c3db85d917a611145e845d98d1210147ec80f31552176499889d28bb312cc2558a9f08022a92275d54d12c50a5e178907d2b96184c2ea85bb096e553414b84e5080213ac23b954d0bb2300c4658bc9181a12c42da864716221a3cae091a68bb31ae434e88130bb21e3e4ab84b1129d1ae632b93b08bb32564344878e89d755349ca84eb0bb21ae23c7c64726621dcc3a6c5b51425176632a869d0bb2204a35ccbd325fa2f0418e8c048bb325644a98951080a1e1c21484fb863a253a275d39517b630545f58bc9181a101418e850909b710a43c587bb246d0a5eae584b70cca11c423482970c36553426d8c03262a232c11a86b916c9136e4ab86130baa16ec9f7889709b61a7432a86591f422aaa26dc8190f6213ec0bf8936888b49c450a429788d20bc483e95cb0c2617542dd84b72a9a10049ca829710ee21e4438887510d6195418e85b50d3a445c4094297ab9611a4178840109b6186c332868708a6112423886130baa176411a8ff52a9a025c14b844509d51ae60bf874d09f513ae332826923d2407a222d3950b7612dc920946d088a13ac35c8b6516a627ec5a88a8b15da19242dc957a8d73258c9ca868923ea2a9c55089d3153e192498444eb919622ec8fa88b0888b53b4321826528d10bc630985d91fea186caa695cd05e205acae780970156111492084ed09d60e94abb444585e205acae686130bb2553423695c509dd0bc6309861b2b9a0c3cae585d50b7612dcaa695c90d7211b423995c505e2231c45f88cb1182230c32d902085e355341788bdb17f230545f58407246a196c3c28791088a03cc9478ab285e3) (ReplayFast.packedGroup 6 0xd0214fc29f1a95510e01d9018868f01ac1a3411b82c2046aa1ec6a72a6550a628c954ea82b0894a2750e78cee439aa00c66b2b014afe32492be9e3312b478c53db84ce51c29dfc5a927b5435e32290d6a65f16a499741cd822607329adc5b3277d439e326944284cb09949ad4f5385f6439a5fccbdd17f212fc5f6444b8792448c7a6844b0aca3d4c9c553d38136060a9e5c1532a61499631c9264845f08bc0ec52038a12480a9ded1d31c9e1cd29dbc8a302fe251a9d0c4b1063a55829c8d4831fc33f847ed5385895e4d4e9cb91a0a67b142439292b514a144be25f912ea62f0b2c91753158cbe0d0c28481cb0a954c463b983e10f5e46549d084f8a5db14942be52eb8cba53ca933c5b7035306a493850998b6e468226ec4dd213149168e2831925d5480e9018f6083bf072c0ef47638ec640ca3cac4af0f292e162d88b8482f305e43ff523783a206d2917c2591ee9482e32490f2a3e3195c1688fe923e23de2904c7b70a0e149a8abd1570cf103c6259931681db03c40768706a4074ad429351ff865a4d2a8f4c5090a8d3a260e58e88a0bb417494051b988224cf482251a7899e4c028cdc5b32721462e2d393bc80870cd419d8043074945b62d485b71415457628785c70a91454604b84dd229f034c25151438bca42f289fc6470c922f4289dc5190a3a07ca87fc5a30b3a08b42fd4b578b8a2d5a87ec0472b4943d62bc8538823b0a9c154822f023942861238eaaa123097c9e5501b895e1924347901b276e469a847c2c90d611f9e34782590fcd1d5e26c841721f10f9e1d783e6864700c4191875700e141ae264863d2a0d36e671e8e5304fe36e2827d40117ae0c64613503589624d4a813c14d03053f66229951a8c6b142432d8634815b144c26494772386069402080ac9f43155ca5d4f8f8cd213547abc5ef0d51379e6938de69e9301b40fe8d469d273b241a74e518032008c0734e4f845e41ca726c0872141391e0118027273243d419d4e458086418a721c6690d59355681a86ac9a9705b48a64d3d85960b545b24d1f87820df268ec3b722a1346e0f38af49a331e0c31585269a2f16448c982c09a2b097c89f94149a27413c3434d0f883e10747974d0d8bae19ac3554cbb95322a4c3e88a8c83ef009c0f881f7045a17d2657c6690cc21602656c37720f532a6018809b229e04ea653c1270d71322601180170385321ea148528990b1a3c8d04b8587ba180a595c5d70d55176e2ed906a94a30c7491b4a49865e10ea4cec25f055e038413c488984be0abc87f434186822674328864f0c52192c40486ab190e22241648b2b170a292464294d71952091c17587470e720b040f194ff1a1e3222524c341133a20243288625111629221a0c99d0c9a0d04657862514b6222e0de940c868319343278cb30ca62b543288c8f068207144458a5b194e32ec120867f1fda077a1a0c64d0c9e32cc2888651191e192c2b8943d06820d345fc8a51195a0c3c901867e9a13097c1578f8e995b19343278cb30ae619dc9004a518c9a222c3298ad504be3cbc326864f196614443298ad50ca251ac647499d8c9a26745288cac996f3b3c74c82bd1c112946329864d15aa222c3278cb30ca2323c5288cbb0baa32dc2338c5f0cfe1fc43db8ca7195e472c5fc4ca784be482a597c563055129462dd864d1726091c33f87f70d8e18142d98a5a933b34244ce85dd1952343465385a70b76189468986050fb61f342c88b2f03ce2942689ca5104862e2a688c3a9074a0bf41c24d0d933e24fc3288d0d1a2242245954d118d4e0b246888d0b0a090bbe12182ef27a61812688c5a70b763442686c5a70b763434688c3d524ce180a686c5bb1a1a134c2d386510c4a19fc3f887cd0b22343e0f38a489a1b192c35685050592342e0ba87ca933b193c4ce4d098c9e17944ce4ca98e7632a2683c06b04624bb2682cd0503fa080472683971c9d341668282071d1e0e5c7484d059c860e5c722428d851a355469e81fb1a95328625c8ca09a07321c25f8ca49a0332a46458cba981b18e432082a6979351742cf4b578b5e142430191b90a4d0e6e25685ab06ce0e6c8cd4301a1f60c042ce4af58b4e4e12552c5bb29fd2a1616a825901e6462a4e7c1e72a9121d63f082d5026643f440747a785a64e3a392c405063a12cc21444c986ee168a056c077010e02b420081f28927192424943718c7e18dc15243498b6616f42878724860f0ec40ae86da851f08cc8b6428d851a3a4c1008e50851b081c0fe8e46842b028c84741ad86e242f20d5c08703a504ae27a84c88237046c084411d9f260752004c0091a39002e02b913b10e900260048d1f00163454922801b1f41002e0048d1f0f4e34340d591431a323d5c0958d05023a34040a6804b075e002c0888fcf1a0e06b436f875d06924c420d6c0611a16076c684855722e9002e8a18d190256341410a8d17023a340498a800b0882346c0d6805f2506340a0d6c12b1a0a047468091431a323d5c3d38d0d03560ebc0a6804b0dbe1d745ab83491f9e34240ed8d06801704ac682811d1a02450c68c8f570f4e34340d583af029a002c7ec801080171e9c68681ab023a34048a18d19075e04ac682814d1eae00347ec901e80131e9c68680091a2a450c68c8af5181900268a18d1907661e9c68681ab1eae04ac682811d1a02053468781ad1a12)))) (q (q (q (ReplayFast.packedGroup 6 0x252489589430dee0c6c3c5876706b90d6e23c894108e224f423b893b2b8e24dc1a1840507c20d6c187831b062e250c49c8759129a0d7c3e487ad0cb612dc25c9301127e16ec05685470a1e251a1afc76906bd1d663ca8819253d1c8690c894286bf24dc1f0834306bd1bde49d847908e2571c49b929512791bbe049837c8ddb0fdc30c41ef8d121a3c5a7419f833e086c0f746e78dce052c0a98db08dcf37cc6d446d78dae054c0a681591bed1b5e36b814b02aa36ca36bcdad1b4d1afe7928f4b05491ade1e694f4801741442ad80270016021c0ea44639a96118686190a68773017c40542239782308c18d8c4083572a9c56c834315850586042809307fd052680795cb126904e625e84b917d504660a8815b1b69043e0d58056819b12cc4a8406f930e12cc4ba40339b2233ec67e806f2172381c05e803304be4414afc8d61005a1ddc06c86e70dd61bb437e86d30e160334164927f1d2e0274754822520ea0934710809902963eb40c1954b244612c4798409d805a02740fe8222819b02f402f8ecb02aa41c43908e97090e45a47928f5d045a3aa473a82a5012202541088ee30e0a02740268673010213bc1df8ede806701bc85c8e071b2200cc0118025019a09e4afc8d61021e044408c816d26de3f6481b4119822242e470380bd1d96055408c8faf02723a5c0028f5b1d5104e608890b91c0e017c8b48f251eba08b47548e7504223b8c04e804d01020efc7ec8ede823342e47038ecb02aa41c409c8e972b963d7411686af0d56118ca8d410f805a02f406c86e70dfa043c75491690d6e3a5c0b690711d95043e05e802d01b21bac36986e70dfa0274111807103fa0e1c74b8f251eba3d9c1168e751d963b8c02681550dae0efc1dc87211dbe3b6c2438592806701bc087811100660134418882d104e39d4165829f1d95043e083810b210e05b40b095530a0a3b2c710900f2a1500ce6c8806f2172381c05e803304f257e46b0802d0232036411186e70dd61bf40878091029205b47ae81391d960af474b410f821e1adc75481fd1d2e06947ae8f67045a3b2c77181550dae0efc1de8edf08c23b5a35bd1691d2e41c48a38eca806709b40198fbb1ac100ce6c8806f2172381c05e8e590066036437586d3023240741114119813604647104223817a3e6a037cfbb0dde35840378e5904f2441413082231d52529c74b820111c6239447382cb22ce3b2a111cd911ac21bbc03782790c7619048828e591bb2081cafa88e311ca239c7e882cb02c63b2a037cd911ac200b43778dd9017601bc7549169016a088c74b8e750eb25054765827f215e1bc437b86b70d7e0bcc5738541293e093411383511dc61fac76b541582c60894a0a82dd04be19b4154475982223d6a037cd911ac200b402e86ef1bb2027403781a51e4a3d747b3822d1cea02441088ecb1dc6056413f95f71c0e3f4405d90430eb157de3778d911bb202ec0a18fd11f620ee41df95f680df3584377806f1d2d57de76f849d1db53f460888fd080df07f404e8d91005a376405d806f0da61bac06c811122c91bbe6c88dd9017633ec67e8e21022605347dd8d61005a026c06c8fad0dce1bac37786d30e161fa403780712a96060c13d84b1203a57dc7658f3124fe07f474b501d9cb209e480e820104c23aa4a538e96abf301040538076abef053c05d80d91f5a1b9c17386ef1d5242bc7ee8e74abeb02ec04e802d01b21b9c37586ef0da601bc0fe8e971e4a54ac73a90af1d951b7e03082130dbd402683690092a0157ce1f8861b074a02ac91e4c878b6e08fc0de8c86abe318ec31f8568a47b0e9491e83a2abdf57bc62385b914d157be2db85b51469501ea038a690b5a334aa7cc60d29fd0d6e7b094f906b557b61ea94ceabd716c43f255e98a124712af3c66d099e1ab2af2c3772179578e7498570abc318f420884132ada0e12aefc5830f395776398953ca10b0b2c842953cabb7191cac2473785961cdcae655d9952a16d4546460987ba1822a87c665162148c67cb950e90c702bc7db44bb8596096478590e3231a1fc43fd811302a202ec9fa87390e9e1bcc775951f05d61c2c030821310c6028491884bb0305575e12389c8abab3f8417655d18c7e18f408280d4ab9f078c72545e98bd242f2807d5cb201d45068a09036ab97572c4a682d512055736165951eab970b44165891aab37136492f866b0d5a54ccacd55c9ab8e0b44ace4f69a16a3da409f55c7927612bc4a055c5806e476ca8a83a896f72dec2e38b7c8f4b14f4a3b87a4ab830fc430d5533882e1364ac5925f2a66127c1e690b922a64432adbc17f1251569626c925f0cd61ab4acdc1691aa956066c68e1f02263742a8cd5192b314ede9db89aaaaef225cab0c93702fe255aaa7d1e7093d54ce20b84d924be19ac35692d12a6305a485a48c39186471aa73d4b5099642a428251298a2614e488e91249187114c85c91289183230446154b78bae562aa41c63b0c82539a144c4e105113f2e0668fca959b194c3268acc8cbf508c32f8aeaa8e312e41ec839a98630f841ed8c30a7a7052c9e953af8b664eba078c5b501e1457632a915ca8d705fc9c8434b87760d2a991c4af2645513e2b995b68acf15cc2b342f189560bc21b9c3732b3547de2d694b6a01b0ecc806400582aa0012836c3b523ed073e1c481ce9a970ebc836434189e2) (ReplayFast.packedGroup 6 0x30146bec64f234135d677d8ef7091e382a6b9c22b03e206cc0d892fc9ae316c42da8c089adb0ddc86d84a29ad7160c29c4d698b0644726aecbd9283a302a124c769049200a26abc4cf0c7a18dc24f85971a89354e81486429a9b062ca674d45899e1aa269cc37922a134de28f8592954b078c5524d338bca4742696c74f21ad34ae347891e9a53090c175874b0d8e4eba693c68d1e55348e79b810899fb1a3c28486451f1a46843f887b70fce10942b74c2d8c4618b48c04c23880a482a0aec5b50ec103be077815d231918c60e586308d371a6c1414ae78636142494a92b524d52b0e3a7938e90ff16f49d74871817e121c09d44898c8210ea206c48908191d8e32785a70b7a455a3b0c68d29c914ae2d786970c5614aa3afc5a70c0a16f42e18ac28eb316d49d04711aa2e3782387ce571c7a151472e46f98b564aaa361c5190bca4aca304d1f90c7a43e22e8c66d056d15b632392a48ac3130c621455f8c7e18ec320856d27ae51d2261c59d0b4608b4a9743d78456520a1a5c6851c910cfe2f2927885330cb490f42378b820f5c301421f8b6234aa0acc517034614e20a9c2db2aa5050616594f3230e3e32087d1c9067e163a07cc17123a20b7a07ac011220903a60339290819f1cac8fb407f83f634e2008c03b0346015c0878083010e02247ce80110016158403f82fb28c22b9c1a74011834600ec0878057010e3e7400885570abe033c01d80570106097c33887ad1f9e20c43218f09016602247dd946d2ab601fc688909a80ff00ec03f40cf8076068c02b80110106043c0438f9d0abe097c57386710f5a155c067807f8a6e070a008cfcf024e00447dd8fcf00fe04c46ae407f81ea0044074807f0076015c0438f9d1f9e068c08786090aa219c4088827b0132218c02e80f91ae638dc05d83b31f62054c0ac815b1bf6389c8fe8e3481f303d400880e9009600ec7dd81a3021e3f3c79f8057010e3e74304870f00fe044413d8099029a03e46d18d9d1b0e0ecc1cb80310ffe07f47928d7e81f3053402e80bb217e3ec41d98c2281eb0044074803b00ae3f3c0d1810f04f602cc79f88631f763af46b48e33024e368486081fd1e4a3a72008c03b0346043c7e782af0076015c0438f9d0346043c3048fbb01661c3c0088d610076015c0438f9d1f9e068c087860910c60264059827b0ce2154403f870f01d20044093811100ba03d46ba8e3b01760ef47d8815302b633f46fe91fd1c7103d602e8fcf0222068c01d810f04f6015c05980991e7e053407a8ec31b120ef443840f580ba3f3c4318111034600ec087827b00ae02cc04c8fbb01ea0ef41a581fd1e4a3a7a07ac14d1f6202ec6c8401181d201fc01d8057010e3e747e781a3021e18242a0811104f6026479f88631f7603e40a0821f06b240cc008875f0ec23d543d481270a82044413d81c3001215d49a580bb0fd203d469b81590c0217444078c1a843f05047dd8fcf0262356a0a0c1a30076043c7e7886300ae02640438f9d0a8201fc07483af0c121544338811104f601740a081270262087c6b880bb1f62054c0ac815b1bf238948fe8e2e843f0ebc0a68fb10176363a0a0c21f0a4a406207cc03b024e044413d81c30a4a03e40048d331aa61be43f440f9875e017410f8e191b0a053443840e98076015c0438f9d0346043c304854101663cfc7dd80f901d205046918dcb038614d46e49057218640ca0a0c03b00ae021c7ce81a3021e182407c80e90a8202cc7dd81c30a4a14d40a08df11a5a37b410fc39700620d6417a90330e220c920a0c03b00ae3f3c09880e90166376407c83bd0076015c0438f9d1f9e068c08780e90c0220c401d8057010e3e7404181a3021e18240e18535269615d403f80f901d2013c2a88671016602640448fbb0532557c3d68ae708063c2423d84f10752523c3ac8c53178a309c61b887f0d8630b43288359246a130c8d840f99f9e03a40988dd481d3047c7e7407f80fe3c947e7811f01f101fe01d81a300ae021c7ce8fcf0106043c30485510ce2097c3d694430a6a15d408880b3010a3cfc4318fbb01d220c4aaf90911e1205043b1807f043a08647008d451d22384c7478fc520ad01fe03f811104f63eec10f812708f613c411b8d571d86387475d8d8b072e419a3b1c1a31ecd1be63b186f888c31184819434b9c7635b409390c11b49087e10f821d0432384c6a290c1024e35f210fc21f0426353470a81272182360210fcd571c3a049c8608d8a81f33cfc07c8dc30426373a07ccf3f043e087410c8dc12a823a32008c15b088203e41a5400d8022003480f4cfd829a05647144cfb89320f2ca474c239dea0e5c6b545d18766086430085d0959b191c3248c70875b19445664073875a0e341f28fe300e52fae784843a95870bd45614ae7a782531a56ccdb51bca0b9c6e64ac3809e0ef47dc48318ce21faa405d45d0e091fae12f8ffe8f9310245bb47ad8c861da620f841d00511d9e5748bb305962d323accd271bce34a41cb8dee813b044c04e47218d5613ba37bc96512ea259c92c92be8c13495480c435f876618041f5435d8b6218221adc5130bd243fa159c47912820acc238893d08ee24ecae38405126e0d6c4a293f712920f841ae8f6121ee1e1c4a687af1bd213e42ba84b712865554997894686bb0c3c18d872086b70acc238893d08ee24ec49b834306b6)) (q (ReplayFast.packedGroup 6 0xafc15d83df260a2f021efca13072349c40de823f019f033c3df42bb95fa198454f82bb178217742bb93bd2be215ac1e7844f1d250afe2d4850b095634ac98085bb1f86079c50942bb84b246ba10ec6610bae2cac9808137826e08ac0d98d752a5503460688950826b57743c140d1821e01f489f895901a204d410e8bf2826b0c742da84b307bd034618e85b5096619842eb813516564c041648171026e078c11582dd057603443da87bd1f921e34160863308510346528850701a2167209bd07b1a6e53ea087c10f129d04d639a85dd0cd214641c89542821f01f489f8d2b021e2fbc5e68bf71bd616d425987830f121c945ee81352b0a2fca09acdeb1a56175c404938517d9043e09a913f095a04dc2da82bf021e2f541b3850b220e079c50a42bf826e16d4256813500fa44fc69582bf17b21a5c39f840b17a6474caa187351c9612dc1b182c903c6349c31982c0881734ac9ab8782872313a46ba955e857f043c09b41a98bae184ca7e91912482167480a8637165504de256813500fa44fc6958bd118162d6c2038137180e16ac1b393791e5a12dc8e98c050c9e143c81d92a0826f302c20384ad0bae04dc60291d32a861cd425b83630592124439e90d0826f12b432781370bae101c2568f8d0fe21ce43c38799246a0e4424884b70d5218dc33694fb241e2aa209bcd2b0cf504d65838b0315fe043e18e85b52631034612f8d750c8501f64a7807d227e25640688bcd1bd606a45f940d192b201f492e80d1057e44fc249810f17ae2d4c087886d10de0d9c2568d2b2bd61e848ee92870f2e1f0436385bb0b8207ac78c9301026a04dc25b849126ba102c5e58809179e1d041ae831f04961aec36f4493895a256403e925d17aa4ba41efc4071a5645f215fcb0b160e2bfc581810f863a0d9c7e693cd021d034603e925d01a22eec5e38bb703d334ac25592aa81a301f492e913f1a5603445e68aff10de2f545eb886d17a22f641b382bf17a619a45a98367095a57ac9f9928723ba1e5c7e48313063e07ac0f485bb0b820f7c2499379092a18cc25b908f0585124e09a81370e0d0f7e1ef824b22410afe8698bd6843b0c740d4c4b32b09034603e895924ba12cc89f8d2b0f421e0c3dd87f3063a47245288c190c4a19e203ed13f00fa1acc0688bc5176e2efc5a885af177612ac0998d2b0f42124c36384b7260216ec9d78a1281a30afc5a982bf17a201f435980d117a62f5c5e684ad1ae206a4099913f1a5657ac7e48a152b9a174c9dd8aa10c6616ec10e8704857f35c403e86b301a20cd415f831d09362fd45f8856f0f7a1e343928bdd08da150a24dc2bf063a35c403e86b301a235f415f831d096635c403e86b301a2169215fcd7100fa1acc099913f17de30242598d2b0fca124c98c8797096e125c98083892ab9087616482c2835301f435980d1057e2bf2068c6612aaa146424d816b01a2190a03ec07d1aea450c0d486b31ae201f4201913f1a5608745e68bd717a22f4c50a8b530ba712b42b68607071235ca10ecd7100fa100c89f84b3043a0c742e98bf11a6215ba10ec6b3057e44fc10e8b5a9823008c9ef421d8966087215fcb07057e2bfa359c6b30b0a556c27491428d6730445dd8bc7178a2edc5df8bc10c9e12ac2d786b2982335c46088bcd17b22f4c32784ad0d6535d631c948f19f6420a608c4b31ae244fc6bf831d1a563604ac38c108a870fe45f683dd1df10afe18e8d7105772c0c2a18b08843b30146048d2b2bd61cb42bf8de92a7a0ac4554407da27e34ac10e836309d20aec9c3837d061601f415f8bbb178a2edc5df8407095616bc5098b511ae74eec9e68d2680fb198432185e5259e01f47b942bf9ae24e1c1be830b1ae60afc5e68bd7142a12b489f8d2b0b3e16ec9dd8b52857f35c489f8d2b09660afc5f78bf11bd6561a15fcd71057e0c746ba8d7d8a8630426bac31d096635c42d242bf9ae244fc15f4d73a70e0df4013859b1ece3dca2a1c56f0f7a1e3491a42bb843a13a415d8bbb178e2f145db8bbf0b5e35cc3278543178135ce25586b39a56468215dc21d09d20aec2a1c5852ab50aee6958d871ae234ac2568d851ae20aec18e9318857712b46bf421d85760af410e854303532eec5e28bb714262f042558bbf0b6644fc0d44543857a34ac6c38d71057a44fc25685430ba628545e981a99a5606a22e9c4ad1ae20c74695911924691696695856d1e9e06f450d45439ae244fc5e882bf9432302415f8b5a86cb15fc6f442bf895a34ac30383dd17f61dcc3ed88010f1a101c9d785bb2602202425b8be11a4e0e247b0421d85760af4695821d17762f1c5e28bb714262f042d984ab1af9087615e83351a5608746c342bd8a3217942d2421d895a35c489f8d2b0af635fc6c284ad0b0e1a646958407063a3a6c6ba8e0b1dee0d9435982bd057e3ba435385a51dfa141c28f821d1f52521c77985430ba654a2359c31d161e2c24327875924062c142698b00857735cc15d86611ee61acc6c4c5ed03e10aee8a18d2b05762eec5e38bb714262efc5e0864f0956426215dcd73228634ac15d8d8797de2f345fa8bf11bd612cc2b642bba28612b46b88335227e34ac2bd8d7f057636165ec8d7d17a50aee2568407063a3ba47058d810575174e99385d2857734ac5868c1b18220aec32785091f513606695856d12b535fe6b88d2b1816) (ReplayFast.packedGroup 6 0xc74ac245a58bba474c2bb873508fa137c9fb82dd277a021c112856b209a185a111c729080a44fc695878322fa1ecc18e822324e2284a07dc66109ba133c8ce86ad29be474c39295050c0e107420f83f1260e169408d916f02c6186c86386850752499407d833a8e4b05a409f841f1ed1181e2679505218a128a1efc95901a201b40c4919104aa174caac86070e9a12d489f8d2b07bd181e5ef8bbd27fe2ff42da856f0f7a1e3439243df87be1e0c3d9878924e21d621efc74d095e34ac509938d142d06264a8806d01a21d0403680d107be174c0c4860712c212d44a98d2b092a5062303c06d01a20f7c0c484b51a56302c5f086510ba6286460385ad23410626267919d07e2474c98386df0902062c0c490e510ed174e2eb8377195a47e40d9863709b708ac59543df87be25421f1cf4d0ae10f7e068891f00da44fc2e983e30e7a136c30384d923a634ac89f87290f061fcc1ef913f1aba561460c43df9f1a2f041ef8bfc8c0f1ca42e984fb0c0d136e89f806d123e034439e85d323221d7c26d46079a561e0c8be87890c4e468430344dba96e175c695874d09b61e0a3afc0950112024c69c474d8b6e1d3226dc78909b6181e5e3872517d1136e3c487f31e163e34303866d09b6124c3accbc10e4a2f8a39ec5d318162efc39e8be10e8313648e986de8e7b194450c85b919090f8e2e980d1123e01b489f84cf04aa474c36f8c4307c62562394c5b50b522f0a36fc66b11850f8e26791d304aa46741f1866d09ba351435685e309020b6c04b83f71a9915b68748d4487c70f8c69587830fca1e247e486df0ada079c7758607953e1c94551456d97861c945f243e39a56288450d92ff13a509562eb84cf1a8a355c7f286390cda53ec12a950481a303444a8435d9a56287450b89d30a16101412c87c482f704cc92f40d192be15b425a835d00da44fc69580d116b616bc34b87a10e561eec4fd85af037a466c96b852903c62d7c28384c881a303442b684b506ba247c036913f1a56549c3b988010f261f6c3c6895711d2090c30393bb20360f541f185bb09ea05ec7b9958b12a620dc1648f61061e10044ae918f0ebe47ea2b6c56d12bd1c1e1bb84a28adb03442b6806c8d67079c68b456d8cc2133c35682c9234e16ec49b8d2911d10d764af835d019b174c0668bb686bb25642d7806d227e34ac2b684cf0ee61f6c359835c8dbf2d443928b548d672564036856d099e136425b913f1a5616bc3c187890ee61ebc4a7872524f62f7a2b6c9590b5e034448f806d227e34ac2b687730fb61acc1aecbb716a60d745e746b3a27e01b448f80d112b215b469585af260216ec3b987db0d662d445c28b588d6701b448f80d112b244fc94482c91a56456450985af1a561f947e4928905920c748be84030c664bcc161456da60216ec2d78d2b08da15b43598b528adb4a2416485af1a561f947e486df22fa0c742b68bb88dbf100c31991d92a0915b669587830f121c944a7435d848e0d72068c96112be03444ac8951096a15b2359d3bb142915b62d7810e896b12bc4ab40d180da25642d7856d123e44fc3598b5301a212d4267864b0c9e19446a286ad17a62f2c2dd82c90bca105c8f08bd4896b467426784f1070e121c33c87f10e7212d4550866d1a8a1ab4164823305b60fb468594ce896b0964ae682cb231a3df405f813b0dfa12d2359c06d123e15b44ac85af0d66133c325864f0ca2351435685bb0592256c2f2895d23c6254a359c4cf0b5e19e43fb86c70d66241467e895b0cd247447218d550b76058caf686028d674674267866d1a8a1ab4164823305b60fb4a6781750f9624da2b6c959227e15b45eb8bb717b20334068456d92b234ac2b693950d662f1460d904f1ae24d4a359c961227e4e54068456d9a5615b45e28c1b0e7635c425991a08adb256489f86b30b5e01b4267913f1a562f1c6ae84b30ada1e0c60987b31a66472460c46b381a2174e259894e89b7097c74943df89660c743ac86250c4e136a0f4c175299d01f625791a080db2544036897d07be07a489f807d0ba644fc4ac928f0aee256c4be8d2b24ce23a22e9c67b12aa256449b85d312b519eeaac95a30e69174e20385091a56241412c865d1efe54f203ecd2b10ce2c1caac8b0924ce279a036c07d07be07a44ac89552346556449b84ab080e23a44ad850907e249c40368c868b4b198494494d1260d150ea56861480db1ef4036878d224e0ea226ac63b0c7e09845958f6729f50f7e4a881e907be25f489f895909aa13e62db88e889ab258449b8d2b0f0620043f987b11f1a13541ea895712b64e7427c44d59a561a5c3a7895b0bba3e2439a43df83d201f489f840b12b212541ef89548937006c38944958b6e16a450e440b87e2175c2fa88090c26186420584d5069e160465784938a325332205c5d70a0a3f94354866d22cd0f7e25584071a562584474933122fa1fc41878f8d2a8a256c1b191d3096e349a0f4c95103d201f489f83df12a9033e067920687bf0f7c4af8d2b095616bc203931911d224dc18786071f2a35ca1efc4ab1a5630245ad8a192a4e4fa215fc2cb29b107a60f4895085771ca43dd85af1e0614a40f185070b3d07a64aa895903d208762d785b7143d07a60f48960821f34ac95540d19a564aea03ec10f00fa44fc0688bbb15fa2edc5df8b51080e12ac10e8bc30b52))) (q (q (ReplayFast.packedGroup 6 0x3bc1df8175150a03ac39c93072962119c5dc815d0919173612c86531e163c4ca1f9391231a0d743f883bf02a2044ca358a8501d61ce433e848d29610d7612c8f0b1e2650fc9c8918d0fe21fec1df87390e9e5524a588fe904260d7225dc653150a3c4ca1f9391097605441df85cd02fa19f49fe421d843a25822f9c0f304b20b542f98f748ba30b547888fc90ba21f522f9c72f1eda1ce42e8c4b707c6547a26fd05d0e6e12dc1f1c133249d0d7605086b4843b01b448286530cf21fec3a7896312be24dc1239432831f08a4a55418980da258a097c21d2a4e3022087c10f1516043c69e8aec821f543c1658665156504361f190bc80db01b4097810f0cc204340c4841109be46e423b82b104be4a3c23491050aee037c084811c8313043c036812f021a17444ac928f08d215dc0c48937123e23a44ae839112b5062633085d723222cac98082db05b20d72086c10f0cc2174403685f309be256423b95a5237206240868aed160a29f44f388b5160206f411f817f01e636bc0c78db68be701b408784770ba2256409785f30312043c234806c8be7191c6958aed160a29f44f38b030b6e06f411f84a90d2e3cc438c82c91e021cd458445d1821e11cc03644f985961aca26fc4df2512122e0b4924e8313062449b432f83ce1f3a087c10f12c10b161e78e92821f2564036810f058a225c071812f09f2122c23589570f1e254c254865112aa10442e9832e891701b4695941908d6254a162c06d08ea225c087c111021e0b144b0893712ae12a44aa88070592120c33584d90d59102e24590cc858b01b4233810f12c224dc4a98f0f0fe21fbc39c87cd0e5a0b144829317123d0b1633688e912b204bc48f840b12ba079c99090cd0b761c146a282c912aa122c162410f92c2043c27cc4f912b1102e2eb8255081604de59581370d51135e28381e30991110e2f986aa859f12a44aa417b895a253a097c93700da0b3c0bd812f08e611dcabb895f11d2090c1278e16859f0b3c49b42ef81c656fa167c06d05de11ac1678959123e191c695896112be255c4a992bb0b5e194425489550822110c33680e32b7e097c32181b7236d110e3c7890501c6135a177c2ef059f01b42338475123e25844af8937112e254c78787f70fde1fec363872d0e9e4c5c48288e904864ebc93982ea82f705ec158817b055e0b3c177c483126e256403686471a5625844af8957112e19fc2d792bb100e12a43f8878f059225543e6875709b243ac4ae90c906c6142c97d42cf82f601b423a893700da256448f821d05de119c278866d12c2257c41b8835112e254c33f86510fee1fbc3fd86c70f221d3c7b285d105920b3c16686ad0d5612dc26785bb12aa180c20484ad08860ebc79d45d18cfe13f63fd874f1f210bbe69592ab12c105ee036817b08d211dc2398937123e06264828957112e1c944a9417b85de06240368d2b02f604a42358959043a25849559525123e241449b84d78cfe1fc439c95cd0266255c25489550822541c197c43b269a25720bdc48312b208744b0810f126e241448f867f0fe21ce4197817b2b990cbeac88905059655dc3e542ef831201b4097893708ce11d447484fd1fb2133c26b891f120a050c12c82cb05de16ec19782432a7217440f185f50b42167c134806b0c7a148413980d5149200a22e8d53903ce257227ec4670a0a0f5448f890504b20b2c9f5832f98362f9c96388c885df0cbc6948c1a831301b4177847308d211dc394864703121e3c69585d1096e185c27e86df05962c3457e91a9160917466959301251216ec16486df0ba22d8236fcd2b1e62091c4af44fd89fa2aba30bcd2b0e7917465a88b5907ba4652177c2ef031225843c7810e8b2f136436f432faa4a19e43fb86c7126e4ebc4af42efa86a01b20c9c50507fa3552097c8b1025e01b423a850103261ab431d916500aa09e20c9c06d025e21bc23a8e4d0a0221dc3e2850302c61a940c982dd218e020c1d283a905fa10cc19794610c86165c98485f721722cba097c06d10da04bc0c88e4d08ce140443b85d10b7605d416486172a4e0bbc5b18b5513f61944461c24122ad21be43788b1825a0642437c06d08ea1404726886f10ef1abc0b1909e90df0154036850110de1ab431c902d087521be2dd806d10da05d416481890c2e0bbc49b486d88ee11cc0c848678cd2179435847c58112024c0c645d18ba21ab20c4cd7103122efa3d7d1750b45064e91081928ebf1d7c3bac775071a0e246ad47759da20e5c6af475f9ac23b6c1c98ed28eb3084c733474d89ae1ab2270c66b09c23d5a27ec8b11a562a9c27e8a9e8e830b64a6d473d96c22d448d48b588e532c1c5ad8bfb15522f844628725859605fc7bd922e89fb05fc27e467b8c7a1904af1461796c21f2c60d42ef8f960bbc51045a5837a49c411f8774896b16ec9f243df92b649c4474435d89ce0224a4f88ca8447147c9e241898b6a16bc5e240fba44e3bc40ba95ec81a3133c87c406d92a20344036874112b2247c068806d0312198426e913f07be03ec25a822306e60d3c2d2835d16aa2f945f18391142d16962ee85770e6a19ec2b582911bd10d7624a8d2b0f061ecc2d2895b1a56142c3c1840521e6035c3d9865b24e23ca496b8257036e09e4158835c8b4b303c9388a1c844744fc03680d1031225641ef80fb096a16941118bb917ca) (ReplayFast.packedGroup 6 0x1a2c2d4873d0cee194c78f915b266a0c3c41c8bdb2b222f5488a837301be03941af8483158200d25edcf0b0ff61d3c3f7872d0ca60b2ca7781db05d52f56ac78b55837a27a239ec6530cf21fc43db873d240d126ea67849a96a300dc69b473d837a239a2e4cc73184a57a45ea45478b5a169c506440d87c228aa205c5ad062316ac4fe428790122fd41e387c529c507ee51f9215164507ae3e6873913fe2df457881e70e7a4334205836316a100d6207868b0ca610f42d4933522b60c3c21d82870ca63c7c99a80350d1616a48ad8f0b0fe21f3486a850b0ff61d3c3db80eb191e0c440f5959112aa0d8c86681fb11c90a1e32993351e3e00d478587f10f9a435428585a90f6e10f40368547062256440f5cf0b0fde1cb43f887390ca6191412c95cd107e07ac3f38287018210322a3c66b16aa527492f427d880a194c13e411580da2f6a076c0ed0229111e2d685ab13a909f628794630686152c13e8446868b143c2e483450a8d2abe88195b9155d27ce58b89f2955f2abcacf496997f625a2449c88f242a224a657ccaf12052dd64a4817f13590a26144915286bf19045ba40a5814a0d7a0a0c64f0281197e328865e9a2f007c68b412b876204aa0c2c0a3030906862d381a097a718ec5e94d3982d2050a69bc3f107510a2633582888acf159ca6b4bbf8a2a2efa566c64515990a6e14d8fca864f104c19340ed809603b2225c303089534663238d1882ab055480046358c8e18d2698c2351e91345e00c8e469a2b0284810421582a20852095c1510255342e4029536830b05440c24d0384be442a286c4b3277d0c46188850d0a4d33f69db85a919ab250c44f817f134d32be487817f112132b676a8ed906b23b825d2c66f0c7e2e94a334a9f92aa0dfc0499101153d314662892aa97a719045e99504867b2034023833c942b024c50a44378c86203421b94d4994b23042db88be99230b4c7674c8f82920baa360c30f23911096322850b266a1094360451b8a364f125d2c34d0ae12b068c18417282d26c63db8ba5138e26c48e58ac09363194c39c8c0b174a457c4e3424b934a12a44d84237921212ac486421b84b2194c33c87fb0e9e1fbc39687f70d8e1fc439c883f258a0b2cae68b77050e53bc03082eb029623e410d824b046e4102642c641064e2dd25bbc7fb0e9e1fdc3638243235a4eba5bac2610e522924a33440b84b248540f382c708162dda27bcef109ee489a3e4c7c916e931fe2679145299d3146347868b125d267e4cf84ad12e1305e0b782cb11de48bc4474c0fa88226e2605cc7f16522e0c90a8a469813009c1828f0c936724444d98c0791ea250c0b7892a9387245c4e188fb129248544984c05846205640e94b7d96fa2e0a5fec981095e26a25fdc4a912d525be4b789809193260c25989708def1a4492c88c90ded2f365e6898497ef261425789ac97eb422486f880897e746648988c8e89c7138c8184ab5956a46825f3cbe712fd2ad631386530c9e4e4c55a932515b52b1e3278ac697e3340c25e8c90974b2e945704bef931212cc4bb4bed927612cc49c4be9a61a24225f3c4b312d92df64ff8af1139e2df25cfd16d26262e7a5f2c04500512f8e9a3935e97c34ea47864bdf920e12c44874bc3921212cc483432f84b20cba563c6510ca62b1a5e0c4ad096232925d3c637178128765d385ad1411286620a8f2e9427286450985ab143928662d685b9178503ae33b80ea892b125450c85ad180d2f764b984ad13412f4e26795310d592f464cd84ad12d92f3e20d8f2e968f1a3c3458b46943f2f3c60b85ad143d2f3e2d385b314392f362598972979718b42144bc9895e26c25e2c6151fba184c924856a974b2e9466a8a6b168205be0f3883e8187030c0b748b18a6622c25e0c63d099e553c6a24bbf865214da5dec2db18a12eeea7f905f177317ac1be4bb7818e039a5b0c5111f0e0bec9b54b5b881e1444a3e4b598cda110c5ac86aa95ef1a3c3458af696b308c41564b5589b2471a2f1c2d90bc61c125a9c32d0a6d2d4626c90ba967716cc2d88a2e965f2dbc2dc8a0c961b4bc425b9522955f14545574251810a0942585c2af04ce3cba584c7c50a092c1ea108504960b13442824b03a2ea2f224a7c8e90b72253a580cfcf23b614fa57ecf2f0a2a4242557c5170e511d3633682db0e992aa6202932492df12cc4b74aa7862e16e48be4aa38b6e1e0a550c0270036070a30bc68f0c2d2a7e92783cb12a92a1601381f094fb45d4290859e943706cc2d04a17a16210ea50ad1152a42493a4aac41128912326256897a918b02149ea48b5886e190a458c4330c8521be2ea861290db1044321472981ca1ca2276c4ed02d6129241ac9250982249a403c3a31c8a0e92021c0432a891f3eae080ab06d91d863b0897a818b03140a2473b8e7650e239ec68f26611cde0c5828e8e53037c0144719847e3fa236fc4ab1335099e13394c48d671da468a467d8d1221f230bc68b1675180e9ed948c8b9b50a4246cf252add1066aca89a686bb4ae499b9432843b1064a0b417b82f625520c4c0eb12c1057697087e081d70874036810f02ba24140c480eb1fb6203c48f87ef0ba25442075c90500da043c48f895901d624da0aec90500da043c4b1891f126e17344a840ef97f212f42608bde81d713c412c86451e163c4ca1f939106ba46343f887f3096e)) (q (ReplayFast.packedGroup 6 0x11bc0b788ed11e6194c33c87ef0e5a1fc4345807d018223920b7c6530cf21fc439c868b02dd030639c82cb2b9a4b140a587390ca60964ae6858b050a0304203870082ef004c345803508d605dc2a3846f0ca6077a0bbc653006a004c235846f03f6571c0bb868b0cf246843f885ad0e72279412c821b289e165c0f5421b8b5a279445f8a110fae162416041fb8d1627fc2d681de82ef00d4009846b173e1a2c329867923421fbc4a18177084a096448e41eb8b5a287496c8a0283d316ac3b041bb895a24fa0b7c5ad242a56748ad40fb8d2a1bda009c653037619e43f88739006a044448080fb002626344e1944103d624d40b781e883d713c4329867903d605bc5bb8669114107ae34a86530cf21fbc3c887f70f8e23a447788e504fa086c33488f683d307ec47d401381f6004c480849b0ca606ec33c87fb0e9e1fbc78887f70f8e07ac1f8835d04b605bc7f5959303d224d212dc8e9096a23fa0f5c9790966224207dc0fb03d616b42d388fa83f7510447f40fb8026240424d8653037619e43fd874f0fde1cb478887f10e721a2c07d83f106ba456c2d688a9181627ac2b3953d03f503ee345885922b5004e48084f10ca606ec33c87fb0e9e1fdc36387f10f9a1ce43f7868b0df229940f58839070e263407d933521aa10948af83150642096412e825b138620b44728013244e4ebc77887810b82028c1f240fb8ca619e43fd874f0fee1b1c4da86df11ea03ec497498d8376126c4bcc92302de23b237cc9010936194c0dd86790ff61d3c3f78f110fe21f344bc883907e20d744d99335061e551407583631362163c2dd8619046a3fcc37c82ea9073126c4bc865317ce4cd441c8f1e92f31a2c9a3915a925f303c4da4901893606ec480959d02de24b647684af11e5240632986790fe21a2c8d085ad11da22a62d688e511de10142c548a18ca619e43f787910fee1f1c492891f04fa24b22c5c6530c8a162a42cc6530cf21fc432285ad0b564e6c51389e9080a162e41f858b0fcd126e01a84750935177e2d589e8893700d4071849b0bbe2abcadc832d037e07045f545df90b206ec345915b0bbe2244ac78cab02de23ca448c92102de23aa43ac2cb1f2121662d685ab11d5126e01a80e30376126c32986790fe21a2c32285a90a164cd48ad830f222a10ecac884030fcd20864bc8981068625422efc98d0962259a0ddc6530376177c41386790fee1f1c41085470d1624ec4a488e729d209044a691550cd20f5463f91a10e7b12ac49f45df8ca621640dd873d0cf21fc439c889126964b7c2b38573178a0c3c0df85df03a62d8431c8b7d0f0e48d439c894d123a21d449f48918ca619e43fb87c7126e2b044a2473d8e7a250a3e4d4310f9121660dd882788ea00d2205c4cf23a106ee3458653104e06ecae391a10b5a239a0ddc03501c6216420581ba90b34d448889340881716b42058859064f0cb45578327143210ea413c653104e571c3458890904f194c01a80e30d16209c448cb9f2341209e9a89115061e4cd44a1482192924f9c4a247cf8f9e3d1a1a2c32928cd07ae32981bb8d1646820bbc6530cf207ac3f84035806a245432986790ff61d3c01a817702fb05f4165892e82fb0bac11f88f882ef251c01ac035112200d4410817726ea1d8a0bbc8210cfe1fec3a787f70f8e1fc43e68727006a1a2c44988a10b5a08fc7f5938f255632bc0be81770592209c4158829120205240f391f7059a535c844820d0376244c4858ac70a1e0d142ca86dd072a48ca450c03511c5224e471919f1221208601a89028ec719fc3fd874f0fee1b1c48b82470ec6462c30282eb1226208448d4035806a224c44a88a52882169c32986790ff61d3c3fb86c7048e22a444787630c0a4e3c41088a0912700d432986790ff61d3c3fb86c70cee2f542d38bdb11262fec12386050b7612044048c8e97f719dc2424893849e51042d386530cf21fec3a787f70d8e19dc15b8bfb048e428430285bb0b06119c449938f05924f24647489391fe23bc8e880f311252fee33b82b7049e194c33c87f10e7206441238e1702fe23cc90a95b697b72f54473893726b60f6cae2893897ab00d432986790fe21ce44e14b518a224d22449d51b1b89208616485bb27911be60ba82cb299e564a25dc24705d60b2c47241dfab8e468201ac0350df22f5432986790fe21ce444986530cf21fc439c87fb0e9e1fdc38b84bb047e4854a1989350ace077c49644bb8ca619e427887ef0e5a1fdc3e388e9104620845ed88ed096a23fc25d88e4896b159c47b8b510a1e12d44044bdb88ce23bc98b88e497ab1be432986790fe21ce45ed889302fe194c33c87fb0e9e4b147f588e48df300d432986790fee1f1c37c893715822f544a24ac18a1e072c9f2915d0a9616ec4a68343101224f237cc677090a2b0420786f9155e0cb45fac27708752f6e479921512510cae195946696a323dc477850f16a12f562b98b0096a3072c1a1854a958319dc24146f9a6821a2c37c8938806b00d4603449b925605bc47a435f8c721ab201ac6530d1616a439e8f0b266a3c7c3f887fb061e1f343a7915b006a0d7c41c8d3707e255141b1858f0b76186411a9095015641a464790a300ee126c3574839837a494a1afcbdb2b3900d63299335061e00d45a8873d1e161fbc39687f1006a119c60b87b701d650ec49040358846) (ReplayFast.packedGroup 6 0x16746c485a2994305fc4794c2da2f226cc95548ad915a19fa2a4c67923421fdc315868f185a1f1c2a48b2299272f244c44c1792fa10ac4c04c0397f2323c8f28c1716ef300c4c449b1936a16cc47a48ad915a2fe46478b7723c922b63f987830d1a1a3c4d88af316ee27b20ffd5e70e9a133c0ef82d92196453a05fc013017e1d5c4be8927194222b433c91a10fe21fec6458739142a1d3c0ff8c9299434aac2bdca15194102fe563857b0c8a19e43f887ef0ff61ce4396874f017e25f43b98c8b142a328448881ff85963bac17581ff11e902fe39c80130c8a121c05f8773191628546508c93195757346228eea994327c42d98b3c817f004c2c3959d2b8e2fa405f8bf68af719dc2bd8cfe8437086c9a04c998bae53f430994a7004e347a362d10121560ff4a67421b850a2f7413e86c50435324e4ed85b315b9249e346868f124d04de2eb866b296e04da381c5d7026d1b1616586c4817f194c9628259107e0b2cae694ef231a1b140a580bf02761c0c0cf4c8f91da12ac47840d1899e03446b6835e915b193c3298adb0c46193c329942f15c50cce19988ac9917322c2d985b71741322e50685af140d31ce25b90ea989f17cc5274bf18d2a2fc2625c23526c131264fb88af0e4a293a623c5b50b6e28aa622c1e3026641aa5f8c6790fe246849988bf0987f252c61ec17f135d1bb6a3286ec8f8b2b340099407274e334c6238c71199a2b7c66c87c50b8e12cc32e887c984b31242dc8a6a984316d42db89fc983730642e38c1288bf448c875948708be44da37cc649277506d628981b50df12a1e12193af1fd250cc2e28a86982f1a242d982430ee63fa4ac94c0f896e16ec30443219e420c82554c06f1551302e0098bb11536283c4e78afa980f31f45228b27157e48545c04c0389562692413d06f1386209a5a7cd9b1bca044c7164b0987a613ba575c3db27d51f165d18adf05a6336233dc63d0c7219ec2b883cf0f8a0f0c28241738a0605cc1f64915922a29dc2d78a6887070e0ca8c4a19a2d654ec3094951a0723cfc50c44fb92a213ec4ac4a1987ee186a480c901143223ea46ec01314f6004c6718b4f176a485457548aba27254ec5848354866723742d788aa86570ccc195405580aa011c59982fd0a0a0cdc093836d09961202600d1a117f208dc41f959297f714642f48f5d0b452bbe2e88aee874f2cfc0f38a68868b0cc41a2416187520e9c0b080b31f692f1e1a08984942b16bc2db88fa87070e0ca848a1524f925e658c8b71156e28d490a8c4e893731f424d8b26928f3bb45e38eee8a3f147c0fbc1f712f117ee04380890bf524be4a3892e95ab2f5476a4a3d8d121a3456a437b947a16d42db8a24861b0dec1864bdb990216fc6414bd597aa2f6c6384a3d947a16e461044898912261a5fcc73d12751726323878325ae3d3c3d992e90b9117662ec945305a20b4c53f4aa998fa313c5548c9c90f71a2442ec68f1269216e43d885d10b52fc62da88ea97c3168c2c4859c97b70c5c18d8c4697ab0c6418d8c288ec730fc3b14bcfa8ee526426148d38c8e19244694bc786b23ba24e1d46703ee270a5e2c64725a9286e1a891732246025450d4bc1a8d21672180d49928d20c025bec02513192cde903916119b52cc6995920a958314b4899831d189528b61bd8954943b1a343478b36943316cc2d788f4938718fc4bc946693671a343478b3093631a343478b349357338496b8cd6931b0decacc4983913212ac44d497986ea168a4b4c6470c9231ba4b2c9650b6616c42d78a2c92cb259453385b9188925962da85b71465251e5f88cb309723262497cbf1198522b646e88ac922b16cc2db8cd691bb16cc2db88dc920316cc2db89b49153494c75c48a1a0de209a449c5350b0122461a6855e8cdf19bc925857090b311443214839887253822a7c54f08a912d602484b4905b4b449e28bce904f146410ece41043a00a23c8c02506751d8e60d8bc707ba30020c7c5d52a86063c72547618baa124a3a0c2291f4253fa380cee11daa0e5c6b146f9a8ee526482f46df9c9653fc2c045a7a4a2159a2c5cf4d0aaa43ea2c4c22d03e1159e2cf85a100d640a22acc047176d151e29a84b484ff3b346ed827f1ced12d6a07833a8273156474940ef81de2fe409c8c02888f18f431c8be0884b109422340f398ae03cc55f44af87b6491224dc1e71489122625589a2888f324c66484c11a0110966458ca11a01101e04a8fc686bb0c6c9ee9294868319243d087bb0636149c317917c864f55141c287130f8a4c1a190cbc1186612a461e431592d212c4256899883d307a44b2428591d612b4478427d924212b4493425d8ca20d042568966837706ec49c425b8e9a19b42678d45229e0f341bf860703d7009409f41df8cda35120bec74d1f1e1d041f68d4d012d00d633686ac8027004c48a803502fa11bc00981df03d6240c34a876283d7077c0f5817d00262f0c1f882371206242c471867f0ca208fc3fd8ff30e9e05d49c794cf0291086e48384ad121907ae413817d83d6077c0be8013006a03045f441fb847e033a0f5c0131125077e009868b255616b4471417d80262f7c009868b088e4aaa0bbc48904f105be4c184af13550306adc80e3064d004e06080130ca619e43fd874f02f90306009894680fb19e43f887f30f6e3462009c177002610f401a811108d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6242c0926f1432262c659ca9b175632cc5c44b45968a2a245968cb386863a22600c5810bae53f4309949f212a02dc8348cb28e071c0c58fc0131627262c4a547038bae1c0c31b94fb0b3a1bbc7f283cb0b26139c013809103e12946566832e9363175c4d88581260526c62c081a8931723f411f8933123256cc4e2483f80260c3c4d189af12ea26544b0947113891b2e47e84890d950cbe50e89a312ea265449989bf12322714a0d83670cb60cba365c94b26ee08fc50046918cf21fc43c386cb18021a34347862d0d2210a458f46cb8d2a20fc7b092351315086e4a59359122a28744db86470d2e1b2c4df89332a7a24620d5cac7124e13dc009821b0a3e19e43fb87c70afa093c0c48a1b0356245c4da8993262a26f227bcc8b26a246820d5cac70cf21fec3a787f70d8e26c48d0959110ea238c27b824303563afa10dc965043646824d8c5af136126ce56380fb0cf246843f8868d0c561a3c4d987b7163e29445894da59392252c4be824711fa16cc500c987126624643249568908725f40db8013158e144c6c583630cf21fc43cc8843124e468450085b3170e2e647838b8e90872b1c33c87f70e2e210c563897d0cf21fc43cc8927234216cc6d24db38b0636c61fc8763048e3b02421c917137a4f3c47d46f990861924244936310f2252c4e4869710021cfc3c6897918264d8c37c4daf8c7a35aa2d3cc890b4d2d268548b489b5b504488a4da986ee4492029c08300a50cbe287832e9b4f4e6c2dc85ad246a30d26d2c8f311de3c1c47848a1914228d42d88a76869309041a44ce1a0522ee2190d34506424d0a666d02f07512eee5dd859324fe4abc3574cc7a5322a825ecc2b71f9e09e21f7c3ef29f652e47ae4b3f8b0641f259bc01900b10c1684494b502d245020bed19d03be05f42f2825a854314642f282a125660c142104abf8b664eea45bc68d0d1e22da534c3ed074926ae20b92d091ab48a42d4928c81e703cc46a4783a80e1e0c4d587b3166e2cfc6668a6919a6090c1a44843964e2afc5c08a451902126c4214767969a29dc3b38cc728fe33821d3cba317b2464c1d34da1a91630725dec66d1779361ea038acd11be565c5938abf1702126c6c346358c6a2e0243bc713070a4c1c04a85e110ed308e50e87a10f76308a66ecd5f0a792b7e56689150f421eec56f8ba3175645845d94adf959a24543d087bb1b421a5c39f8adf1b4a44cc66e4da5a2c226fa56fcadf195632626d0cb45167e45845a64c859e9e26da611c9bf226626da573c48915cd301e0718279190a11d48c2478981ba0384267919d024643b4282853d073a4374a24442f81ae12241878da3184628743c186970f121cfc603932b085d308e18789c911fa368c06b8489143a36845c48c231701368e32489869b43122450e87830d2e4eec3c4873f0b7653fc0f18ad3283610bca2b89089b3b2e041788b909b372b3448a8a1d091227244db89bf27f61e0a35cc6b9195933a631f9467066214f2624cc49141d136e45c84db0d492e966be87e5174a1cb46744d918466330a22ac28908a93576a6f85f697ab51241bf93a50126440425048e197aa35723d2cbd500de252c4db8635265610bc3c587850f763f2447040678f4a14f403390ec993b18e431b853d28924e64a4c46a58bae1a945954b19968a2cb458c8b3f267a2c9a362c4cf0d8a128431c819295eb01bc573cae700d90e9e6698cd7199a0e9c57a4c999746334c59f8adf2b7a29a21d3c3a719a5304e64c93a3193a304c5654bd997b22b7a1c1c41107064452609ca4f242a2cb25ecccd3167e485453446f9982628845ec8c190b7a1be24b5c3e107b625aa6c7cba317562dc45c4933d17012b9e4df8995130e26dc57389c89b17168c2ce85ed1eb92a7e54f8af912a9064e26781929b1300f4a4c4d87ab621f920c9c501032536164b28a1d283e2b344db898712ea2004995831d254d2ee62b38bb90b4535fe6bf8d818c8e26da6bfc8a70ee630f49b44c579fb2355231aca1d157e317462b8c7718e22c9c64c941b04b21cfc31a4c99957e31f45229215164d31264f08c4914c506a60d48703193218dca7d45018a024512674c919132a4c5c4994cdb8322191c66a8ce8969318e4a8248e192f24714af4850b19b5237e347868b169122f6969850491733c9c7a586aa88870b7422148b39172238445788b3117a3dc446f4d739ae635f68ac88fc8e4b2d344708bb315d2327c3928cc69aeb07c47b38091012a17b46be4d739aea35ca6bec7210d6135d661e8ba49ae71a5c782874f244e27dc16589e09ae3006c00c85ed0bd607c41be85a29adb050c0b4816b0d591bbe7b3822b05ba009c3774ba591720b2c45948a18b7216cc62947f3974a2282352d0730d5107a632291a10cf2232492c87f303d105ce2f686a30d4a05cc282483f9212248c41f893a9ac30cac9c04d5f901a48b26adc74d21c9353603b80ab0dd921ae8d183f10cda178c3a6886b20c60e8c04b8af9031634f6a6783848ed3191440091a10f1a189c3278c1686e356841b8430d8ed20c3268cc317063625b2680c2d1037530964638c2499c7008419d94ca83ef40a40fb80289993048c2824cc3a57a52fc25043ef8bae0fc41f78cc329f618dc595956b0d51330e7ae8f67012232ce2738fe4945b28b43944cafa05232bc32180271e8532be814802915f2) (ReplayFast.packedGroup 6 0x2541a984e70906038c858911486a711d40fd804323a61cd40b882dd010e016a178c1bd178907ee1a981fb05e2010c334836706de038c88a837b23720e0c0988c0686f7465c288832b10d90dbe12782b703221c9462488b3048230fc70b436786a607ec178936326b20d9c4db89c911be191c3d0871711fa09040de81e086cf4d8c1b3824f11be03044a589c9048e4d641fc876319e90d9e9ac824f26c6237c15b8725189209046778d7312950d4e021866903f60bc41a984751172093c15b858513923aac1b3824113ed0d9e4e48eab048e0d9a1a9c0430cd23e3c288835323a24f247278571069e3a4c137929886a716ec178891913920d4c4994367941e2ec412095ba86a7252c47e82cb1a510bc600981fb808619a40d484db1c9506a602185e50cd217342c290fb1e9a124a0c5c50d12e905ce00986f880872c7c021863b02e613542be824f0c82540c134826d2a6d05ce021826d00862c7c26a95de81e35634195947680cf0dec33c87f10f0e44c40338a4b01e2289a033c5b70b7230aa021c04300cd02de05b8bb082b3075c3a08158818b54dc11494bb0acd019e033847a817f004c4e240438086019c071848280cf019c05f8043018a133c0b982550026062c2408cc907e206242c0833515a9062e23a8439115606242c086b882e7010c06280671b6a1b12062c04304ee0314021818b01c6019c06b81890b0205cc1f893032be633242eb86a327c105ce0d480130f4903160338c010086062c07080dd01c602fc03381fb10c232bc2be824f018a045c09181730ace08a4a9b41fb92ca0dba0c5d0590085019e02181fb01c2038c06e806704ee1e240c582f107e2468c66490ed06da337484686a30c310bc60c58013008607ec03382770f12038c9b1842f2581062e021806703f609dc3c480dd01c6038406b958d195e51dc3ce864b061e1d042c181b507e237140f18cc906c612dc3488d9d0912261c21882f10f0a3f245694067808607ec06e80e301c2062c1978ba704ee019c64e8436869328344fa8a6d2a7a277a0fdc04303f609dc557848083f702fc021818b03f60d2426784810192039413b883900cd0d260098975129623f41c089c5047e0d4c110834903ce24ca1a4c3491d290d4e753834986ce268a0fdc6c50327093c00988df26ee25d44a589c9048e33bc4d184ad1749062e0218513031609546e294fb0dde3f94a96827728ed062e02182772bbd02fe1398042816f09042de86050fb61f743e687b91a364f9c54440439b8209e402180b703162b3405f81930026237c5c441ab8026262a0c9c5d70076169a05fcacd036e15f40c980bf122a565c6118cff15bd064e2be8acd036e259497281ab1b1e2c6434787a10f76064c6408ac119ad06ae9728965158e33fc8d0418b9912062c0d585811432104488a9599073a3cfc30d41ab9b5a1c0a0c5caa1191249b40db857d031606241a981ab082256641bb8013129626dc5a288fd03f627120d5c1b71f6e021c7dd8161061e06ac48a8a1d26b232120c5c1b71b5a062c009894b11be26dc9a286470f05062e5508c89007649440e1801f19c102de021847b0316370413c81c1037e010c5ec80c125320d2497c83a70822445487588b10a6a1a8c3098615016e285a1d3c013109e20fc5f54349a322144ca7d8beb03e214d4222418b8086370413c81b717b2062c06083a71b4a36a41a48b4d15d2320412c86490ecd0d2622f8a0f17562bec1a48bb088bf4d8c1f7d597048e28021d3c0131b52210a0c9c24711424b94500418b808611ec2c1818b1b82093c021827924da2f6488a845f11620c3c325819306c6449400983a11b660e9a1d0c0131391064e2c1827925ee093c93688631f6e047c043808505ba3d740c983a1074f32cc5b143a18b0636c20c9c6790fe21dac0c995711975064e56c8d931ac6388cab891b32181062e6e082790086093c2c1818b002636da0c5d12522524a645dd40439b8209e45ec818b19122a840c983a107e2010c63f8b49299d010e1f889b110ee11d402143a197b2370413c818b03262a8464483a1099e095497c90dd2b310e865ec8dc104f2062c0c989b1002623f4a03847514a1064e550819308ea3eec98e8fb707e60ea20c9c1b7074211d40c98013074e01bc46f89650b91064e5d384cf1912362c1bc81930c725414854813f010a44d21d0c96508ea0dbe4d98ae68317370413c8bd9037e0e8436583f123461b5c53483ef099e343ca67836f031612821f7c3ef10ed29a617e8fbb1a6d1b5eaa285352be51b2e365919d099e343c12a84a1093e4be4012813f010a3eda365c4750d960cbe009937711fa261c324832e8317062c81180e9075214d47fa43ef8a260fba365c4750bae53fc6e180871f6d0e866e0827917b20e843658583177e3eec4318fb70106021c042808907e634f453446cb874211d4365919d099e343c5d38d69093d1b2e00986ca874311d428991251b96449412784f1022237242c1907d0742218c7db8087010a047c16e8f5d02861b5c8b18d63236642dc7114dc9a24a144c6e44dcb81a235a26e4c4751ad12e266c3959711fa32644c58a9b17562e2457d82590cba142498792709b8b175c83d859d0c6e136a6e1cf5d25ce07c26e0c13117b136de4a58db19b6227226dac0d11803004c4a58013074e26fc49989c5072223f250ccc010026)) (q (ReplayFast.packedGroup 6 0x14c3944105806a14448ed853c806b10cc021866d026e0a1c01a81b703463e747cf945d011a02442f19089219213640a182ad04be2bf484881052006574201ac043050e04dc219866d0512178c0ea8e511f264414148844900690a261498287026e45d4219824f0afa0a2406b8e5103aa5224a2e8087211243247d384d9051a25f448088fd124e1da2149c043050e04dc21982930bc60754728910505224224242429380860a1c09b866d0526394427142939b5e16f2143c1370866010c336825f239e103c0d7850d09b5088e9a18321037a0a120d3c5b705e1054e12f91cf0a421ca209bd0590086088c2f182891eba06dc21981530a4619b412f828719122a8409f856305920b6c09b81a7082e25f41499407074226da149c87912fa0a4c5cf92aa85270a4c3e54137959a10cc09b906b29f60c14283823505d226dc4a58a1d12fa1a7447e42e9a296250ca0688e685b7010c336825f1012175c0d3844d04e20aa2143c523090a10cc0219533051210cc11188090bae010c291828710f2468c41e84ba852733f495542898512010c11185e30b0217aa144c4330086566c11194010bc6054c2918289090a202426983f10bae4c1c8638d108513148c24280430866566c11181370a46054c882866d1012422426985bb05920a4c23283f70a0a05d4144947d0a7a100c18782db00de252c4e2849b0e8e0ba411f88fc89371e1c3e684291852317424d8f2288cb134cac1818d002a22f4a6042dba1120b24269866d07ee14140ba87cb05120b6c95442898c7a0a2423242dba8fa14f4201830f16d21e1c214893a84473f3c11142ad9202366c4be8c2c850f097c57e82ad2121088eae282db12ca10ccacd8523044625f41b7848d1b35088e02184332b36441412f88092112134c14382930446286c886863d1ae201621a6c34d25450b6e2918d6b0a2610cc1438484855b19b4ae8810502860b6c15645439492504a291c433081e148a26ac5dd0a86500a217c4ff0c310d4e56688ad091227241a9842e895f5634797947688674164219401d803a008421042c58bba474c16292b288673f3c219447f914a223c12188948867120c23f85910086172488285ed09023e3c3a6863d2ada13543368413082210ccaf0936b10f201b41a7829125ba1ab41278a6527620e8c01b828d050a4aac4db8a7314ee28d428584ae8bdb17240218591220a1204021843324021cd42ee82910cf517262e484828bd75454849861a8b9357140218591220a172426a85812a2a574c30d45c98902010c2c884d512ca093c2be866d0c7a1d34691847f04be104c20884150b922d6443c82c9006e0a3414292ab136e191c21745c98b3e35c45dc45bd808619b47c9945d0acd169e2b884e7049a023c46545978b0218522c8c523090115c6042937e8acf010c88282910e09158e33682ad1fee1ab2291d1db087514362b1945c89c7517426dd4890d5512ee427885b255511fe23f80430cda22e223fc0430976136c208847f0e9a077c267859b229d136e021866d166e35d226ac63d0a7a10cc24044bb8cda54aca9785ed0e09123647e81bd136d117e5548cd2885f29cc5078a770d1653621d0d2d722ee2ec43a383a087df3084aec81cb17390e0e1f7938f07050fbe47688eb11de4e8c474422babae2eccaeb822a8417082ca04938e87bb03740708028874f16cc46143a1a71e23f21c1c937127624f49d18938834f069c29143818bda17ac04b434d8f9a1dcc324861f18fa126c2c843498692309c2dc8a42869316cc2d88a24860b1604a7e42bf837a4b5a05bc65d03961d0c9384043808619ac05b84db163e19ac3528d0d0bae089436f86148437004c49941ab8ca609648c440b7808602dc10d81ab057e0e8210dc21b1296086c0d58043016e0afc46a88df060a0fbc23582b7032216147118c3d114d0c16021908908ce0c141648acd091235f215fc5190bca1234abe41ab843606ac4a5422b8482283a0d5c21b131602dc28880430cd6179424694ff21f606ac2b8421b816e010c33580130a32179424685712afa53fc87d81ab8356086c11584e305b9086e1a685e521c21464335886708b64b44a3c81c119d106ae1a685e50ee102de10d80131392086c009936303562eac05b8a0e835706ac10dc34913920d244a582bf0692010c10d875711fa09049ac838314020afc1a4804304361d5c47e8241143a4d641c1846b070235fa10dc349057e0e0c127934504362bec5d58b9b141e2a6c5b8868f039609041ee91210c8e33b40ac8ba284370afc1a4824707064d1450082bf0692010c2cb838104350e0e2d988fc86930e0c4a489170ca619e43f787fb0e5a1d3c1a4938f059624c21c1c0430b2e0afc1278043124e0e0c955897d26a211ac1c082b70b0242821c1c5b311c63c2c3fd874f0976239a1c0c5132b1a358459f42bf8086134c8449037010a07ee237805a8353192415f410d934612b44ba404383f6010c334810d0e6a136cad18e4b29ae004c0d48d872b2e2b340098c99280e237c1a0818883531cd48e9866909b6392c00995a329ae133c4db89c5265212240c481a911fa06f411f9207019e1ef45968b270f1a4a520d4d32d17010436021810d03522c4a086c6690026179424680130a3204321b7c92725550d9e31e8d0f0a790d4e46f9159129507ee0fd80430e6a474c0b882dd010e) (ReplayFast.packedGroup 6 0x51dc3ce8741273210dc0da94990aa617a40d941738c8a19e43f887870ee61a3c316842b165104de16f82b7049e04da0a2c12302050506ac78920826f08ac45d8ea08247038c82c411d936e268c48c899512ea191c16a944482370cd44708e5e808b0eb402241058d1e33ac5a081bd13f1031630a844525de21ba05fc01d075a19e43fd874f0fe21e1c0a4838280a753fc87d81f1012a418201fc8bb03de0b7c01f4045a3423fc442e403f849e08ac4508cf31e62252a00fc103003a19d400f804500a60cf401f801d11760b7c13988e11d8900fe00e83ad05be19d419e803f01ae052443d82731d8a394c6ac80bf234225bc5e18bed17ce0e640a08b54817f1a54033406592de2fbc5e681a11191014e00e8675003e040c022805325ce04dc00d804706ce2f52029c01d0cea040c289843728ed0116072886d20522a7a00fc0650206007433a8045003e1204070805300261f1405f863480a740a4029401f8206035c2be824f02e6007c07081290189007e4b2824f0afa007459c82b71b0a007c55a4045803a0b7c0328103028a19d407180e5056e041421a86432052011410d8581196d041607182b701ca007433a8193205210d432140658206007433a806501ca43b445a853c8207521413c40bfa652062c05f4065806a0cba029c6430842304457c8bc0808b01142908599294e165a022cf270442165a01ac51319b900760218035003a01140298d0923a613542a8844928f9014e01a8043008a0074a0081031a120abc23585e304be2ef43368d03238245d48eb811d035e105ca7d8baf00a601941fa880680cb010c01a82af003a01142358d092802340c8e085e304be2ef48eb81030cda0474adf9175035e53ec20b846f00a6035c2018c43159a25f443c8065136e482c3d08c7726662912032c97d10f21da2029c41725ce0fd47dd8d10808b014c01a80430cda0194022801d006a014c8e980430bc6097c1578bbd0cda169c00e8053006a513c0328aa1008632243368475084200ec8224065803a014c2ee8035289e010c336825f2b7e267407180dd00ca13740be8e9324761acc04194ad19c6526a032c01d006a014ca27804304be19b415784d500ca56fc071899d177a178c8e985a710d6310c43c80d7020a2384244845f1662576c6384105988621e40f4825d2555019628c87610ab60b12029c043006a00740298065020a3224336825f055e178c7ce82a9023646e423d411b899e095412d811b260d0416021866d006a007402995bf04be0abc5de9101020a038c23d410589ba133c12a860701a3048c9834053806a007406880430cda097c15785e31f3a014a068c04304be00d4157866d2b7e0a2406840fda60e181a032c035008600742f180fd1f3a19b412f806481fb010c01a95bf01c611ec01a80432b7e038c00e85e301fa0754144878925cd03f60218035055e097cadf866d01a3045c154401d806a00740218d09002203f200ec0430cda00d406880fd003a0116022817d08f5011607191b906f6445200fcbf92142479200ec0fd0022007413b80fc803b010c01a82af0cda099c07e80d104be007400f804515421084082801520890416021825f01a200d4157866d04ce007c07e801d008a2a842108f82808b14440228536803f007402180fd01a219b4082801f002a070c2888b610a6d04160218035055e097c07e8cc701a20074336826726d618f428e87ed0875007607e80d10086097c1488105003e005400e913d038504162c280d10086097c01a82af261619b4152826705220a8407e82d9177a3cbc76492b70bde11ec35385bb0e6e14141ea83ed189a1bdc6268879020a0d344e441058c8a0412148d5a9008600d407e8cc70cda2c2c2c240fd806a03f40214105852207a2068c0d1008600d48e080fd824e56fa068c043020a03447cf81a3101503460218035020a0a24adf80e301fa071423d8123159a035c0ef81ff01a2533c2dd896507aa2bd41498bcd24d22fb2149c5490c460a468ca873a851356fc071866d05120a7c355945d18223e4a144c2af04be1fac08e8c11291103f6082804304be00d41578bbd0cda0a247cf81bf1f3a07043f5945d011a025407e86b11e5e43b4390841d0c850a260218035020a56fc4ce80dd1ad60a1e0d790ed011a075209bd0ed0f590416021825f0cda00d4032c2af00a7047c15440458a66357a01ac043086600d40228053285a097c26a8551239e1212029c433008654cc0218433006a011402981051e4a55bc0328291086600d4021805300ca041409b40658086093c0228f2500a600d40e8843304be146c8e7872905261544032828d10490416336825f0a222d445db8559038214f2029c0530a461212029c0530a460412029c045006a00442b38557240901160298433008600d43368287285a474c2ee82890c7a14448228045009248742424287886600d402982930086566c156828714ca19b412f8271054a0b241a942ad8086014c01a84330a22097c138845926150a4e021866d04be2d44207904501ca150a148c879159a25f453287a10f760dbc4db88fd2aca2712082c035008604dc219405380a600d42198105285a1212144d47d08b64b32082c043086600d40298105026e1212143c5190bca55f209bc66d2b36202484485e5059229941a94053808610cc01a825f239e147428d852301ca))) (q (q (ReplayFast.packedGroup 6 0x55fc1648f1700cd019633f87fb0e9e1fc43c386451672300c95584290691015633b801d01c2019407d853d061e14e42c195bf01ae03744ce80e504be039c07980551fb61fc43fd87870e9e034444491cd28fa11bc164897d08061f5c2188c1716f6171c9c78a4081a319dc187858301ae041425b80d108f504167ed87fb0e9e1fc43c38105085a101447789250e3224f2082cf991fb61fdc3e3864d16f648945928b1d15fe4a5c59140558cee007407980e100ca56fc4ce80dd01f614f429c858301ce0c3c06b80e502360c3c06b90e7021619dc6a683f100aa0e92079c0e100ca56fc4ce80dd0cee007407d853d0a72160c07380f32972041408e81291a1222248ba82c9071653fa094c67701ca11ea08ec2af0cee007466484b7297e045c7cc82a30b7645d4a7f410581c2019433b801d01f614e42c1853d2b7e267406e80e701e652e418780d701ca041408dd47d080648444c4410b8cf21fc43c38989179210c2082c677003a439c06b82af022e11ec66484b7249a52fc1518c0d22ea541c82f8b7706c643bc3c3879917e631649ae8c5e81cf0c3c07080e504be19dc00e9399086e0c043258c9d1696039c7ed86c90251039e5a5810a80cb19dc8ed8065258251dc29e851501ca007408d84851a6e0fc41938d4d002e539a032c10501c203948ed94770cee14f407380651fb61fc43c3864d0a2a00745a5848525f242b40f4811d14264e6c18b813101ae466451485ad186904c6a3b801d220a5454ae994bd00b504a60f4811d9b4e4e6c91a8a290b562952032c677003a01946268ff081cf19dc00e8b4b17de039a08dc6770901042e5f78a752341041633b80e50901040e8e6848081f7145c28a82af2b7e267406e83dd050e0dc2079c39d0c1643ea072c0e101e653ac07282ef00b103ce07082ef23b503c60dd80f1271e0a12078cd0104f9039e53a92aa81c319dc01f801f002651dc1878aaf003a03840738fdb0ff61d3c07887f10f0e004c289923502921f5c2dd91f91522276438c8a8081e32a3c4eb871914fd039e33b803f003e2abc0099477061e038400e80130a26039c7ed87fb0e9e1fc43c38739246a05243eb85bb0b3e47e40f1954913da4e3c57940e79fb61fec3a787f10e72004c2ec87d70b76167c0f1954915e21e9c4f540e18cee007448d8677003a194c33c87fb0e9e052447f938f1299019e523938f170500feac68012803f007c01f8066817f259462185b50b6e27a44ea95492aa2078c7258a2e80cf007405f80671fb605243f887ef0ff6203c39c874f096e03840738bc317da4e3c142815d11c9039e00e81491fb61fbc16f846b056e394c0de828511ca174447140e197a224ac5f385d1122102fe0338ff1194a19343448bf11fb61fec3a78965002602fc0708fdb0fde1cb43f887390fae203c1df85ff0c9a161caa882592a920a0c0f181c71c961c8c2dc8c4081c357649c789da817f2c542dc89f080cf019c99f846717dd019e49a868f184a4684029c6531235011e4f98b170bbd00fe023801f003a00fc00981490fae203c2dd84b729fe51dc9738dc300a63d7c048841701e5011e00f843d003a00fc5f78047022224d448d868f0026161c32982590cf246843f887ef0ff61ce4396874f017e06ac16082c305064f2c378871d033e4e3c03340bf917e0b2c033c5b916e5011e00991db28ed00fe00f846b002603c4a3b8839008d007e033803f003e007445d82df091a046a00fc03f017e019c00f8257003a039c9a2847501c1039e00e88bb2bde508c0f780e108ea360434b87fd12661cfc25b8c8d07c60b0a070c8bb05be57bc15b8e53136e24cc0de811d13c2313c45740dfa94e53e201fc06701be02fc00f80e1003a22ec037803f1b464b7ca1181ef0d2e200443e873f0f1a039c4bc8c0b1826306a073c63f0a7a098c130863b0c8200f45e740e192ea16e447e40df803e18fc195853c817f00744e68067803a007c31f80bf01c2190412b863b00ce037c073801305be098c1308fdb1fe21fc43f787fb02922f0c5f68be701f61edc396874f131a3d8ca19938f07ba076c476852d084e35da073cbef05be0eb40a481052341037e009801d05be32942b080df06ae0cd40c48581128e201476740e1817e019c00e801f04c218fc31d8641002611d40c480e101be0eb407386890cf246843f78bdf0282174418a40df92ca037c2b040e7984a4cfc33c91a10fe218ac34787b71682471458d40e1875a075c073810301c23fc2081c6790ff61d3c2c082df194a399474281db05d60fba073cc25267e21748d040bf803e039c05f40f3827e1282073c0f100250386111933f17be05042e8939e81bf3d343b040678902007c13782b7008b476c0bb401f803e011406e813104f101160228480808f0adc13c4045803e037c081401f803a007c0818145008a011c070924b00ce22ec16f833511c204a47624067803a22ec16f81ef00de4b7c0be824f0456228467986970e7e23747988c0a808f007408580e7008e019c16f82b7117626dc7628dd1119e0c740794067803a4b7c09b4045828a040c06b801f0a8200741d6848101c2004c925858702fa05cc022869502922f0c5f686f70cf21f5c40787f10ff612dc1df87390e9e0924175938f0332091c47287232a8d01162408013003a035c070817d075a019c022417397de30941d6817282fb) (ReplayFast.packedGroup 6 0x2eb49388a1080a706cc2ff86770086004c03e81d51c96078c11481e903d6078c00985190a8219dc021822300a6092c33c87f10e72091477589f90b6e06f48bb4245947a4cc44f142238026161c7ed87f10fde1fec788874f044650cc07682d325024ae410c82ed077e05442e780a10fa608fc42a88570dc9088e34481532662238a0f5d3510cee010c0f58b931422014c346909883d74d447ed8ff10fe216dc39c88e32a9227920f4ce4b2a8614642ea906f07e252e430c81f11ede093400c802304c21414225866f284107560d9867700864e2433c87f10f6e07a40f587ef0e5a075411189c10cee010c1258b39266254f44fc4223836607a40ea867700864e2433c87f10f6e07ac3fd874f0fde3c4429285810bfe004c2c3807d0d120b4c94092b9286657541df81510b76086411a80a10bea51ec10d8223108e24bca8985cf08d61f4c4be86e52662217a111c67700860b7c110ceed0a8a3a1210dca7d03ad07ae0f588e683d3149433b858100fa4c0cae095f3212a0d1a0d9c6770086004c03e83772a864e240f4821b03d2004c03e83770cee550c02193890cf21fbc3968f110fe21e1c11081b514de004c03e83770a4a19dcaa185812be6010c47488ff11e606cca2688ed0c664c8a110c1e9002601f41bb86772a86010c5088a092aa2279210dc3770a4a19dcaa185812be619e43f887b70b6e07ac10d89c113524b0c7f8421b86ee4754187840123861c7c00c8017178218f4acc41eba4e225120f4c01300fa0ddcaa181d591c619dc02193890cf21fc43db92711225074654b927113a103c665591f90e7e16ec07841c78ca619e43f78f11129a2474949851901d906d695c8c0f250106ce009841121f212dc45f880e82a7054c487418b934212a44d6417b91e212a44794153895224320a0cfdb0fe21a249988ff10b5e277a076cfdb0fe21ce41708e3f2a9102fe208958880fb19dc2928043003e06dc076807d017e45e499f8bdf02924d047ed92c30ff62b0c51540bf8a4a02fa076c677003a01f42da801f036e03b499f917881db19dc00e807d003e06dc2da8fdb0ff61d3c8bc84b1268205249c788f280fb03b403e40bf8cee00744638fdb0fe21ce405f40ed803e4bdc33b801d036e03b41388467075a0b7c2da91790cf21fc40a487b71ab20e6429640ed81da19dc00e8bef03a103b62da801f036e3f6c3f887b70a5a0c6427d401f81da015400f8677003a26e47ed87fb12561d3c38c88f4822b1fbc3fd8f110e9e1a7c62582ea81e3206c95c40ed80aa250c00fc01f00fb248433b801d12ee3f6c3fd874f12721c64475401f803e03b403e811509620bbc44e8677003a4cfc7ed87fb0e9e4d040a093910e32328203ec5b518a216d433b801d03d216d400f807d061e03b433b811505de465c0c5911502a6120a076c01f022a0bbc07881d5095a19dc00e825f0b6a06d47ed87f10f6e03b44cf943b02f503b67ed87fb0e9e1fe437d87f10f9a1edc2da81c708ce06cc187831f06320c4c1c7895d126e254c41b88971fd244542c792070372086412280d70b9603b2078c115043612b400f8677003a097c2da80f1036b26940f588ff1e42222c0da89c081e3007c7ed87fb0e9e1fc43db825f0b6a03c411091d50a5a149c283886d0ce206f447b4221861e0c648cb8411222a28b413283de843704540eac677003a16d40ea41eb837a23fa0eac46703a907a659c92aa83ab3fc449a89970d1e50620e8c5b51fe201f418e8988822b19dc00e811509662fbc5f689231fb61fec3a78719032504562da8ff1022a01f20e3d1d508ce071c99a86510c9a265a0e3c9c713763f6c33887f1241221b20dac5070ce221b20d9c319123d007e0d981b5120e194c33c87fb0e9e19dc02181c7110219dc00f41b583662a3408e8b731fb606d43f78bed15de06ea0dacc211fe106ce33b801d036619dc0da86530cf21fec3a781c710a6007a0e3c2d3271e19dc412801e836b19dc415801e836719dc481865303662fb40dd8679035e1fbc2e8891c836719dc00e85b51fe245e40de8a10835f010c4a641ab83c6515203ec64500fa189431190d883433f6c3fb86c70f8e14248ea936d06b247b20cfcc3b0b7229720ccc6c12229064e47684b311d504562928114816f142405b418b88222df20bec43d0cbd05ce23c801c82bb1efc2954145812a0d6a09bc657225d04c60a58ca8825307ac96d411d8cee007208dc5c5043d045618e8319022903ce3228ff101e61dca033c4b3062e019a039c09f00e5045e2d985b113f9042e266837921d5041610f93d90b7653da081c5b9186d04065b68311141503ee08891da81e71a3452d40678c8a019c3f886790c464e5a033c78700cd039e224850480cb1fdc36387f10ed60192072c5d729fd03867298e6d03b63a8206ec37723f243fc2fd83c72479034663a8c5506862f5a033cbcb0ee501963e88b8506c616ec87d40558cee0074070825f00aa19c42888065055e56fc29e913d101a019c1ee95a1022e20c2033c1d1246e4c2ca2c810121e1019633b805525be4b040708677003a015496f867f0ff61d3c3f8878701ca0194187851104be191489e840300ce040c601406798a210a492d4065861e038402a92df0cee0074288867101ca097c322879d227a100c33f87f10ff61e1c3a78481239a300c03284290662209c0e8854f08b2)) (q (ReplayFast.packedGroup 6 0x5d46b28e6503523adc10381af1dda48e482c8457169d06be01b8d65100a476c77784611dd106a6088817521022d3c15880f882ef35ec0898dbe824b35dc0898dba820f05d408882b10d0a03e45a78275024a420473280871d6e076c0ec8e8481f3016c02c8085002e041a079c01d057a03cc6f482b5060a00746f482b506225434076866108d2566c16c806c81e7007434282790c7e190400e81b302ee03cc7b992b3260203e4a9883cf2ac6113cad34177803a4a1413c82bd2a1a1984239817308da2f4ca8a81ae81e7179400e8fbb04f209841318641057a0c44a86923102ee11dc0d4959901e636241d440f394ca0074036824f0cc24b940798af7168e25ac123826482ef17bc2f2801d04f209841318641057a0c4402c91db2b8a006c0bb837f2b3206a20d9cfa1058506be28284b7130601b491c95c504460944451889f036622620d4c6612a1a01b44be82d908e248c407988791aea55ba079c0f311f626d42db8bc681e7093c079892b11ea16cc120826507c2318456b81a9172903ce32385af2622071c0d780f285b325f419988b711a6227498888a4857b0074188950d05b20c4c18e959b09c2044401b951500b2016c8ed83a90032006c04382db08da0df40f88f7312fa0af42dd887906321a143af431992da25cc3238318863b0074189950d02220c4433080ed04f211f42808bd3006e54548ed95c500b248e4282801b04461c4c3af896d11d625c449c8921037a4fc44b9431991d62afc49c43138222007423480ed00890b66088801d1bd20b6423480ec85b3044400e86612b8a00dc8ed85cd11720c44127950d05b10c462bb84d482db19847ec816d25110c1623680ec8603007415a80ed00b6113c16d928885e30ac488242e98c9a46820cfcc47033d051682f81451eb90b860f1919a85bb3d34a9d943707450b6e043808505b905b60b68c56858315548b5416586b20f9a0b1c16302ca4a22135c26b048e09044ff426b948608fc5bf425191b2234446b88db1f9a2332112d147044a0942076c27101d908c613586631a260b042238fa3012a3a4a076c27304620adc342847301da198c02d923900b2476cae98805010e02140448019222a074c2738d550ad6186c2fc4231856e1a140768663046200dc02d923900b2476cae98805010e157c00c81d30582571430d913b05b30a3445488fb048e239a118c6630a7e2d8468b81d304620254832929c841708fc10542c5857a3d3436142c39ee6393c98042c18c8630249b542bb8cc23552156d0950c1a451c7b940ed81da0adc34295d3100a186a076d1db01d903be00b879081db09c4077847d056e1a0c156857f04e6574c402907f006e016c91c8059010e0214057801905ba0aec4a38149299e07c414688f511de23dc4768c8f01d90aee2bf806d021e2d3c44b40ef856e11cc156857f04e6445415d82df100a016c91c80870bf607640778149128d03be16f84e5032203bc0878e2b1d06544a15dc05b010e021416e93e28573021485a422f845e52ec7b942ad856e1a1458042a7a26e45ac35442a5854a0f641ed8a60854b103451942a187a61b8214fce71077639da06ac0d51aa50a4e2bf8686852315d43434289847e3e02143d2571ed50a162028aa684fb35749804277a91251747b94117822e2cba137d095293e13ba133c65726360ae494b41a18a260682132ccf719e909762dd82578a2647e2125c5b30b8a45fc9e14249a76a41f20f4c795103100d628982490cce52340f49175160600d4a3b84c92731068e0d18b028493199c0118b0327b507460e88602848b516424c87ae844717942494221837a0d7210dc5d306ee450c2bf40f38c8e319c5bc8b21037a1a3c9f887a1157e03cc63241c7947627bc0e38a6083d725f4972869517fa195489987b52b923c448b88f790b76171c25b860902dd07a6a468f9f1f3a0a9c048810883ab016ca8a94bc83a3116415440ed863603b20e3c68f035d06ce202932c835f16bc1a040ed8686196c7b08f6b0f1612dc3e380ed0d5106861bb84c2831f368466f414186ee10048e18be100321c7a079c5bb057503b62dd91e881d73eec666409386360c645b3407d8122024c2fe40538a32063a021c677008601f402980eb01da194c33c87fb0e9e06844e540ed80fa19dc021891a81d719dc0d7407d836601f47ed87fb0e9e1fc43268689002603ac28c86770086014c292814109ee03b4a1995910af608fc07941b380fa3f6c3fd874f0fe2004c07585190cee010c02986470a4a06cc076857b1fe2300c0a4880f08ce20d20d9cfdb0ff61d3c029890303aa3e4448b407d802603ac28c8677008601f48fc85bb02921f5a0d0c1491f2103ae33b804301d6014c9c486790ff61d3c3f887b7036606844e5887512690686572927113c503ae07586890cee010c02993890cf21fec3a787f100fa14940d084f7028250cc11f8a1502f603ca0a0c05302a605020d0c1e9002503ae029852501d6071c278867700864e2433c87fb0e9e1fbc788857d00fa004c16f851f14360684169943325024ae464890e31dda0eec2dd8219056e0544050804f043604441108847208106860e386770086014c9c486790ff61d3c3fb86c702821a5448b8a87034227720e3c6770086014c9c486790fe21edc0e880130292071a0f4c0dd0c7a43e425b880f03ab19dc02181488367) (ReplayFast.packedGroup 6 0x2cc73a80991ce202c405380af009e0ebc1ac8e691a7e383c7378e7900ba08f436786d1030e39ec10c86dd042a052c0a68e77019737fc0658dbc830f02c4734804f016639d41d780af1c1e029c69f805d047a1b3c68a8e6d0db21e043a8871b0da200f404c8349030e39dc0ce8e7305f241b41b584870b0e4984a1e84f10bfe3d020cec0b11cd202bc70780a71a7e017468a8e6d01320bf41a68e670426067436e8e3d029a3f3c1a9c11f1b79061e0588e69014e34fc01e80b31cea02bc707823d0d9e1c6c1a486d90f020ebc04c84f502a20fa42ff8186869b166c1eb83090a9a422a0cec02f0e3601740598e750112084c0ce87f5042a161c6ff8e77093a0e121a4c0b31cea02241c3838d1ce60ce617e86b706fe0ce473385870a6a067471e423d807a09741c3838d1ce60bf411e8337087235e212ed21b244638f46bc81271f9d061e01e80a71a7e01740578e0f016239a40598e75075e013c0c38e7305fa476c0888127023e35e46de80bb047a1b4c36786f31a2a1fa49158e6d04f640f473b423d84ba484c29a8e3c830f02cc73a83af009e0be407d80a71a7e02cc73a838d00ba02bc70780b11cd202641a48e3d005e486c10386cf0daa1b643ff87511a2a1c343c0836b1cda161ca1e8e7709ea3d0411e818686933f3c093811f1af236f40168f8a868f39e4a378e70852714940364291955636f212ec33921fa0e1c122d2231af108c6330930120e61aaa0f5c37705aa07ac2dd86090b4212dc0f187d51fce55220dac2cb1fae32aa0d0c66704be0ac435f8e8a82df4c7c93840f18cba0b4c2e29372819f24b406780f10832010cacb825d17ee4b944be82450b7606846498be92b8e0b4c11881b502de171c5fe85770c2a08d417587470e72273cace425d848a16ec0d08c9325ca25f42e285bf17fa57940b74245ab8e068464980cf17d24ae4496823190361d3c0d08c93019e1e9c5f441eb8cb20b5434f88130e72552462287e081e3068464980cf17d24b944be95c703d6565c009851301e256720f5c1eb17fa5434138830a8343033c4be801d0cc2068420c81eb17fa566c288950d0aea08c414841a192fa4b9400e892d037a06845fb8241019e2fa434a95c72b3a47bc9f895390a52135c0b741a18342106441e94d717fa07ae0678be92b8e24b4ace823f21090686972897d0ba605bc41e80cf0086565caac8bfd2b8e24b41c8959c82831a545868816819f4b944be80cf17fa571c496959d068e0ac433381eb17ee086c0a087db0fb21f8c3e68f110e9e346ca23938f02de324c16481a10a260914944421b8cce0ac414941ebab8e24b4ace83470cce0ac434380cf17fa4b944be9573083206f41c881eb02de086c6494141a5ca25f443f93af04ba05ba067d5c7125a19c4972897d047e56741b98347260a0ac41278291083206f472480cf263a05bc28c8140868f565c00e8c9306833f8438c433d93260d0c4de433396ea2292105c2d104150b16344933a8543198435486ab02e209948a68de90afe146436182c505423a4c0d88f66865f14d419a43278c8a15cc09e8a131fbd0c8624e8592863f00b405e805f009e0ef410c80810dba3ebc368813b00e2121c1c3837c863b485c03843198042224410e43138b664f0a188c22929fd0c2e33182908507196414188150fa90b6616889e68587015c4ce805a857b09c402a429585aa4baa144c5ad09f1088e33193050aee088a132c2b501d909467f09432844748fc0768686838f0a245d08241140d06be11f8a5682ef16ac978413d8cf23f6c3278c14820f253c7f8896280d7041c035861b0c263fd41e691e70a6e418409e84d1207d05964998995139a47c44a5413d9ede1412083c06b07820594289907d0f3a041c83082fd02ee0fdcada8445249e3ed409e8f2e8353343ca3c4177878202cc1fd4165a5b62ccc9b24107a0fa1e74024806b05fa144c0b2810702ee52bc67d845128f105de22290ce82cb0f0483e906109a24f42083c1071656198400e4125822614f47cb90b30c31044e8178f3f0c31041e08382fd061614dc084c5790039041e1bf93a5079a1aba004c111006e071c11182510eee002408981071a76349414a81db1a81041e0888265038e088c12890250eee0164015801700b60214a8a80fb0142041c0bb8125052a042421e81a91cc6397c730839702ca415a0d4c20703b63a0473f84631cf904961288265204a1ddc088805b010a016400b8009022605dc015951501f6028408381af024a37846f19213072e05920bbc00b23be05dc0ed812480130444132803704a240943bb80590056005c02d80852a2a03ec0508235020e00246bb8d951b32081c1cb90a702ca365c00581a923be05da0b2c3590db21e0436987550eba0bd48198165064a15042ff92ec84cb044482c811104a2088c0e38175169e0a547428fcf03b63992128c11123b6071c40280372ba6416402d80591d6635447568d83010a005c1cb81132446371c369810923be1d7421e8d4b1d5d088e0e381072815071e088803702ea3564a8a91db1d963b1482c958100b601647e780850162005ca5081c6820f044482c81070222476c762912d01663b2c01b8777016252840ba80851ab2560482a81c78212477c21e84631d8d041e0888fcf020d06be6ef81131b29041e34281068353360c0ed8d76820f041c2a08111006e)))) (q (q (q (ReplayFast.packedGroup 6 0xf5400380bd27a604c482993cb1b7a047ca8a40c9805235e4064816b093a4fbc21e845327ea36f2064ce71009e00a46bc8007000239dc14f815101921b74a4882111b7a059c7da407b9ce20f0400080fb28be0fec73b812100f503ee7388dff07820004a2f83fb1cee03ec03dc07b1a7d04e60148d79070e0e7c9118d3e82570284805412189e204842818e0e824301741dd804f005235e4003800102a2026c820818304221c2c7da86f302ce36f4220949081f700a46bc802d00ba0eec02784f1000e02f40ab85031c1e026c9e990b720821c2410886ff027640ac24381e51a3e2a1473340c9887a110405c94a31b79030e05d922a817311041a940a78c363cfc29c40a59f7634fa03ac387209901ce2bc92f5052e37a41e9830b1ff100a60009078804b027c3cd8070800f0444001c05b000306740038e77015e383c0a880b31cea13d41d880250132017400183e50ef61de43bf86d10e1a06140c180710222000401782151c7a3d6c734823900e9000e0598e75072e39bc00180b31cea02241c3838d20c239ca001c0070006190425082b9000500361cb940520ad001e0398e6f016639d40538d3f072e02c47348003000e02bc707800d004a415c36786d90dfa1e048068e7b00520a6ca98934f1b7a21c46ff4029816202bc01280288103049c82c4073815e383c0538d3f016239a40038003004a02cc73a8085010e00a414d95311b7a37fc07d8fc5047a39e2014ce691c1e401c736400d829e0534736829b1b79001e003844f1ce1001e0068e6f014e34fc01880b31cea0e5c21e8d4b0eb61b44003400d816639d400683b3075e0d1c73d400d887a113c2298dbd01f639c400180250132021c05880af1cd2383c0a6800d0426399c0d881f0800f029c0398d3e8007001c0148e71014e34fc0408e6f016639d41cb80af1c1e02c47348025000639ec806877b0da20972001c04f016639d41d78397014a39b40128099000649849a784f1087a0f9479e8d4a814b02bc70780b11cd2017468a86cf04b9000e01880b31cea0e5c17a8025090e02946ff849d1ce6491c804876f087a1d540018293064902960598e75072e02bc7078025013204c419180b9017a108c6bc80392b5502060578e0f016239a40538d3f00ba02cc73a80291ce20ebc02780070132022401e80c3070e0e3473982fd2a5a0c8419b84871bfe10e40a58d7903ea0c7c7d78e7b010202943ac40c3816239a40538d3f016639d40148e71004a030c71e921b0db21e048068e7b030e39e2061c0a71a7e00a47388007004a0324001806d0a6a39e2001c0af1c1e02cc73a83af004a0264462942109e2121c1f2877b0dfe1db4368807320da488c0018e731af2127409380c31bfe1b9c09d40c9807a114422984490552190c299906308d20622063c43d1a9501ce04c8070805302240038e79089e04e489b4007816639d473b800709ea04aa003ce77000e39c40538d3f025601cc02e804f016639d41d88025013202240a88029042a1b743bc871d07ca0e1c1c68397016239cc7378e69007a0ce473c402980e602cc73a83b1004a02c473482131cce00a43be877b0eba1db436880c71ce60be41c695011a3a0da42208dff090e051c6de40c7816639d4043859b014a486c0fc8e3c814b0e1c1cb86b705fa39ba014c025016639d404c83e507d60e1c1c685ff1cf200a473940739cf6031c02e804f016639d41d880250132086405287790db60c1c1dc815b1cda0a446ff40298d6e498c2a98af8800f067473b8007005239cc0598e75076201cc36c8781032e031a039ce77000e00a47398303010602c40578e691c1e08641098e7b1cce1adc2cd83871eb2486c9118e3d1af203240d28be4805302cc73a83b100e61dec3b686d10052031e0588e68805302cc73a82170432084c7368e7b1cce029c69f838d243638f40d280c71cde01240578029048a383a063d247090e123c69c8dfe8053022404182fb00520d44090855d018d01ce01280b31cea02641f2838d071234fc73780ab1cd208640394007800e06760538d3e832f00940598e7501320f941c384e9004a02cc73a809907d602942ff8e7b1cf215548f38357135617ea003c0b31cea39dc1d880250132022402e80071b7a012c0ad86db0dca1de43d583e5070e0e5c1c68e6f1ce613a424384c5087a4192003c007025702bc70740739cf651bc73c400780ba02cc73a8e7707620094043812b087a065c3a882150002001c0588e691e9a39cc1c6807306d6081c0fe85871c7a07e47334197804a02cc73a80990ef20f941c68f4d1ce504ae73b815100ba02cc73a83b1004a02640cb86db27fa1de424383e5070e0e340954197804a115c4394025804a39e2095c4e91ce500960ce80b31cea0224012946f05821554737843d08ae113c8918dbd1cee02c405380af1ce61dd46a1804b1cd234fc707825d0d9e1d440cb8215039e04ac10985870d32405c7334025833a022473d80251cee0d24737906508ae36f4025815b06990d6e35e93f4869b02cc73a83b3013202c405380af1cd234fc707821900ba3ef411e4349804a39dc0598e750766026405880a7015e39a469f8e0f0c020e5c12e84f5285500960598e750766067404c8089010a412cab1844f1cde39cc1a780630712009400d87a30162029c8ef8e0f1cd234fc6de825d0432012c0a68fbc833b) (ReplayFast.packedGroup 6 0x12c1f88073299e534c98391a300821f3a039c04b260e0fc406c857908da02ac03940d99f76036469b832d00960fc4983804106da04e424092df074a0f2c7fc852f160a0bf418484b72346037c30c86ed202e341c1989479068a19d49be83dd2b7d037e11a805502c903660259307096e0fc48d1804101b20e9469b836d05fa0c241e585330a6a012409c95c11ff208d4a2d801302c903661f880411f8203ec30d40cd83ce082a025c8630095031e4b080cd064d012e02590f50af211b431b868701574a3c132404b825a012a052c6550cb6328a046d2db1666145429e404ba13a012a035c08d011e17f2025c04b0a061862025d2df003a0104376807d0319010603583f10096010428994b905ae4692025c04100d6144c1f894b91edd0106020851300d6012c7e080ab0a7a0cc403b404b808201ac1f885132972093403583f1074a0ddc9838d372b1a0294a1085d70095029603583290a260fc4ac680a4808301ac020846f2b89010603583f100823eec1d283770a2614f418791032b8215e48bd93071a5e12dc02a89bf0912031c4ca8287130d010603595c107e245ec98385132b1a14d42008d372a8a010403b83752842029606c80e680d701ac0e0806b0a2600f429e406b814a015c0578f3922f6048458380a50242144c697806b1e7245ec2bc805901be01540d194b92b1a343c138826d0c86330c08f938281bf029403580591e7211d48bd857900de037c09081ef130e26544ba828511f9037e035857912c2029479c917b00b211d4066810680d71e7489280a50c2a563430d83f70bb6144c222853700d656d4a4b901309150296052813b0032037a09dc0a50c1a53fc09d851322d214f417e833708ea476a052c79d027601ac83a81c12562144c29b94a92b1a56d4a4f92ef014a0df4a678d910c2504ee28985a321f618348b4879c8273132c28240e78a0a039c42c4121824204c60e0846f00b10486289853d08de476a08ac2d10c9a1f5c33c9391101e1fec08a8175096e1d3c2b9930702421c6451885c7145d04862d585b911f100167678e091d323aac0028d6281f70fc429a8573075201046a640f7834a07cc9bd928a81cb144c320863b04c62f3a06cc2631e5e33a2065c1e90d4103260e58000814f3e5c05340c7932a0d0c4b040a58c7a3c240df853880f3007467240698b764dca017ca3b005e2de2025d575003900be03c802f15762c8416580cf0d1e01a4630864700964ce203cc04b005e2aec59082cb0d1e033c6348645267101a60178abb16420b2c34780cf047e01e40348c6722b254e4175861d03c6079c3a48c650e6255bca4994ee80f300bc55d8b21059631ac32c93732a7216ec0f181e729fe3192034c579005e2aec5908259110e5534a6b957518ca318c2dd850f0511012e0178abb0b6e16b42dc85b318c2319460f8c6700d231a42bc911b2a9a41f4a408c6b073a196430d8235009501a62d98c670b72307c2d68c650b6e31840178abb0ca608fc025cabb16420b2ca9c82eb036a078c3a280e529fe3c4463585bb150500be590802f11062214067868f0096319c2d9824300d231a432291a11a5a3fc4ae18abf2242193c91382cd07665374a9f40698096319c12185b30d1e033c158824f19de45643b982c905a21f6c63593670e09012e347804b019e55cc9828c6118c6018e28481a6809731a400e834118d500be067868b0b5a018c0178b212ae64c14630839118c500be5908883019e319c017804b18d100be12181e70b5a1a2c32287df0fca1a5c78e91a11a5a44842e085c31f921f0439586250c52489c2ca820d058e00bca4a406398d20ba400e8c6a8097319c12181e70b0e093c0d0402d847e00a61699372801f4dc452f85b31989001e2678d4504661ab2001c1d90cd207b2000c001001e383a000c02d014a00047cb8e6f000e39cc03c83b702a2018c0148d7901360e4c02580c680030004034843d0242000c03c4069819236f403484c71cd101a60008217042608647368e671cf601a47e940c981f60292063c7530db901e603c802d805a029203cce77000e39cc03c8e71076a013c03180291af200041e284ff07f60ffc1c380c91cf218443058e691cf6028410c80c70db903260a5814d0195031e3689223014902e627684e480f3032422783cf069e006c0008029017201e40638d3e8193000401480b92096001c1d140b9889e0f3c27f83ff069e44e47a9847b00f715dc8d5400780f6001cab18e7680f73eec69f800f1c1e00b4064807a800f003c70781511f7634fc0148d79005a0f0404d800700023d3421e845701ee36f4378835b0da213c409c83fa8097001c02583531039000e05c8002801f0004007402d826200b2063c02d205a383c8ed811f1b7a053473a80291af2001c825813b1cee3d3427a8e73071a419a016ce751cde415c36986eb0eba001c0148d79005a03640148d79017602f46de8dff023e47aca5180c71ce100961d780248277027c0148d79005a001c22784571cee36f407b80bb0de21b44374905700e2036c7378387084600f48234025872e0d6401240f7805235e4003843d08ae03dc6de4131800242c2090d5351ce103ee0148d79017600b4003904327e903261c380291af20d8c1ce839f027239bc69f86d30daa1b4402e809b0de61c3407d8dff019247ac7998dbd087a4fd207dc0291af2)) (q (ReplayFast.packedGroup 6 0x2de00e830b0aea19841808f86814b044c138801d02261a1415880a5045e03ec08a80b7008200bc32480cf12521a3c028951319aa0ccc2d78135121d0456028801d04a608941138f72814b044c00e82b10149044e07e8fcf0202041e82c91048203416407940fd803a37a4028857e81f7058c0ca40f780a2093a052c27301e5014600e80510d0a135400e805105620ad411780a5214a342c30d40b79c1a38440ed8e1a814b09c4028409d9c62374c6cf8e0b1d36359c04e8eb880a3007433080a51bd201ec2bc80fd07aa3eec083810900a206dc79f8fcf00763edc8bd847708e205cc0428101019e3554075904519f6310c20180f7016e10a43c587bb0a5a1dd44b64051803a198403d810702123eec6f480fd07aa15e405282ad22f603ec23b847102e6049c13c864104c618642f08113022a014419a84a11a2104567dd83d5075203dc0008ea303b63952089d51d2a624a2207dc0fd07aa00743308de900f6041c08482ad22f603147dd91db00b2016c00d82db2b8a4b8c07d8db90002076c8da410984be0aa408f804a820f007413b822f00220064882812700b1040600e8de90af212d207ec0f9194e00746f480f90c1603f408982f081fb00746f4857901f2182c7b980fd08ee11c4980817127de01ec27f80cf096e0294a2f85d30202033c5f180b70c920c6c4d38617100502de4bf88211302242405b88ec82030d843b28be30f6e04044bf856f130104063c391171ec2263a07ed51501f103ee3af890681f3020401940f79a32494c4bf8821121202dc4c04051866a42c4028857106e60cea077d20d0f1503a611f817f03c23ddc7f540e78c8e3ff206fc16f271d03362d680cc81b302a4185408d8baa0232016c6590059034e0a7812a818f3e8460240c5823e03e205ac4ab212d02ae2f381ac804f009c18640498c8e0572018c0490a8d0096018802481530ac42368264814b01b42bc8de880830ac4020409f849e3a8204bc7390355023e30e937280a715cc029408b8cba1714045408d8a3215dc062408b85a6509203ec6790fe21fdc39386c71e062a949d7407386ee2fea035d38f24ea1d1a025cfcf20b20bc2020c46904c900d667282d11765001e00e8007081617c47c7919d006a025c057919d000e3e3c20585f1006a133c69994cf07da0104303403582c62c1423c9514800f4674267804b299e01f4035801d0cc24a24a6f80070c1e0fdc465816900e5001e267801d2512012c33094cf00fa09f4003808b011a00d46aa828b0c86107c09f4035803a11cc02584cf29be533c8ce928900fa09f404583ed08da0d9423c86611aaa44a4342825f00690236267804b299e0074944807d04fa022c236847908e61984a8286411aaa0ac401a821a811705a438383fc800f012ca67807d0c6e355c003407d899e0f041e3856c800f001c2fb8d4480e7133c12a80fc801b027c006404b803a012c0ef874d233a01cc057838080e7012c0ff919d08da11e423981df0cda00146ad8bd304b602d405495c11a6e1a1483180ef291a006413b406b899e01aa025c4cf0096128c24f815f0c723552025c4cf009601ae980801c8097133c1e6804b00d6021415d801c80d7467426780e9051e0d7ca82404b899e537c00e4047848e559a020c12901a500160358579003a0014039804b0082011c09c90ad02620232023c04100e60014023806b0af215cc4df80a512ea27144b089cd132a4a5c3e187870f9a4e8c0bb898706c631cc133406b800a01f4039806b093e13fc002807300d601f424f84cd09a253247fa903f0c3501f695880aa80d7104417f404780e6023c045934b00fa01ac34580410cee0014009825b018e011c06c864d0c9e270206cc05526961a2c0db86450cf21fc43fb87ef0e4e1f343e38f1101b22fbc3b940d98d1646840c98bed12de08fc1078141255a4a5c20b839512cd011e00280730082004c12d8046815701cc0258041274a4b6c282408f80e60104002808b0a6e2e9c28a863d26964be424f84cd09fe3fe2045c07300aa14cc29a807d000a3d7c17f911d2b3101f602a84751f9d01ae002806b0822015403e853517e901f6035847512a20152035c00500e60104035825b002501ae039804111922d2c9558047808201cc53a8101022a011a010cfdb1f1a270200ac44106b500160398015000a008429c853f0c7e18dc01e8475213500860028f3f0076186c1fb8056800b00140258021205e1412010c0150042182c79c8125007218fc4ce94ed04f10086002804b0a09005602080150af215cc852801d03a90056002804b12a214fc79a8504800b008400a80050af201acaac826f09fe186a035c0050af2008400a804100d602ac6f4406b84de022c03e8614800b0074020802104de00142b9806a800b0084039826f000a005425b80410c2a022c30d807d07aa4d2c18780d8811750848028f46800b19dc00e804100e6015404580f700420054a10826f0c361854802911f1e8a05ac1388004811700840208573023a09bc035c4ff0c3201f45844021804211bc85240218082008426986ed03f500869a592df0ae601cc23380490a220cdc17f939928fa0c6200ac04100e6022c23684d3295a0054035842e802b008400a934b109e0cdc5ad80128117023c04584ef003a022c041857927de4bd483b861a81b325d44e289950736268a039c0730212) (ReplayFast.packedGroup 6 0x388c0588eab0132021c7dd8d6322c6364c02890110da61b5437586f30e1a034c767811f1bba02ec860902727ea036c13d84f1087a108c7d28de908f500360068017015e388c0588eab0112021c7dd8d6300b23f3c82c92390032006c72d8d93087a0d4490986d303b61bcc00093f503a6377414e845d0ac9003600b80af1c4602c475580b31dc202647dd8d631db2013c1d7801500b23f3c8ed802b1cb63b543808cad040e009444b800d047605e200ac03b002e04440598ee1075e013c0578e2301623aac04c80871f76358c08f81271bba364c0a680151dca014402590c120220b9c13d86cf1d9e1b6c81e82191dcd01467558d63040e46cc7ae8e5a802b053427a8014802f00ec7dd8d6300b6015c7db81110072396c6c980171dca014476c83bb00be1b4c08f812d1bba046471180bb0882026c9098fb31d5608441264051802e3b9402b80391b2642c400d801900b63eec6b1811f025a377408c8e2300ba01441a7405d8136044421e846f27ea0d6c37884f50da23b8403a9222802f015c00d8061002e412476c401780ae42c476a802b002e016c7dd8d6305ea04b4711809b00ba38240b58f152506121c76e83b507260c741b4405d80763eec6b1805b00ae00648588ed50072364c02e8ee1025a388c04d82f51f6e396c0158111017a047ca2f8ddd070e42fc038827b0d9e05540cd8ecf22920002030c3cf078a3b6402e8ee080bf0444379811f0186377202ec03b21623b5417a804f00ae00e46c98fb71cb600ac02d8fbb1ac60e5c82b83590da61d54192811f1bba06e405d86ba80a30eac04a8ed51ac60f241e883c31dba3b8438082f720ae1b3c3a8836b0b0e07cc2c6404b82223eec0938d6322c60602020c9c9138a16fc4e6403d9f6e0b0a01dc03b2552014439c80410e4e20cc02e803d237e215a01ec0030e7220cc02f80612226012c01e8864808320cc02f8061008101463938833007601740308055036e000c025947310ad012e39c87271066017c02e8061222651cc432404190d2000c889888c807b017c030823f037a223443491130d9a3fa201dc83310460174030800310a208fc01e882905a600ec34a806a807b20cc0018851104608fc02e8061007a212c2d9806b05a220ba01ec8331046213402e9573260a21144238509190d00ee419800310a2208c01e883b0c921a2401d884b047e213402e80610f4e0b143a385ad0b6e1c9c4248845041206dc88d403d807a2104419884d00ba010423b8191103e05fc7dd8d34807b11cc426403b80ba01842d98f1a806330fc4534027a84605f4651401d85aa18c2007c6890495000e00e800302e6003c1588304801f000c0b9800f000605cc82c801d000605cc6f48051004e03cc13c80fb0afd009e00181731f9d000e00e866100060ad409380a51bd2014401380f304f2024c2bf8261216200f4043808501ca110a013c01d00060ad40288661024e02947dd804b1bd211c423b8fb7205e00ec0188083010e02140448d5509ce009c036816112d603e2052c0f5021102766778f30804f007415a84711bd208c416080510cc20c2c29881a9004e110a049c01d056a37a4028827901e618fc29e857e80970074001847100a2264c00e8003056a37a4025857500a226d423b895f019e23ec2db81bd06ba2612025c0030096007415a805112be11c433082a7049e0acc19e8ea5047e23ea025c051003a000c15a80a500960c2c04989df019229b2049c051003a000c15a866108ee11c4127804b06160a9c0498649014a257c0678de901a22a6404e80b681a30ad406482b506162ea411f824f16860b2ca9c95691d42081410182db1a9e0aac1a540b7847e3a9204ecae306862b22049c0d104d63a92025c01d000601444af847108ee033c4b4804b012602dc04e8a4318de0afc63d40b7992e326c15f8a4c813b2994202809d047e02dc1108cd0816f10149968add2ad22cf204eca67265a29c2049c051003a0ad46f4857f08e21794150404b96fe2e1c5068c8b04422e82001c0b704e2000a01bc95f04824f1a001c0b704d2476c080806d003a198405b804b02da03b422a94f101ee08d402080cf0d0a000c02881911ada00dc82c805900b600640438085124e57141188d5519b611fc0e3858912ca12dc9dc8093013903de07e80f70203476c00e80b70d0a14fa07ec01d016e012c07b91db00821a1401b811500b2016c00c80872b8a22a40f8828c81ef09c405bc04b01ee02da052c0a5003902de07e80b701f718fc8ed8fcf0a7902de00e8de901f611f405b8051003a198429a81bf038214c43218413082a3c247a884af2b5e09f207dc04b003a37a405b801d0cc214c4321882d0892568c944404b80960072007cfcf020d000e028801d0006003c07d82b117322e541278a05048206f47e78e4881f7007407b822f001e000c5ca8a93172e072c0008685008200bc036831b1d0d03de7e78100814b06cc6f4400f801e00742ba8b00801f003c07b800300a200741178b9915262e5c0e580010d0a39ac1208a04801f003c00e4003814a0074001800f8562097c00780b7a0b209e2007c01d05620c2c6f4825f0cc206fc298827703a1000e00e8003014a014433091db00b63f3c043808528ee110a001c01d014a24a41858041019e00bc05b801d24f217c4028833f0aea003c288868f1f46000c29d84032759))) (q (q (ReplayFast.packedGroup 6 0x4e3c478403d8e8e1edc01e400f801e266a01ec6f511e1009623b8473004900a67e7905900890096007899b11e224fc4cc889b037a03a2007c03d0076003c014810d17ba00940dd4029801e007c00a803d0076000c026802914b232f45c88aeb18710136127800300361a2452b8ad1171e06bc02682d326720b7c6794029927e0096012801b001e00f4127801f002a00a402f8f9123e61d2c3638b3b2aae30ca014c0150aea03641fc8c311d81003e01d800f00522fe402e8b90805300ec007802909120304ae24029807a003c03180250051018e0c5847323c900a601e800f049e007c001801b0052018c2398237191e564ca13802d01e254e45528cb080c705ec0678153011611a4497944a805315d490280d91d5609d4031400f807a005401d801b0d1200a45018b8f172200942d9805d127619240079121171a0f8406c8b8a80bb11dc7e78aae805300f4127801f0076000c00d8689005201a4115805d18ba33bc06082b680d3093c00f801b00d2020c52b8a3923e60cb490c8a528107000c00d808315a2316c9d5846908e61092041c23f00361a2405b915880d3007c02f801a8053006c00f802900bf0b4c7fd40298006006c344803b007a007c324805d00d2295c4ec802523e6536432c802914a632d42dd85750cc6017a034c01b0d1200f400f864926724e3c8ac8cb50e8e2b4439c802d0b7653fc0f195491669017652c8cb9197a456201ec03b009e268a01dc01f008600ec0098ace807700ec2ff803d013500ee02e803b013501360818a568077007c026803a80c7033c14c8314809b006c326801f009a2b3c5488055036e01f44ec404d804a006c32686790ff61d3ca19893e807b007c01d8053121a01540db801b007a24fc11f88f0807b3f6c3fd874f1fde50cca52403b80362e3c0d7825115a1004e13d80431286194c13d80430cf21fec3a7801300062304175401384f6010c0098003047e29aa009c06305a609ec00986530cf21f5c40787ef0ff61cb43a782eb04320efc1698587237a0544050803b1f22173a01dc7d30f5200f401d804d0501018e16986770a82094411a80630fae16ec2cb406384a209ec02181c6806f08a4abc401d9d8e00541978ec506b240bc7654015802a0254031846d003a00dc111895a806f007c00182df021e00dc04f4063812a02a400ac01f126e000c4b18015120a1964169806900c6020c4af82471f224a6c014874717fe16ec39c957903c655244944083812a088c04184710e8e225cab091bc802b24140018015112e05fc169806305da1d1478880690e8e417425f89530106257c9d992b90b7606444ae8519217a023405383770f1d023616982ed0e8a3c4495c85bb0e921cc43a380951a563c14073862119ce25647b184070aea4ac40e2938a81070254695804f08d244fc0414015920a0b4c0348063012a11dc15a80cf00f6257c123824f002901a6031809500d202744af804f011a25642d48aac813b16cc4e9406980c6025433182d30cb202740978a1f0aea00dc034805e813b0254027808d0929018e4ad801d813a025400e8063009e257c05a82430166093c00780b799de1a1467c40b5812a018c027895f003a000c51182d923e5018e04e89591a56018c474401d803a25644fd809d1a56018a00ec00316ca0254027895f003e2a2c00e8aec813b0274059c003003e2d945598a23047e4214588409d813a02cc00f89d2816702cc04e89e68167025405a804f016502d63498959016a254c28482d504b219540e5829505061cbc39987e70f8e10fc2a540b5812a11b423480ce816700744af40a7859e255a04ec0a712be027400f8a8b0cca47ca053c09d012a013c4ac80a701be007c33240a7803e2a2a04ec27b012a072c04e8959009e257c2e28313048200b43ee87150f7207749f293e7036e141c5af85390e821a14000409da4e216943da872d052a2bb204dc01f0025025600f80950026027404d40a586262a948cd409d812a007c02a81b7013a27ec5458653014a257c1d38f0b0b761fc4a7f872705c1029604a801f013a2a2c0018b6500e215cc5ae955115d9027604a8055036e000c00f809d12be01c42b9813d0ff61d3c47480a50cca01aa052d38f11d102760528fdb013a13f2052c055036e000c00f8a231566194c03e409d80aa06dc00f864d05a601f44e9409b803e062204aca210006007c60e8b63156208fc01687a70b761d1c39c8b0f031254e44e781e329fe3062049c0b526ba315203fc93b0e7a1f2421440179a8e005c03f8d4e8107033c3b94081800606f466c407591c6072c47b40718a26029c83e406d80060522035c9c112364f3c7f68f8c809f15e4027806b0af2545430d406b8af248fc31b80a70a6d018625e892880bf1444188856880bb007c021404f9e7e42cc29f403b80761b8a01ec03b0dc9007e02f82b1055e01740018fbb007a013c8528fcf00b2021c042801905c657140f8801f126623f44ba89cd12960b44682823f1aa1017e001803d00be3f3c008946d023e0a8a02fc0812209017602e811f23b501768ed805d0ce2199c339805f0b02160c449800505de11ea02fc2af001901763f5800328da00f2028c21d0a22070a027c0b30079012eabc89be8057076c75240258482091c501401b8006269200bcd471a620804724401599e20272006c00d024e005c0068111015e) (ReplayFast.packedGroup 6 0x195c2dd8f610f0a3c4434f8035806a01ca06ac07721f6144c2d1822d1eba14f2027c00508f5003e027800e818f01dcaa1402988d2007c23582b7005102060018081011901f603e80c681a702342d9808280fb01fc9aa893c808736ac2478dda8047035403e84b900fd003e03b8be1001e010c011951c81a3012c021401586b20052066c48709dd032e2438142801f129400740ad894e003a03bc377001d01be20f800e809f105c0074041a9020512018c01f01b9001e037800701e6013c020803100be11d407e801f00ba17cc033406f808200c423a95c4809f01042338030800f00c400380f2808300c403b8013000a01bc020804f014a007c034802d00b901de03b80a1015a06f4052407780de00c429280cb014e03ac1bb804f0b0a03341ea83f301a2470c03b801909fe127c31e8be081a30ddc292830f096a2d5c68b80f90a322f82066c3771f760e92065c06f01d60ddc01895430b0257ca056c04f00ce02940668068809f00c40758007800e0192020c03101d6001c2dd8257008100c6018804f014d00c601880d301a2033c19680ad0142104488781030d2a47fc033895501f20d8c7d582d100d1013e01880cf01a2034c081832d015a02842df81030d2a007c027806910220172018c0130206034406780d300ce007c034805d09be07ac2e8803101421ed4071819880f716b4052404f80060194018801f015202940348689047e01748fa87a7097e13cc3a3805f0ee619242358054806f16cc052402b87aa3e5c00f807b146e04243058611205e545479c801903ae00540278685018a11dc2388479000200ac4c8870f0396076c55c8ac506363a8a015c001006e1c3c1a1802a806f013c00185ff01de2b6c01b8c6d199e032c5ce40ef819e03bc51f8c79157a00bc0de95ad026d03be94a831b01dd01ee402807a8213545415a800c820f3ac4701848f1d6904161ec80148207000c032410185a64faa07fc2df1d41004e00989b68077004c01d408180260202020c013008103f600988a6804f004c01340fb802625d201ac013006900c6009803080f3004c03c40f9802626fa07bc013031d03d600995d681e7004c08640f180262282076c01317b503ae009848881d3004c48a40e7802607ba072c013045501be009806e81bf004caf740dd802622ea06dc01328a1036600993f881af004c9d340d580263252069c01326b1034600993448193004c64f40c780262b2a061c01315f502fe0098bb2817b004c55b40bb802628d205bc013185d02d60098b708167004c62940a9802626ba053c0131391029600988fc8143004c4e2409f80262a6a04ec01314ed026e0098a62812b004c507408d802629ea045c0131769020e0098ce480ff004c651407d8026332a03ac013190501ce0098b4c80e3004c593406b80262782034c0131295019e009893280cb004c4e640638026293a02fc01313290176009891880ab004c4c3405180263202026c01314ee29cc2df8a7a809710440074045817e003a021c49f001d00fe927800e806f32fc0278cc080430c5c00a401d848e4fb47c8401b800e003a009c01f0026015401f801b003a14d40e081bf02462faa00ec01b002601540df81c1013600fc001907d00e20cac02686790fe21fbc39c8f11003a25241278021047e09c47554021800629e44ef92b90b7653fc0f18eeb13e9007600a80130136006c038851316a641f401f832b00aa19dc00181c1037e013433c824f036e007403e90a1048e0adc23a83f9054a3b0200ec7f70d8e1fc43b5872720fa0c3ca59851316a6005408b80a5142227f4082811b00ca087c2568a09140a16ec007803702164e2a00dc01b0086004c02a809b0cee008400e85828043144c001911d02890076009809b007e01540e081bf006e0084021805d0006015c7d28149003900862c585550fe5006e00d805d0136004c001805302b2008400087fb0e9e011402587a700e9012e00d80130136014c02540458006246c009809b00a601740ac8001000a033c0218ff100ea16e448340438036004c02a81bf0382026c01f80031386013433c87f10fde1e1c3cc8f11008a014c0028063008600bc02f800f097a4a0448440458026026c01f80550382270c00d8003037e013433c87f10f0e011433c87fb0e9e176413582ea808b19dc04d80550006019c039800f00d248d200dc01300aa00fc04d80030cee011449d86790fe21e1c3cc801b00c607044e1893b037e000c033805100e601fc034c30f01d5019e28980dd0b0609240074063802600fc04d80550382270c0df867700a600140388893015a003c8cc80d7224a07dc1b18497090a11ec09980ff0836530c06a401b8006011400a8013127619e43fb86c70fe21c9c02e809b00ce014c0028bed02b2253400d800100c62daa033c055036e026c00a811700ce27f40528b6e80c73f6c3f88787062e10a431786331fb61fe43d887ef0e5a1fdc3e389451282072c9f2869b2069006e546801b13a1017e02a8d0f2211017615e8012809b4e2402883ac8097000c0098055036e01ac47f40438006004c02a81b700d6291a009c0430025011632686531539004e0018013152a2b847ed87fb0e9e276c460938e806f031c01b403d803e03b201dc5bb0b8a012a012c3db0029006e2dc8ff0801f00ec4d1802512f6003c00f8015003624fc48682d3007a)) (q (ReplayFast.packedGroup 5 0x72003c10301e2093c0728003000e003c00f8029002a02d405b80bd01664eaca1382d3005a0b1425b84c1014233cc01f82e500750056081801f014e0174012810100d1004e0098003006201040814013803e004c05285b70006003c0148027008a006c011868d000e005400986470ee601f43c984ea8037004c32380070006039c0228035014216a4285800f006200a400f8103004e069c00d87fc806b000c0078031008a00540148035006e3e1416e85811dd90116ae28475001d0056081801500d20b4403340158006019400a8041814a01a434480df000e004c3239338802b001c00180130082011c02580150142035c28581a6802b012c07480030026191c022808b0106090c9f582eb002a1d3c0408048808b003c0148689008a24f48ac80c8808b195c96480450ff9012e07480030026191c007802900c6023432b92c90ffa19f425b80350099011e05280410096028400180470026142c00381a68097000c02380070026013c052804b24e203e2025c0130b6e000c323800f0052550c025836300ee008c9988d271026189c2048f7900fd013e3d98003008e001c009864715460292025c3f1001e00a42ea95430a3202aca5c8fd500ee42547b780cd0a09011e00780290d121a3406b80c701ed01060018030806f02ac014804b00ee02e401ac07701a1006e04d84bf00c5003e007801b000e00dc02880bf0c9203d400180790d1200d479840378082001c007804f1276000c03a824700e200dc0238fe90b7618845668747012e53fa027c007001e1924034800300a9010600180a100a6022c0278649001e16fc00380c32af6010202ac065008e019a029c00f009e02843458649000e00c4a6c404f8036028403a80ed006f24ec003800f00e20364123808f008d006e02a8103001e00dc34480070c921a5c39f87730e5e006c020c01f013d00de32480a50d12001c3b987470e32019a00dc27b01b6030c04a92eb139e552407c95cf0141003e00785b90149003e07d800f002616dc052400f806e0014001801b003e0104029800f01f201a403280a500ba08fc9d5908500c1003e289800e806f00dc053401b8036010603d80a0803700dc34a8513009e0144064840508f6006c039853d0006034c26080930b7649dc409879909220d8c0204093806e013c02880c908f6006c00180d30982144c34a859d06c6024c01b804f00a2032423d801b0006034c26086570f3e20647bc8037006901ce01b804f00a2032423d801b0d2a0c3c7b087850f2e01cc1b192cb00f101ce34a8037009e032418780511ec21e14788847b003643ec2dd927700f1006e34a801b00ee035406990fb061e) (q (ReplayFast.packedGroup 4 0x7c00182df2b8a07c40a48d49111e23ac476800900423892000c01f00060b7c0008fcf00b2016c8528019010e074c0a480e080033eec00f800305be00047db8057003200e413c8007216a024484a81d303e2038400b88be800f00140008fb700ae00e413c928508ee11e4858863f0a7a3eec1d481110016001c00f800305be00cc6ac8e051ca6387c6c680a3020a3efc0de896c800f033c0178929033e250447986490d1e4ce2000c00508e200140578099010a021c00680030d02049c23c88c5000e003c13c80110002032c09f806f20b63222000c005000611e4462801f018a02bc04c811105be0002007c00508f2007c062811100060b7c32090b503da0006005800f04fe1c441dd80011c0a387c6e881c90d69003e00f800305be242c48791bb1235002e00f806c800f001400188c5003e031434080b1015e3eec044808505be002c7a68e9306aa41941a782c10c8242d42bb82f3015a003c0a48006801f007c00182df04fe375c77f848f1a4200043af80431ade07346fa4007820e240c1238916800b000c0328013000e0014054800f0052005425f805e802b000c01880a50006003c014801f004e3de440d874f271e01a2003c003001e004c00f80e5049e001c06082b7006203fa003c01f01e2040c00380950176027403582d3004a) (ReplayFast.packedGroup 1 0xa000c000802b2a2a11e49184003800a0ad402c805b010e006401e8029214a476c9218fcf1f76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29459 : (runProg 6 (evenMask 217) (s29459,get4 s29459 0) p29459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h52 h64 h68 h84 h90 h94 h100 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s29459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,(R (R Z5238 u86 86) u96 96),Z1082,Z1082⟩,⟨(R Z2082 u100 100),(R Z5691 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2888,Z7332,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),Z4552,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1362 u28 28),(R Z5423 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5786,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u108 Z3105 108),Z7600,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z525,(R (R (R Z4952 u14 14) u78 78) u93 93),Z525,Z525⟩,⟨(R u65 Z1695 65),(R (R Z5523 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2487 108),Z6884,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3445⟩,⟨⟨(R Z779 u14 14),(R (R Z5016 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1921,(R Z5615 u96 96),Z1921,Z1921⟩,⟨(R (R Z2716 u84 84) u100 100),Z7117,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4053 u14 14) u78 78) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),(R (R Z5256 u86 86) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z5711,Z2131,Z2131⟩,⟨(R u57 Z2937 57),(R Z7448 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4746 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,(R Z5444 u100 100),Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),Z5815,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R Z3234 u64 64),(R Z7688 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4968 u14 14) u78 78) u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1732,(R Z5544 u93 93),Z1732,Z1732⟩,⟨(R u121 Z2551 121),Z6901,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3524⟩,⟨⟨(R u1 Z828 1),(R (R Z5033 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1957,(R Z5640 u96 96),Z1957,Z1957⟩,⟨(R (R Z2769 u118 118) u125 125),Z7153,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4095 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1195 20),(R Z5273 u86 86),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2207,Z5738,Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z7503,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4840 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1469 u30 30),Z5472,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2413,Z5844,Z2413,Z2413⟩,⟨Z3327,(R Z7725 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4984 u14 14) u78 78) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1765,(R Z5576 u93 93),Z1765,Z1765⟩,⟨Z2613,Z6962,Z2613,Z2613⟩,Z3610⟩,⟨⟨(R u90 Z910 90),(R (R Z5050 u14 14) u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2007 71),(R Z5658 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2828,Z7227,Z2828,Z2828⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5295 u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2233,Z5768,Z2233,Z2233⟩,⟨(R u121 Z3045 121),Z7532,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u90 Z480 90),Z4901,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5498,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2444,Z5869,Z2444,Z2444⟩,⟨Z3386,(R (R Z7761 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5000 u14 14) u78 78) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R Z5595 u96 96) u100 100),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2655,(R Z6996 u28 28),Z2655,Z2655⟩,Z3649⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R Z5220 u86 86),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z2047,(R Z5674 u100 100),Z2047,Z2047⟩,⟨Z2859,Z7258,Z2859,Z2859⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1097 u30 30),(R (R Z5242 u86 86) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5695 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7360 u28 28) u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4592,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1366 u28 28),(R Z5429 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2302,Z5792,Z2302,Z2302⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7616 u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z541 u67 67),(R (R Z4956 u14 14) u78 78),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u65 Z1703 65),(R (R Z5527 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3470⟩,⟨⟨Z791,(R (R Z5020 u14 14) u78 78),Z791,Z791⟩,⟨Z1925,(R Z5623 u96 96),Z1925,Z1925⟩,⟨Z2723,Z7123,Z2723,Z2723⟩,Z3710⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4063 u14 14) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1167 71),(R Z5260 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u44 44),Z5715,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2941 57),Z7456,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4750 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R Z5448 u100 100),Z1391,Z1391⟩,⟨(R u62 Z2351 62),Z5820,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7692 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4972 u14 14) u78 78) u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1744,(R Z5550 u93 93),Z1744,Z1744⟩,⟨(R Z2582 u52 52),Z6911,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3531⟩,⟨⟨(R u65 Z847 65),(R (R Z5037 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5644 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2777 62),Z7175,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4107 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1201 20),(R Z5277 u86 86),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u108 Z2216 108),Z5742,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7512 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4846 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z5478,Z1553,Z1553⟩,⟨Z2426,Z5851,Z2426,Z2426⟩,⟨Z3337,(R Z7735 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z705,(R (R (R Z4988 u14 14) u78 78) u96 96),Z705,Z705⟩,⟨Z1788,(R Z5582 u93 93),Z1788,Z1788⟩,⟨(R Z2635 u52 52),Z6973,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3616⟩,⟨⟨(R u20 Z922 20),(R (R Z5054 u14 14) u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2016 71),(R Z5662 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2837,Z7240,Z2837,Z2837⟩,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5301 u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2271 108),Z5772,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3055 121),(R Z7578 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z493,(R (R (R (R Z4925 u14 14) u78 78) u86 86) u100 100),Z493,Z493⟩,⟨(R (R Z1627 u28 28) u30 30),Z5506,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2450,(R Z6341 u52 52),Z2450,Z2450⟩,⟨Z3413,(R Z7774 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5004 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R Z5600 u96 96),Z1893,Z1893⟩,⟨Z2661,Z7017,Z2661,Z2661⟩,Z3658⟩,⟨⟨Z1038,(R (R Z5224 u86 86) u93 93),Z1038,Z1038⟩,⟨Z2054,(R Z5678 u100 100),Z2054,Z2054⟩,⟨Z2864,Z7267,Z2864,Z2864⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,(R (R Z5246 u86 86) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5699 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2923,(R Z7421 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4736 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z5435 u96 96),Z1372,Z1372⟩,⟨Z2316,Z5797,Z2316,Z2316⟩,⟨(R u62 Z3182 62),Z7638,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z546,(R (R Z4960 u14 14) u78 78),Z546,Z546⟩,⟨Z1715,(R (R Z5531 u93 93) u100 100),Z1715,Z1715⟩,⟨(R u121 Z2535 121),Z6892,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3503⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5024 u14 14) u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1930,(R Z5630 u96 96),Z1930,Z1930⟩,⟨Z2741,(R Z7132 u28 28),Z2741,Z2741⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4069 u14 14) u78 78) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),(R Z5264 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u44 44),Z5725,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2946 57),(R Z7466 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4801 u100 100),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u90 Z1424 90),(R Z5452 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2362 62),Z5828,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3263 u125 125),Z7699,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R (R Z4976 u14 14) u78 78) u93 93),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1757,(R Z5560 u93 93),Z1757,Z1757⟩,⟨Z2590,Z6923,Z2590,Z2590⟩,Z3575⟩,⟨⟨(R u65 Z854 65),(R (R Z5041 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z5648 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2786 62),Z7189,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4119 u14 14) u78 78),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5285 u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u108 Z2221 108),Z5749,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z3021 57),(R Z7520 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4859,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,Z5485,Z1557,Z1557⟩,⟨Z2431,Z5857,Z2431,Z2431⟩,⟨Z3373,(R Z7742 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5587 u96 96) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2643,Z6983,Z2643,Z2643⟩,Z3620⟩,⟨⟨Z958,(R (R Z5209 u86 86) u96 96),Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z5666 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2850,(R Z7248 u28 28),Z2850,Z2850⟩,Z3806⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4476 u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5307 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2278 108),Z5777,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u121 Z3059 121),(R Z7590 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z500,(R (R (R Z4929 u14 14) u78 78) u86 86),Z500,Z500⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5511 u93 93) u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6495 u28 28),Z2454,Z2454⟩,⟨Z3424,Z7795,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5008 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1900,(R Z5606 u96 96),Z1900,Z1900⟩,⟨Z2665,Z7074,Z2665,Z2665⟩,Z3670⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R (R Z5229 u86 86) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2070,(R Z5682 u100 100),Z2070,Z2070⟩,⟨Z2869,Z7286,Z2869,Z2869⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),(R (R Z5252 u86 86) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5703 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7436,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4741 u14 14) u78 78),Z334,Z334⟩,⟨Z1378,(R Z5440 u96 96),Z1378,Z1378⟩,⟨Z2332,Z5810,Z2332,Z2332⟩,⟨Z3211,(R (R Z7650 u28 28) u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4964 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1724,(R Z5540 u93 93),Z1724,Z1724⟩,⟨(R u121 Z2544 121),Z6896,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3515⟩,⟨⟨Z811,(R (R Z5029 u14 14) u78 78),Z811,Z811⟩,⟨Z1942,(R Z5635 u96 96),Z1942,Z1942⟩,⟨Z2758,Z7140,Z2758,Z2758⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4080 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1184,(R Z5269 u86 86),Z1184,Z1184⟩,⟨(R u108 Z2177 108),Z5730,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z2956 121),Z7480,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4824 u93 93),Z387,Z387⟩,⟨Z1458,Z5464,Z1458,Z1458⟩,⟨Z2402,Z5835,Z2402,Z2402⟩,⟨Z3320,(R Z7710 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4980 u14 14) u78 78) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1761 u100 100),(R Z5565 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6949 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3591⟩,⟨⟨(R u20 Z868 20),(R (R Z5046 u14 14) u78 78),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1993 7),(R Z5654 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),(R Z7205 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3778⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R Z4204 u86 86) u96 96),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨(R u57 Z1248 57),(R Z5290 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2225 108),Z5760,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z3031 57),(R Z7526 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4870,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1597,Z5489,Z1597,Z1597⟩,⟨Z2439,Z5862,Z2439,Z2439⟩,⟨Z3380,(R (R Z7752 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4996 u14 14) u78 78) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R (R Z5591 u96 96) u100 100),Z1819,Z1819⟩,⟨Z2647,(R Z6992 u28 28),Z2647,Z2647⟩,Z3642⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5214 u86 86),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2041,(R Z5670 u100 100),Z2041,Z2041⟩,⟨Z2854,(R Z7252 u28 28),Z2854,Z2854⟩,Z3826⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z4512 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5311 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2287 108),Z5782,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z518,(R (R (R Z4933 u14 14) u78 78) u86 86),Z518,Z518⟩,⟨(R u1 Z1672 1),(R (R Z5518 u93 93) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6525 u52 52),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3430,(R Z7810 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z765,(R (R Z5012 u14 14) u78 78),Z765,Z765⟩,⟨Z1911,(R Z5610 u96 96),Z1911,Z1911⟩,⟨Z2703,(R Z7097 u28 28),Z2703,Z2703⟩,Z3689⟩,⟨⟨(R Z1075 u93 93),(R (R Z5234 u86 86) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2077 u100 100),(R Z5686 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2875,Z7299,Z2875,Z2875⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1083,(R (R Z5239 u86 86) u96 96),Z1083,Z1083⟩,⟨Z2083,(R Z5692 u100 100),Z2083,Z2083⟩,⟨(R (R Z2899 u52 52) u64 64),Z7344,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4561,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5424 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5788,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3107 108),Z7602,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z529,(R (R (R Z4953 u14 14) u78 78) u96 96),Z529,Z529⟩,⟨(R u65 Z1698 65),(R (R Z5524 u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2498 108),Z6885,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3446⟩,⟨⟨(R Z780 u14 14),(R (R Z5017 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1922,(R Z5616 u96 96),Z1922,Z1922⟩,⟨(R (R Z2717 u84 84) u100 100),Z7119,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4055 u14 14) u78 78) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),(R (R Z5257 u86 86) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨(R u57 Z2938 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4747 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,(R Z5445 u100 100),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),Z5816,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3254,(R Z7689 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u108 Z585 108),(R (R (R Z4969 u14 14) u78 78) u93 93),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1734,(R Z5546 u93 93),Z1734,Z1734⟩,⟨Z2556,Z6906,Z2556,Z2556⟩,Z3525⟩,⟨⟨(R u65 Z840 65),(R (R Z5034 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5641 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7157,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4096 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,(R Z5274 u86 86),Z1197,Z1197⟩,⟨(R Z2210 u44 44),Z5739,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7504,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4841 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),Z5474,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2414,Z5846,Z2414,Z2414⟩,⟨Z3328,Z7726,Z3328,Z3328⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4985 u14 14) u78 78) u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1773,(R Z5578 u93 93),Z1773,Z1773⟩,⟨Z2630,Z6965,Z2630,Z2630⟩,Z3613⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5051 u14 14) u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2010 71),(R Z5659 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2829,Z7237,Z2829,Z2829⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4244 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5296 u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2234,Z5769,Z2234,Z2234⟩,⟨(R u121 Z3046 121),Z7534,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z482 90),(R (R (R Z4922 u14 14) u78 78) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5500,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2446,Z5871,Z2446,Z2446⟩,⟨Z3388,(R Z7762 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R (R Z5596 u96 96) u100 100),Z1871,Z1871⟩,⟨Z2657,(R (R Z6999 u28 28) u52 52),Z2657,Z2657⟩,Z3651⟩,⟨⟨Z1023,(R Z5221 u86 86),Z1023,Z1023⟩,⟨Z2050,(R Z5675 u100 100),Z2050,Z2050⟩,⟨Z2860,Z7260,Z2860,Z2860⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1098 u30 30),(R (R Z5243 u86 86) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5696 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2910,(R Z7375 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z324 71),Z4648,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,(R (R Z5431 u96 96) u100 100),Z1368,Z1368⟩,⟨Z2304,Z5793,Z2304,Z2304⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4957 u14 14) u78 78),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u65 Z1704 65),(R (R Z5528 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6889,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3471⟩,⟨⟨Z802,(R (R Z5021 u14 14) u78 78),Z802,Z802⟩,⟨Z1926,(R Z5625 u96 96),Z1926,Z1926⟩,⟨Z2726,Z7127,Z2726,Z2726⟩,Z3712⟩⟩,⟨⟨⟨Z35,(R (R Z4064 u14 14) u78 78),Z35,Z35⟩,⟨(R u71 Z1169 71),(R Z5261 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u44 44),Z5719,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2942 57),Z7458,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4778 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R Z5449 u100 100),Z1392,Z1392⟩,⟨(R u62 Z2354 62),Z5821,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7695 u28 28) u52 52),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4973 u14 14) u78 78) u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1746,(R Z5551 u93 93),Z1746,Z1746⟩,⟨Z2585,Z6912,Z2585,Z2585⟩,Z3534⟩,⟨⟨(R u65 Z849 65),(R (R Z5038 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5645 u96 96),Z1977,Z1977⟩,⟨(R u62 Z2780 62),(R Z7178 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4111 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1202,(R Z5279 u86 86),Z1202,Z1202⟩,⟨(R u108 Z2217 108),Z5744,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,Z7513,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4848 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,Z5479,Z1554,Z1554⟩,⟨Z2428,Z5852,Z2428,Z2428⟩,⟨Z3339,(R Z7736 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R Z5583 u93 93),Z1790,Z1790⟩,⟨(R Z2637 u52 52),(R Z6980 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3617⟩,⟨⟨(R u20 Z926 20),(R (R Z5055 u14 14) u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2018 71),(R Z5663 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2839,Z7243,Z2839,Z2839⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 Z1316 90),(R Z5302 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2272 108),Z5773,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3056 121),(R Z7586 u52 52),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z496,(R (R (R Z4926 u14 14) u78 78) u86 86),Z496,Z496⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5508,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6367,Z2451,Z2451⟩,⟨Z3415,Z7779,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5005 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,(R Z5603 u96 96),Z1894,Z1894⟩,⟨Z2662,Z7021,Z2662,Z2662⟩,Z3661⟩,⟨⟨Z1041,(R (R Z5225 u86 86) u93 93),Z1041,Z1041⟩,⟨Z2055,(R Z5679 u100 100),Z2055,Z2055⟩,⟨Z2865,(R Z7270 u52 52),Z2865,Z2865⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R (R Z5247 u86 86) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z5700 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7423,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4737 u14 14) u78 78) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z5436 u96 96),Z1373,Z1373⟩,⟨Z2318,Z5799,Z2318,Z2318⟩,⟨(R u62 Z3189 62),(R Z7641 u52 52),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z547,(R (R Z4961 u14 14) u78 78),Z547,Z547⟩,⟨Z1718,(R Z5534 u93 93),Z1718,Z1718⟩,⟨(R u121 Z2538 121),Z6893,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3505⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5026 u14 14) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1931,(R Z5631 u96 96),Z1931,Z1931⟩,⟨Z2743,(R (R Z7135 u28 28) u52 52),Z2743,Z2743⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4071 u14 14) u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1175 71),(R Z5265 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2164 108),Z5727,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2947 57),Z7469,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4811,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1430,(R Z5453 u100 100),Z1430,Z1430⟩,⟨(R u62 Z2365 62),Z5831,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3317,Z7700,Z3317,Z3317⟩⟩,⟨⟨Z599,(R (R (R Z4977 u14 14) u78 78) u93 93),Z599,Z599⟩,⟨Z1758,(R Z5562 u93 93),Z1758,Z1758⟩,⟨Z2596,Z6935,Z2596,Z2596⟩,Z3577⟩,⟨⟨(R u65 Z856 65),(R (R Z5043 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z5650 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2787 62),Z7193,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3763⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R Z4120 u14 14) u78 78),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5287 u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2222 108),Z5750,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3022 57),(R Z7522 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z5486,Z1560,Z1560⟩,⟨Z2433,Z5858,Z2433,Z2433⟩,⟨Z3375,(R Z7743 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4993 u14 14) u78 78) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5588 u96 96) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2644,Z6984,Z2644,Z2644⟩,Z3632⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5210 u86 86) u100 100),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),(R Z5667 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2851,(R Z7249 u28 28),Z2851,Z2851⟩,Z3823⟩⟩,⟨⟨⟨Z270,(R Z4477 u100 100),Z270,Z270⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5308 u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2280 108),Z5779,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u121 Z3060 121),(R Z7591 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z503,(R (R (R Z4930 u14 14) u78 78) u86 86),Z503,Z503⟩,⟨Z1659,(R (R Z5513 u93 93) u96 96),Z1659,Z1659⟩,⟨Z2458,Z6497,Z2458,Z2458⟩,⟨Z3425,(R Z7801 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z754,(R (R Z5009 u14 14) u78 78),Z754,Z754⟩,⟨Z1902,(R Z5607 u96 96),Z1902,Z1902⟩,⟨Z2693,Z7075,Z2693,Z2693⟩,Z3672⟩,⟨⟨(R Z1072 u86 86),(R (R Z5231 u86 86) u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2071,(R Z5683 u100 100),Z2071,Z2071⟩,⟨Z2872,Z7294,Z2872,Z2872⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R (R Z5253 u86 86) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z5705 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7442 u52 52),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4743 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R Z5441 u96 96),Z1379,Z1379⟩,⟨Z2334,Z5811,Z2334,Z2334⟩,⟨Z3231,(R Z7665 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4965 u14 14) u78 78),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1726,(R Z5541 u93 93),Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6898,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3517⟩,⟨⟨(R u1 Z814 1),(R (R Z5030 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,(R Z5636 u96 96),Z1945,Z1945⟩,⟨Z2761,(R Z7143 u52 52),Z2761,Z2761⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4083 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z1189 20),(R Z5270 u86 86),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5732,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2957 121),Z7482,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4826 u96 96) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,Z5466,Z1459,Z1459⟩,⟨Z2403,Z5836,Z2403,Z2403⟩,⟨Z3321,Z7711,Z3321,Z3321⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4981 u14 14) u78 78) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1762 u100 100),(R Z5573 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2610 u122 122),Z6950,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3594⟩,⟨⟨(R u20 Z876 20),(R (R Z5047 u14 14) u78 78),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u7 Z1995 7),(R Z5655 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7206,Z2825,Z2825⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R Z4212 u86 86),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨(R u57 Z1250 57),(R Z5291 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2226,Z5765,Z2226,Z2226⟩,⟨(R u57 Z3032 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4872,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1598,Z5494,Z1598,Z1598⟩,⟨Z2440,Z5864,Z2440,Z2440⟩,⟨Z3382,(R Z7754 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4997 u14 14) u78 78) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5592 u96 96) u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2649,(R Z6993 u28 28),Z2649,Z2649⟩,Z3644⟩,⟨⟨(R u20 Z971 20),(R Z5216 u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2042,(R Z5671 u100 100),Z2042,Z2042⟩,⟨Z2855,(R Z7254 u28 28),Z2855,Z2855⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),Z4532,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1341,(R Z5312 u86 86),Z1341,Z1341⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5783,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7596 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4934 u14 14) u78 78) u86 86),Z519,Z519⟩,⟨(R u65 Z1689 65),(R (R Z5519 u93 93) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6549 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3437,(R Z7815 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z768,(R (R Z5013 u14 14) u78 78),Z768,Z768⟩,⟨Z1914,(R Z5612 u96 96),Z1914,Z1914⟩,⟨(R Z2713 u100 100),Z7098,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3690⟩,⟨⟨Z1077,(R (R (R Z5235 u86 86) u96 96) u100 100),Z1077,Z1077⟩,⟨(R Z2078 u100 100),(R Z5687 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2876,Z7300,Z2876,Z2876⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1086,(R (R Z5240 u86 86) u96 96),Z1086,Z1086⟩,⟨(R u57 Z2086 57),(R Z5693 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7353 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4563,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z5425 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5790,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u108 Z3117 108),(R Z7603 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z535,(R (R (R Z4954 u14 14) u78 78) u100 100),Z535,Z535⟩,⟨(R u65 Z1700 65),(R (R Z5525 u93 93) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6886,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3447⟩,⟨⟨(R Z782 u14 14),(R (R Z5018 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1923,(R Z5617 u96 96),Z1923,Z1923⟩,⟨(R (R Z2718 u84 84) u100 100),Z7120,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4056 u14 14) u78 78) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),(R Z5258 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,Z5713,Z2141,Z2141⟩,⟨(R u57 Z2939 57),Z7453,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4748 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z5446 u100 100),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),Z5818,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3255,(R Z7690 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4970 u14 14) u78 78) u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1735,(R Z5547 u93 93),Z1735,Z1735⟩,⟨Z2560,Z6908,Z2560,Z2560⟩,Z3527⟩,⟨⟨(R u65 Z843 65),(R (R Z5035 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5642 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z7166,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4099 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1199 20),(R Z5275 u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2212 u44 44),Z5740,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7507,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4843 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),Z5475,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2423,Z5847,Z2423,Z2423⟩,⟨Z3333,(R Z7733 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4986 u14 14) u78 78) u96 96),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1782,(R Z5579 u93 93),Z1782,Z1782⟩,⟨Z2632,Z6971,Z2632,Z2632⟩,Z3614⟩,⟨⟨Z917,(R (R Z5052 u14 14) u78 78),Z917,Z917⟩,⟨(R u71 Z2012 71),(R Z5660 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,(R Z7238 u28 28),Z2830,Z2830⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4251 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5299 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,Z5770,Z2241,Z2241⟩,⟨(R u121 Z3047 121),(R Z7537 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R (R Z4923 u14 14) u78 78) u86 86) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1605 u93 93),Z5502,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2448,Z5872,Z2448,Z2448⟩,⟨Z3390,(R (R Z7766 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5002 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1873,(R (R Z5597 u96 96) u100 100),Z1873,Z1873⟩,⟨Z2659,(R Z7007 u52 52),Z2659,Z2659⟩,Z3653⟩,⟨⟨Z1025,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1025,Z1025⟩,⟨Z2052,(R Z5676 u100 100),Z2052,Z2052⟩,⟨Z2862,(R Z7263 u52 52),Z2862,Z2862⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1100 u30 30),(R (R Z5244 u86 86) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2105,(R Z5697 u100 100),Z2105,Z2105⟩,⟨Z2911,(R Z7409 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z325 71),Z4691,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5432 u96 96),Z1369,Z1369⟩,⟨Z2306,Z5794,Z2306,Z2306⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7634,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4958 u14 14) u78 78),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1706,(R (R Z5529 u93 93) u100 100),Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z6890,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3472⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5022 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1928,(R Z5627 u96 96),Z1928,Z1928⟩,⟨Z2735,(R Z7128 u28 28),Z2735,Z2735⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4065 u14 14) u78 78) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R Z5262 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2160 u44 44),Z5722,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2943 57),(R Z7459 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4781 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R Z5450 u100 100),Z1393,Z1393⟩,⟨(R u62 Z2356 62),Z5822,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7697,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R (R (R Z4974 u14 14) u78 78) u93 93),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1755,(R Z5557 u93 93),Z1755,Z1755⟩,⟨(R Z2586 u52 52),Z6916,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3572⟩,⟨⟨(R u65 Z851 65),(R (R Z5039 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z5646 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2781 62),Z7179,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4115 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5282 u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2219 108),Z5747,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u57 Z3019 57),Z7514,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4850,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1555,Z5480,Z1555,Z1555⟩,⟨Z2429,Z5855,Z2429,Z2429⟩,⟨Z3341,(R Z7738 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4990 u14 14) u78 78) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,(R Z5584 u93 93),Z1805,Z1805⟩,⟨Z2640,Z6981,Z2640,Z2640⟩,Z3618⟩,⟨⟨Z928,(R (R Z5056 u14 14) u78 78),Z928,Z928⟩,⟨(R u71 Z2019 71),(R Z5664 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2840,(R Z7246 u52 52),Z2840,Z2840⟩,Z3803⟩⟩,⟨⟨⟨Z247,(R Z4473 u100 100),Z247,Z247⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5304 u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2274 108),Z5774,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3057 121),(R Z7588 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z497,(R (R (R Z4927 u14 14) u78 78) u86 86),Z497,Z497⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5509 u93 93) u96 96) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2452,Z6405,Z2452,Z2452⟩,⟨Z3417,(R Z7780 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5006 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1898,(R Z5604 u96 96),Z1898,Z1898⟩,⟨Z2663,Z7030,Z2663,Z2663⟩,Z3663⟩,⟨⟨Z1044,(R (R Z5227 u86 86) u93 93),Z1044,Z1044⟩,⟨Z2058,(R Z5680 u100 100),Z2058,Z2058⟩,⟨Z2866,Z7271,Z2866,Z2866⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R (R Z5248 u86 86) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5701 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7433,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R Z5437 u96 96),Z1375,Z1375⟩,⟨Z2319,Z5800,Z2319,Z2319⟩,⟨(R u62 Z3191 62),(R Z7646 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R Z4962 u14 14) u78 78),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1720,(R Z5536 u93 93),Z1720,Z1720⟩,⟨(R u121 Z2541 121),Z6894,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3510⟩,⟨⟨(R Z809 u96 96),(R (R Z5027 u14 14) u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1933,(R Z5632 u96 96),Z1933,Z1933⟩,⟨Z2744,Z7137,Z2744,Z2744⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4073 u14 14) u78 78) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R Z5266 u86 86),Z1182,Z1182⟩,⟨(R u108 Z2166 108),Z5728,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2948 57),Z7471,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4814 u93 93) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1436 90),Z5459,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2370 u14 14),Z5832,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3318,Z7702,Z3318,Z3318⟩⟩,⟨⟨Z615,(R (R (R Z4978 u14 14) u78 78) u93 93),Z615,Z615⟩,⟨(R Z1759 u100 100),(R Z5563 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2602,(R Z6936 u28 28),Z2602,Z2602⟩,Z3579⟩,⟨⟨Z859,(R (R Z5044 u14 14) u78 78),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z5652 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),(R Z7200 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3775⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R Z4197 u86 86) u93 93),(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5288 u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2223 108),Z5758,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z3029 57),(R Z7523 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4866,Z436,Z436⟩,⟨Z1566,Z5487,Z1566,Z1566⟩,⟨Z2435,Z5859,Z2435,Z2435⟩,⟨Z3376,(R (R Z7746 u28 28) u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5589 u96 96) u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2645,(R Z6990 u52 52),Z2645,Z2645⟩,Z3635⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5211 u86 86),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2030,(R Z5668 u100 100),Z2030,Z2030⟩,⟨Z2852,(R Z7250 u28 28),Z2852,Z2852⟩,Z3824⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z4492 u100 100),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u90 Z1328 90),(R Z5309 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2281 108),Z5780,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3069,(R Z7592 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z514,(R (R (R Z4931 u14 14) u78 78) u86 86),Z514,Z514⟩,⟨(R u1 Z1663 1),(R (R Z5515 u93 93) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6513,Z2463,Z2463⟩,⟨Z3427,Z7802,Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R Z5010 u14 14) u78 78),Z758,Z758⟩,⟨Z1903,(R Z5608 u96 96),Z1903,Z1903⟩,⟨Z2694,Z7077,Z2694,Z2694⟩,Z3675⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R (R Z5232 u86 86) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2072,(R Z5684 u100 100),Z2072,Z2072⟩,⟨Z2873,(R Z7297 u28 28),Z2873,Z2873⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3973 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),(R (R Z5254 u86 86) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z5707 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2933 57),Z7443,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4744 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,(R Z5442 u96 96),Z1381,Z1381⟩,⟨Z2336,Z5812,Z2336,Z2336⟩,⟨(R Z3232 u64 64),Z7668,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4966 u14 14) u78 78) u93 93) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1729,(R Z5542 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z6899 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3519⟩,⟨⟨(R u1 Z817 1),(R (R Z5031 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1951,(R Z5638 u96 96),Z1951,Z1951⟩,⟨(R (R Z2766 u118 118) u125 125),Z7145,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4084 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1191,(R Z5271 u86 86),Z1191,Z1191⟩,⟨Z2189,Z5733,Z2189,Z2189⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4836 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z5468,Z1461,Z1461⟩,⟨Z2404,Z5837,Z2404,Z2404⟩,⟨Z3322,Z7713,Z3322,Z3322⟩⟩,⟨⟨Z638,(R (R (R Z4982 u14 14) u78 78) u96 96),Z638,Z638⟩,⟨Z1763,(R Z5574 u93 93),Z1763,Z1763⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6957 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3595⟩,⟨⟨(R u20 Z877 20),(R (R Z5048 u14 14) u78 78),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1996 7),(R Z5656 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,(R Z7217 u28 28),Z2826,Z2826⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4232 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5292 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2230,Z5766,Z2230,Z2230⟩,⟨(R u57 Z3033 57),(R Z7530 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z469 90),Z4891,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5496,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2441,Z5866,Z2441,Z2441⟩,⟨Z3384,(R (R Z7757 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R Z5593 u96 96) u100 100),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨Z2651,(R Z6994 u28 28),Z2651,Z2651⟩,Z3645⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5217 u86 86),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2044,(R Z5672 u100 100),Z2044,Z2044⟩,⟨Z2856,(R (R Z7255 u28 28) u52 52),Z2856,Z2856⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z4540,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1355,(R (R Z5419 u93 93) u100 100),Z1355,Z1355⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5784,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7597,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z522,(R (R (R Z4935 u14 14) u78 78) u86 86),Z522,Z522⟩,⟨(R u65 Z1692 65),(R (R Z5521 u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6551 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3441,(R Z7817 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z775,(R (R Z5014 u14 14) u78 78),Z775,Z775⟩,⟨Z1919,(R Z5613 u96 96),Z1919,Z1919⟩,⟨(R Z2714 u84 84),Z7107,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3691⟩,⟨⟨Z1079,(R (R Z5236 u86 86) u96 96),Z1079,Z1079⟩,⟨(R Z2079 u100 100),(R Z5688 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2877,Z7302,Z2877,Z2877⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1088,(R (R Z5241 u86 86) u96 96),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z5694 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2902 u64 64),(R Z7357 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4564,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R Z5426 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z5791,Z2295,Z2295⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7610 u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4955 u14 14) u78 78),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u65 Z1701 65),(R (R Z5526 u93 93) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,Z3469⟩,⟨⟨Z783,(R (R Z5019 u14 14) u78 78),Z783,Z783⟩,⟨Z1924,(R Z5622 u96 96),Z1924,Z1924⟩,⟨Z2719,Z7121,Z2719,Z2719⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4061 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R Z5259 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2154,Z5714,Z2154,Z2154⟩,⟨(R u57 Z2940 57),Z7454,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4749 u14 14) u78 78),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1390,(R Z5447 u100 100),Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z5819,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3257,(R Z7691 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R (R (R Z4971 u14 14) u78 78) u93 93),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1743,(R Z5549 u93 93),Z1743,Z1743⟩,⟨(R Z2581 u52 52),Z6909,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3528⟩,⟨⟨(R u65 Z845 65),(R (R Z5036 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5643 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2774 62),Z7173,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4103 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1200 20),(R Z5276 u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2213 u44 44),Z5741,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7510 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4844 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),Z5476,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,Z5850,Z2425,Z2425⟩,⟨Z3335,(R Z7734 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4987 u14 14) u78 78) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1787,(R Z5581 u93 93),Z1787,Z1787⟩,⟨(R Z2634 u52 52),(R Z6972 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3615⟩,⟨⟨(R u20 Z919 20),(R (R Z5053 u14 14) u78 78),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2013 71),(R Z5661 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2836,Z7239,Z2836,Z2836⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4376 u93 93) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5300 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2269 108),Z5771,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3048 121),(R Z7568 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R (R Z4924 u14 14) u78 78) u86 86) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1614,Z5503,Z1614,Z1614⟩,⟨Z2449,Z6313,Z2449,Z2449⟩,⟨Z3412,(R (R Z7768 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5003 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,(R Z5598 u96 96),Z1879,Z1879⟩,⟨Z2660,(R Z7014 u52 52),Z2660,Z2660⟩,Z3656⟩,⟨⟨Z1032,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1032,Z1032⟩,⟨Z2053,(R Z5677 u100 100),Z2053,Z2053⟩,⟨Z2863,Z7266,Z2863,Z2863⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u30 30),(R (R Z5245 u86 86) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2112 121),(R Z5698 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2914,(R Z7413 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4734 u14 14) u78 78) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,(R Z5433 u96 96),Z1370,Z1370⟩,⟨Z2310,Z5795,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7635,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4959 u14 14) u78 78),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1712,(R (R Z5530 u93 93) u100 100),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z6891 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3501⟩,⟨⟨(R Z806 u78 78),(R (R Z5023 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1929,(R Z5629 u96 96),Z1929,Z1929⟩,⟨Z2740,(R Z7129 u28 28),Z2740,Z2740⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4067 u14 14) u78 78) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),(R Z5263 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,Z5723,Z2161,Z2161⟩,⟨(R u57 Z2945 57),Z7465,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4782 u86 86),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u90 Z1423 90),(R Z5451 u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u62 Z2360 62),Z5827,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7698,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z591 108),(R (R (R Z4975 u14 14) u78 78) u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1756,(R Z5559 u93 93),Z1756,Z1756⟩,⟨Z2589,Z6919,Z2589,Z2589⟩,Z3574⟩,⟨⟨(R u65 Z853 65),(R (R Z5040 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R Z5647 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2783 62),Z7188,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4116 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5283 u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u108 Z2220 108),Z5748,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z3020 57),Z7517,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4857,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1556,Z5482,Z1556,Z1556⟩,⟨Z2430,Z5856,Z2430,Z2430⟩,⟨Z3372,(R (R Z7739 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5586 u93 93),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2642,(R Z6982 u28 28),Z2642,Z2642⟩,Z3619⟩,⟨⟨Z943,(R (R Z5208 u86 86) u93 93),Z943,Z943⟩,⟨(R u71 Z2021 71),(R Z5665 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,Z7247,Z2848,Z2848⟩,Z3805⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4475 u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5306 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 Z2275 108),Z5776,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3058 121),(R Z7589 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z499,(R (R (R Z4928 u14 14) u78 78) u86 86),Z499,Z499⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5510 u93 93) u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2453,(R Z6493 u28 28),Z2453,Z2453⟩,⟨Z3422,(R Z7789 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5007 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1899,(R Z5605 u96 96),Z1899,Z1899⟩,⟨Z2664,(R Z7058 u28 28),Z2664,Z2664⟩,Z3665⟩,⟨⟨Z1046,(R (R Z5228 u86 86) u93 93),Z1046,Z1046⟩,⟨Z2059,(R Z5681 u100 100),Z2059,Z2059⟩,⟨Z2868,Z7278,Z2868,Z2868⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R (R Z5249 u86 86) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R Z5702 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2927 u118 118),(R Z7434 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1376,(R Z5438 u96 96),Z1376,Z1376⟩,⟨Z2320,Z5804,Z2320,Z2320⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7647 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4963 u14 14) u78 78),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1723,(R Z5538 u93 93),Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z6895,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3512⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5028 u14 14) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1937,(R Z5633 u96 96),Z1937,Z1937⟩,⟨Z2757,Z7138,Z2757,Z2757⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4075 u14 14) u78 78) u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u20 Z1183 20),(R Z5267 u86 86),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2171,Z5729,Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z7473,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4818 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5462,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2401,Z5834,Z2401,Z2401⟩,⟨Z3319,(R Z7703 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z618,(R (R (R (R Z4979 u14 14) u78 78) u96 96) u100 100),Z618,Z618⟩,⟨(R Z1760 u100 100),(R Z5564 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6945,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3589⟩,⟨⟨Z864,(R (R Z5045 u14 14) u78 78),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z5653 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2790 62),Z7204,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R Z4199 u86 86) u93 93),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1235,(R Z5289 u86 86),Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z5759,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3030 57),(R Z7524 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,Z4868,Z440,Z440⟩,⟨Z1574,Z5488,Z1574,Z1574⟩,⟨Z2437,Z5860,Z2437,Z2437⟩,⟨Z3378,(R Z7749 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u67 67),(R (R Z5590 u96 96) u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2646,Z6991,Z2646,Z2646⟩,Z3641⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5212 u86 86),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2036,(R Z5669 u100 100),Z2036,Z2036⟩,⟨Z2853,(R Z7251 u28 28),Z2853,Z2853⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R Z4496 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5310 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2284 108),Z5781,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z515,(R (R (R Z4932 u14 14) u78 78) u86 86),Z515,Z515⟩,⟨(R u1 Z1666 1),(R (R Z5517 u93 93) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2469,Z6515,Z2469,Z2469⟩,⟨Z3428,(R Z7806 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z764,(R (R Z5011 u14 14) u78 78),Z764,Z764⟩,⟨Z1905,(R Z5609 u96 96),Z1905,Z1905⟩,⟨Z2697,Z7086,Z2697,Z2697⟩,Z3677⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R (R Z5233 u86 86) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2076,(R Z5685 u100 100),Z2076,Z2076⟩,⟨Z2874,Z7298,Z2874,Z2874⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3975 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1149 7),(R (R Z5255 u86 86) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z5710,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2935 57),(R Z7444 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4745 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,(R Z5443 u100 100),Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),Z5814,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R Z3233 u64 64),Z7681,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R (R (R (R Z4967 u14 14) u78 78) u93 93) u100 100),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1731,(R Z5543 u93 93),Z1731,Z1731⟩,⟨(R u121 Z2550 121),Z6900,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3522⟩,⟨⟨(R u1 Z823 1),(R (R Z5032 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R Z5639 u96 96),Z1954,Z1954⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7150 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4092 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1193 20),(R Z5272 u86 86),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2200,Z5736,Z2200,Z2200⟩,⟨(R u121 Z2962 121),(R Z7502 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4839 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z5471,Z1464,Z1464⟩,⟨Z2407,Z5838,Z2407,Z2407⟩,⟨Z3326,(R Z7716 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4983 u14 14) u78 78) u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1764 u100 100),(R Z5575 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6961 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3596⟩,⟨⟨(R u90 Z899 90),(R (R Z5049 u14 14) u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1997 7),(R Z5657 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2827,Z7218,Z2827,Z2827⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4233 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5294 u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2232,Z5767,Z2232,Z2232⟩,⟨(R u57 Z3034 57),Z7531,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4899,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5497,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2443,Z5868,Z2443,Z2443⟩,⟨Z3385,(R Z7760 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4999 u14 14) u78 78) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R Z5594 u96 96) u100 100),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨Z2652,(R Z6995 u28 28),Z2652,Z2652⟩,Z3647⟩,⟨⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R Z5219 u86 86),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z2046,(R Z5673 u100 100),Z2046,Z2046⟩,⟨Z2858,Z7257,Z2858,Z2858⟩,Z3829⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4543,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z5421 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2291 108),Z5785,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7598,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z523,(R (R (R Z4936 u14 14) u78 78) u86 86),Z523,Z523⟩,⟨(R u65 Z1694 65),(R (R Z5522 u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2485 108),(R (R Z6563 u28 28) u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3443,Z7836,Z3443,Z3443⟩⟩,⟨⟨Z777,(R (R Z5015 u14 14) u78 78),Z777,Z777⟩,⟨Z1920,(R Z5614 u96 96),Z1920,Z1920⟩,⟨(R (R Z2715 u84 84) u100 100),Z7111,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3692⟩,⟨⟨Z1080,(R (R Z5237 u86 86) u96 96),Z1080,Z1080⟩,⟨(R Z2081 u100 100),(R Z5689 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2878,(R Z7322 u28 28),Z2878,Z2878⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29459 ok29459)
