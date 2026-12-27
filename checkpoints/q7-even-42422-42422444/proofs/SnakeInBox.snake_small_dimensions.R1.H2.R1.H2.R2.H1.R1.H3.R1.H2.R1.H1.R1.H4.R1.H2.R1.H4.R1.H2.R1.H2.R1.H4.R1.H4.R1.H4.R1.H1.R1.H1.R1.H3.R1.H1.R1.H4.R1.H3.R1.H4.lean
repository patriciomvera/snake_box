import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s16390 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139654084378736) (lf 155653) (lf 155653)) (node (lf 11879620745) (lf 7969885242734605287460) (lf 11879620745) (lf 11879620745)) (lf 62127843418185) (lf 774702701744422923)) (node (node (lf 81000834017446539126980612) (lf 12349145096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11879686289) (lf 15369789637) (lf 17046437899)) (node (node (lf 810731505810817156) (lf 7674638242969750470664) (lf 810731505810817156) (lf 810731505810817156)) (lf 102816351084699) (lf 17114800375) (lf 94563100622876)) (node (node (lf 12819095707) (lf 7969714097152671875092) (lf 12819095707) (lf 12819095707)) (lf 12027628456416746422278) (lf 3391789) (lf 11543511084))) (node (node (node (lf 1597603) (lf 1053967670015983680) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 8191237171017337569328) (lf 129205167022243) (lf 129205167022243)) (lf 1613973) (lf 125351036682251)) (node (node (lf 1433735) (lf 13960151120) (lf 1433735) (lf 1433735)) (lf 12550824083) (lf 1892553) (lf 774702703892070424)) (node (node (lf 18143619768329) (lf 7674737322161552801800) (lf 18143619768329) (lf 18143619768329)) (lf 106115691372703) (lf 140204310388927) (lf 17047175196)) (node (node (lf 105563922088080) (lf 8781587009179482718228) (lf 105563922088080) (lf 105563922088080)) (lf 48933166964745) (lf 3408193) (lf 139650460450868))) (node (node (node (lf 13221666949) (lf 15301640268) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 972891881070067792) (lf 95119232770189) (lf 95119232770189)) (lf 66526426767385) (lf 1523719)) (node (node (lf 9731940489) (lf 7231790284410349322248) (lf 9731940489) (lf 9731940489)) (lf 101717107957911) (lf 1957999) (lf 1026922979823222808)) (node (node (lf 7969822186296669536392) (lf 7231817308207136849932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 175926223028256) (lf 3547567) (lf 1916956)) (node (node (lf 55528894275619) (lf 7674728322658879438870) (lf 55528894275619) (lf 55528894275619)) (lf 129206509461699) (lf 3514795) (lf 17047126068))) (node (node (node (lf 13490004101) (lf 136354877866086) (lf 13490004101) (lf 13490004101)) (lf 11745452199) (lf 1585320401054597152) (lf 109960223260744)) (node (node (lf 12013707411) (lf 6125039683181291503624) (lf 12013707411) (lf 12013707411)) (lf 136902151184567) (lf 9372026984762366017710) (lf 128653061619736)) (node (node (lf 1279039888305635340) (lf 7969885229540465754124) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 13624729795) (lf 3227927) (lf 102266124894252)) (node (node (lf 8412526040113556504708) (lf 828759099197227040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449862223) (lf 3252619) (lf 125356808634444)))) (node (node (node (node (lf 1106053) (lf 9150485886046581620800) (lf 1106053) (lf 1106053)) (node (lf 1515697) (lf 936849888703545382) (lf 1515697) (lf 1515697)) (lf 62127843385361) (lf 83571944030232)) (node (node (lf 94567463469188) (lf 90169349013516) (lf 94567463469188) (lf 94567463469188)) (lf 12953460881) (lf 196819964190758) (lf 139653278367755)) (node (node (lf 10256632915856606773254) (lf 936849886690279432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 102816283967642) (lf 2089207) (lf 98961147199516)) (node (node (lf 14966841503) (lf 882806691967041556) (lf 14966841503) (lf 14966841503)) (lf 13490512067) (lf 3178801) (lf 136350985551916))) (node (node (node (lf 2483101701) (lf 1117002666804346952) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 7969930285327948841008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 16577667271) (lf 94564442800139)) (node (node (lf 1695919) (lf 5460866824533992112136) (lf 1695919) (lf 1695919)) (lf 101716973740181) (lf 1876169) (lf 1144008873553002520)) (node (node (lf 48930482233365) (lf 8191327221019652587528) (lf 48930482233365) (lf 48930482233365)) (lf 140200551866551) (lf 140204243140798) (lf 1116998268757737500)) (node (node (lf 2886000675) (lf 7969714098252183502870) (lf 2886000675) (lf 2886000675)) (lf 48933703852041) (lf 3547567) (lf 9150485879449511854132))) (node (node (node (lf 73735) (lf 17046437964) (lf 73735) (lf 73735)) (node (lf 95119165653132) (lf 7969885260326791331908) (lf 95119165653132) (lf 95119165653132)) (lf 14564270233) (lf 131953878720624)) (node (node (lf 10805715081) (lf 5903633718300100444168) (lf 10805715081) (lf 10805715081)) (lf 105015642742935) (lf 140203907735787) (lf 8412580072309605793816)) (node (node (lf 1270031589404983306) (lf 7969687071156861091852) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 106115288670369) (lf 3293449) (lf 125351037239324)) (node (node (lf 11611185315) (lf 828750302701420570) (lf 11611185315) (lf 11611185315)) (lf 1053955576127045770) (lf 3506533) (lf 125356540198966))) (node (node (node (lf 221195) (lf 136355548954736) (lf 221195) (lf 221195)) (lf 16040583343) (lf 15369789603) (lf 139651399606344)) (node (node (lf 801725406134829203) (lf 7305631303900850290696) (lf 801725406134829203) (lf 801725406134829203)) (lf 12953526453) (lf 1974385) (lf 15704719384)) (node (node (lf 4228128799) (lf 7674521155976508391444) (lf 4228128799) (lf 4228128799)) (lf 1613893) (lf 3195163) (lf 1116994973712973868)) (node (node (lf 11745419427) (lf 882806692772347936) (lf 11745419427) (lf 11745419427)) (lf 16040730831) (lf 3449251) (lf 1523808)))) (node (node (node (node (lf 1597573) (lf 125357211287616) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7969885243834116915238) (lf 1400875) (lf 1400875)) (lf 114912791167120) (lf 1080947482513244184)) (node (node (lf 1187975) (lf 108861583835156) (lf 1187975) (lf 1187975)) (lf 12282405043) (lf 16577781959) (lf 139654620831864)) (node (node (lf 10671546515) (lf 7231979435594699227144) (lf 10671546515) (lf 10671546515)) (lf 35738356211743) (lf 2023607) (lf 12214255644)) (node (node (lf 53330676293661) (lf 7305793440084505690132) (lf 53330676293661) (lf 53330676293661)) (lf 15503777987) (lf 3391797) (lf 139653681610796))) (node (node (node (lf 4630683653) (lf 15705112648) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 936856486981271620) (lf 26941055131661) (lf 26941055131661)) (lf 122060287819926) (lf 864790088797028363)) (node (node (lf 3288473613) (lf 7231754255613330292744) (lf 3288473613) (lf 3288473613)) (lf 101167217918100) (lf 1117024664420122824) (lf 810731502253277208)) (node (node (lf 88520954912905) (lf 7453151215494289850380) (lf 88520954912905) (lf 88520954912905)) (lf 140200551833759) (lf 3227907) (lf 1117002666804314140)) (node (node (lf 11476983971) (lf 7305703369191469744150) (lf 11476983971) (lf 11476983971)) (lf 14564270279) (lf 3342663) (lf 1026919677798481972))) (node (node (node (lf 1122439) (lf 1917024) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 8191327255104513048646) (lf 7449485359) (lf 7449485359)) (lf 1826911) (lf 12886007872)) (node (node (lf 14027071633) (lf 7305586267904576503816) (lf 14027071633) (lf 14027071633)) (lf 9076653869361651925142) (lf 140203907735759) (lf 900803493458673688)) (node (node (lf 102264984453258) (lf 7674566187574735667212) (lf 102264984453258) (lf 102264984453258)) (lf 106115624206496) (lf 3211535) (lf 128658162090012)) (node (node (lf 11611185285) (lf 7969714100451206758426) (lf 11611185285) (lf 11611185285)) (lf 44535388872717) (lf 3162479) (lf 128655746875456))) (node (node (node (lf 1269899) (lf 131957099724896) (lf 1269899) (lf 1269899)) (lf 91882494649641645491191824) (lf 15772442819) (lf 15301640203)) (node (node (lf 10182728842672787832836) (lf 828753600028393480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12953526425) (lf 16175194321) (lf 128653061783576)) (node (node (lf 4228112407) (lf 7231817312605183361044) (lf 4228112407) (lf 4228112407)) (lf 11953832472922519257092) (lf 3490077) (lf 1053947877464211500)) (node (node (lf 8486322024707295297670) (lf 7305793446681575456800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14966972615) (lf 3187075) (lf 16644522104)))) (node (node (node (node (lf 1204363) (lf 1026926274868412480) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 891813893100847152) (lf 129204361732267) (lf 129204361732267)) (lf 131955422724240) (lf 94560953008139)) (node (node (lf 1302667) (lf 114359947362336) (lf 1302667) (lf 1302667)) (lf 12550856883) (lf 9076870067985174806694) (lf 1116976278524887064)) (node (node (lf 1253401) (lf 7674728314962298044424) (lf 1253401) (lf 1253401)) (lf 106115691405487) (lf 25233924184) (lf 1523740)) (node (node (lf 106113677861009) (lf 7969885233938512265236) (lf 106113677861009) (lf 106113677861009)) (lf 48933166964805) (lf 3359031) (lf 864793395116638260))) (node (node (node (lf 10000375941) (lf 1026930672914923592) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458380) (lf 972886383511928902) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1777753) (lf 1116991672695062580)) (node (node (lf 5435957257) (lf 5534689829625983565832) (lf 5435957257) (lf 5435957257)) (lf 34638307581975) (lf 130857656139978) (lf 8486322012608304431128)) (node (node (lf 119309428072601) (lf 7305586270103599759372) (lf 119309428072601) (lf 119309428072601)) (lf 9371806279240076607646) (lf 3318163) (lf 131948912148508)) (node (node (lf 15235113123) (lf 936849887629803542) (lf 15235113123) (lf 15235113123)) (lf 14564335817) (lf 3244369) (lf 125356405981236))) (node (node (node (lf 9739988966106397196292) (lf 15705342052) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 53332689952801) (lf 13422362631)) (node (node (lf 1812111379) (lf 828747002958528520) (lf 1812111379) (lf 1812111379)) (lf 106115288719541) (lf 140203773485231) (lf 9150485864056349065240)) (node (node (lf 15944730714125) (lf 891813890684928012) (lf 15944730714125) (lf 15944730714125)) (lf 5033746499) (lf 3178773) (lf 98967589650476)) (node (node (lf 15369281669) (lf 6494001599448057430048) (lf 15369281669) (lf 15369281669)) (lf 6376005711) (lf 3457393) (lf 1117002671233892424))) (node (node (node (lf 42333143965709) (lf 1144050660095754340) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849709) (lf 23891583044) (lf 2080779)) (node (node (lf 99516071190661) (lf 7305676339897124077576) (lf 99516071190661) (lf 99516071190661)) (lf 9150449853405433594008) (lf 2023651) (lf 8855464059666025971736)) (node (node (lf 10805829783) (lf 828750302298767380) (lf 10805829783) (lf 10805829783)) (lf 13490495621) (lf 3309863) (lf 94564443062316)) (node (node (lf 1450151) (lf 7674737335355692335136) (lf 1450151) (lf 1450151)) (lf 53331750412361) (lf 83571943604235) (lf 1117018064396681316))))) (node (node (node (node (node (lf 286725) (lf 139654621249656) (lf 286725) (lf 286725)) (node (lf 1450149) (lf 882806693175001126) (lf 1450149) (lf 1450149)) (lf 62128917192781) (lf 810731505138958360)) (node (node (lf 95117487743109) (lf 108860778528776) (lf 95117487743109) (lf 95117487743109)) (lf 16174686381) (lf 15369543845) (lf 128658162089995)) (node (node (lf 84022336846697872777953286) (lf 7969786148149640167432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104466155454634) (lf 2040055) (lf 11543085084)) (node (node (lf 14966579355) (lf 7674584206371291693076) (lf 14966579355) (lf 14966579355)) (lf 98531217785703672605851654) (lf 3440941) (lf 125355869110316))) (node (node (node (lf 7158066364012550996100) (lf 1080992566315188288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 7674737344151785357360) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14497120404) (lf 131948911755275)) (node (node (lf 1695879) (lf 14497022040) (lf 1695879) (lf 1695879)) (lf 6863008549520194945170) (lf 16175112393) (lf 94568200896536)) (node (node (lf 48930482233367) (lf 7969885227341442498568) (lf 48930482233367) (lf 48930482233367)) (lf 140200686117047) (lf 140203773386943) (lf 12885426204)) (node (node (lf 864779649745617040) (lf 828750302432985110) (lf 864779649745617040) (lf 864779649745617040)) (lf 48933703852101) (lf 3440961) (lf 864790089602433076))) (node (node (node (lf 13221798021) (lf 1917004) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 7305793463174249873470) (lf 792728653582860428) (lf 792728653582860428)) (lf 1777865) (lf 1523723)) (node (node (lf 10805715085) (lf 7305577260705321746440) (lf 10805715085) (lf 10805715085)) (lf 105015642841255) (lf 13503521126143398363182) (lf 128655343943704)) (node (node (lf 7969822190145161576584) (lf 7305604284502109274124) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 175926222913568) (lf 3178761) (lf 16107044892)) (node (node (lf 55528894341157) (lf 7674737329858134196246) (lf 55528894341157) (lf 55528894341157)) (lf 113263322349706) (lf 3539297) (lf 1026919677798645812))) (node (node (node (lf 13490135177) (lf 16108044400) (lf 13490135177) (lf 13490135177)) (lf 12819226795) (lf 15504023779) (lf 128656282812423)) (node (node (lf 10403111059) (lf 6493974564656153624584) (lf 10403111059) (lf 10403111059)) (lf 12416639129) (lf 8855513644349823500462) (lf 139648177897496)) (node (node (lf 1279038238836817932) (lf 5903633724897170210836) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 15235342531) (lf 3277079) (lf 1026922981165400108)) (node (node (lf 1368103) (lf 7231916398394055458848) (lf 1368103) (lf 1368103)) (lf 14027448523) (lf 3375481) (lf 15704997964)))) (node (node (node (node (lf 1138821) (lf 12885524544) (lf 1138821) (lf 1138821)) (node (lf 1450121) (lf 7305793449980110340134) (lf 1450121) (lf 1450121)) (lf 62128917192721) (lf 83571944194072)) (node (node (lf 385055) (lf 12349177868) (lf 385055) (lf 385055)) (lf 16174817457) (lf 196819494158374) (lf 136355146424440)) (node (node (lf 10268893331) (lf 972878683709308936) (lf 10268893331) (lf 10268893331)) (lf 855786745484361882) (lf 17114783927) (lf 12080021532)) (node (node (lf 1318945) (lf 891813891221798932) (lf 1318945) (lf 1318945)) (lf 13893181639) (lf 3211569) (lf 17047060524))) (node (node (node (lf 4630585349) (lf 139651399123016) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 891817192172601406) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14564253847) (lf 1116987274648551468)) (node (node (lf 7600842271574581133446) (lf 5682227753418909384712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 99517816152213) (lf 2040049) (lf 837768496938385432)) (node (node (lf 48929945329673) (lf 828743704692031500) (lf 48929945329673) (lf 48929945329673)) (lf 140200551866543) (lf 140203706269886) (lf 139650862153756)) (node (node (lf 11476967587) (lf 7305649325995941199894) (lf 11476967587) (lf 11476967587)) (lf 13490512069) (lf 3195205) (lf 1144024268595068980))) (node (node (node (lf 188423) (lf 17047568460) (lf 188423) (lf 188423)) (node (lf 96768634421388) (lf 8191246189211708604484) (lf 96768634421388) (lf 96768634421388)) (lf 16711884953) (lf 136351925198968)) (node (node (lf 11879456905) (lf 6493929528659879837704) (lf 11879456905) (lf 11879456905)) (lf 135802505322647) (lf 132507192090831) (lf 1053947876122034200)) (node (node (lf 102815008776339) (lf 828750301761896460) (lf 102815008776339) (lf 102815008776339)) (lf 869299194036617376) (lf 3178765) (lf 15704260636)) (node (node (lf 12148056227) (lf 7231844337501482516506) (lf 12148056227) (lf 12148056227)) (lf 44535388921925) (lf 3539301) (lf 900825491073204288))) (node (node (node (lf 352267) (lf 17047617648) (lf 352267) (lf 352267)) (lf 1450033) (lf 15772475619) (lf 786439)) (node (node (lf 1220629) (lf 7674566185375712411656) (lf 1220629) (lf 1220629)) (lf 106115288703129) (lf 202317723713616) (lf 136349643374616)) (node (node (lf 2080595991) (lf 7969669061156398088212) (lf 2080595991) (lf 2080595991)) (lf 55530505150531) (lf 3277083) (lf 139650460385324)) (node (node (lf 12282290339) (lf 891813892027105312) (lf 12282290339) (lf 12282290339)) (lf 13893198023) (lf 3473785) (lf 15302344804)))) (node (node (node (node (lf 1204359) (lf 15705047104) (lf 1204359) (lf 1204359)) (node (lf 10994466657705893576714) (lf 891813892698193962) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1080978823360086160) (lf 1080947480969019403)) (node (node (lf 1302673) (lf 12349292570) (lf 1302673) (lf 1302673)) (lf 12550840499) (lf 131407143526567) (lf 810731499300290584)) (node (node (lf 12282159251) (lf 7305766411889671651336) (lf 12282159251) (lf 12282159251)) (lf 11732417495893667069982) (lf 2039929) (lf 1035927976698888220)) (node (node (lf 53330676293657) (lf 7453367392674450538516) (lf 53330676293657) (lf 53330676293657)) (lf 8486430125394151096454) (lf 3424565) (lf 1144046258291081260))) (node (node (node (lf 9463472261) (lf 131954818023496) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 972885284000301124) (lf 26941055082509) (lf 26941055082509)) (lf 135254830153878) (lf 900818890580885556)) (node (node (lf 5435957261) (lf 7305541231908302716936) (lf 5435957261) (lf 5435957261)) (lf 99517749035156) (lf 131407411962027) (lf 8412526029114077249560)) (node (node (lf 101715631349909) (lf 7674512144379207122956) (lf 101715631349909) (lf 101715631349909)) (lf 7084410014100092207262) (lf 3252619) (lf 6443073564)) (node (node (lf 12013854883) (lf 7969786155846221561878) (lf 12013854883) (lf 12013854883)) (lf 13490512009) (lf 3391821) (lf 1080962874132234292))) (node (node (node (lf 1237127) (lf 16107044960) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 8781623065464292442182) (lf 3154468903) (lf 3154468903)) (lf 17114587343) (lf 12885426187)) (node (node (lf 14027202705) (lf 7674521149379438624776) (lf 14027202705) (lf 14027202705)) (lf 9076626847213796245654) (lf 140203907735727) (lf 109961363914776)) (node (node (lf 837756402512576650) (lf 7969714092754625363980) (lf 837756402512576650) (lf 837756402512576650)) (lf 106115221553312) (lf 3244303) (lf 1080989262411497500)) (node (node (lf 15369347237) (lf 7231916395095520575514) (lf 15369347237) (lf 15369347237)) (lf 1495237412451287052) (lf 3285391) (lf 139650863153216))) (node (node (node (lf 1400971) (lf 17047568480) (lf 1400971) (lf 1400971)) (lf 11216124835161333678096) (lf 15772442787) (lf 1916939)) (node (node (lf 99516071190675) (lf 7231871349203642138632) (lf 99516071190675) (lf 99516071190675)) (lf 16711688377) (lf 132507191877809) (lf 1116976278525444120)) (node (node (lf 6375596055) (lf 7305604288900155785236) (lf 6375596055) (lf 6375596055)) (lf 13490495683) (lf 3244321) (lf 109962706092076)) (node (node (lf 11879637157) (lf 7674728328156437577760) (lf 11879637157) (lf 11879637157)) (lf 16040714439) (lf 3219847) (lf 2080954)))) (node (node (node (node (lf 1335435) (lf 128655746138176) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 936849889374634032) (lf 102815948431523) (lf 102815948431523)) (lf 1777861) (lf 98959536390155)) (node (node (lf 1433739) (lf 118757993938976) (lf 1433739) (lf 1433739)) (lf 12282388643) (lf 1892581) (lf 139648177504280)) (node (node (lf 18143619768341) (lf 7969876220142187741192) (lf 18143619768341) (lf 18143619768341)) (lf 106115691405471) (lf 25233924184) (lf 125356808634396)) (node (node (lf 864779649745617040) (lf 7674755343157132083220) (lf 864779649745617040) (lf 864779649745617040)) (lf 40136939708425) (lf 3522871) (lf 102266661601332))) (node (node (node (lf 11074117765) (lf 128656283009096) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 999907981276201030) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526963769417) (lf 139650056749067)) (node (node (lf 3288604689) (lf 5682263782215928414216) (lf 3288604689) (lf 3288604689)) (lf 170428463505430) (lf 130857656139946) (lf 864793393237590040)) (node (node (lf 6789122479188201341064) (lf 7453160222693544607756) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1581121) (lf 3326211) (lf 136347495530524)) (node (node (lf 8338730055520019054755) (lf 972878684648833046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14564270217) (lf 3318163) (lf 15704948788))) (node (node (node (lf 79791760533807327459983364) (lf 131956697071716) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702699) (lf 1585320401457315920) (lf 13422878792)) (node (node (lf 1812127763) (lf 7231817306008113594376) (lf 1812127763) (lf 1812127763)) (lf 12416639157) (lf 140203773452495) (lf 10201169944)) (node (node (lf 18143888187405) (lf 909828289194442764) (lf 18143888187405) (lf 18143888187405)) (lf 13356277955) (lf 3195157) (lf 819749696624312364)) (node (node (lf 99517413499013) (lf 7231871362397781671968) (lf 99517413499013) (lf 99517413499013)) (lf 7449747535) (lf 3482023) (lf 139651400024136))) (node (node (node (lf 42334217805837) (lf 139654084771952) (lf 42334217805837) (lf 42334217805837)) (lf 12953460911) (lf 23891583012) (lf 131948912312331)) (node (node (lf 10268876933) (lf 828759097586614280) (lf 10268876933) (lf 10268876933)) (lf 105015911276715) (lf 2023603) (lf 1080992563630833688)) (node (node (lf 12819112095) (lf 7231844334202947633172) (lf 12819112095) (lf 12819112095)) (lf 15369543813) (lf 3162411) (lf 1035922479140929580)) (node (node (lf 1515687) (lf 7969885240535582031904) (lf 1515687) (lf 1515687)) (lf 62127843434569) (lf 100064618266635) (lf 139653279072356))))) (node (node (node (node (node (lf 286739) (lf 109964048269376) (lf 286739) (lf 286739)) (node (lf 1515685) (lf 891813892429758502) (lf 1515685) (lf 1515685)) (lf 62128917192777) (lf 864774695634010123)) (node (node (lf 774698310208405636) (lf 114358336749576) (lf 774698310208405636) (lf 774698310208405636)) (lf 106114751766673) (lf 125909249589412) (lf 1117018060974129252)) (node (node (lf 10256524826167014998022) (lf 882806691161735176) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104466155454618) (lf 16712130743) (lf 128654403534876)) (node (node (lf 12819095703) (lf 7674593213570546450452) (lf 12819095703) (lf 12819095703)) (lf 12027736546106338197510) (lf 3457325) (lf 15704883244))) (node (node (node (lf 872488965) (lf 13422395464) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 7969885249331675054128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14967054535) (lf 810742494416699403)) (node (node (lf 1433759) (lf 114362363281476) (lf 1433759) (lf 1433759)) (lf 20669964324) (lf 1974501) (lf 1053936881005592600)) (node (node (lf 48929945346057) (lf 7674755336560062316552) (lf 48929945346057) (lf 48929945346057)) (lf 140200686117039) (lf 140204243271902) (lf 1026926274868150300)) (node (node (lf 105563922038928) (lf 7231844335302459260950) (lf 105563922038928) (lf 105563922038928)) (lf 44535120437257) (lf 3473729) (lf 105565196386356))) (node (node (node (lf 7231862348606289805445) (lf 16107044940) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96768634470564) (lf 7969885257028256448574) (lf 96768634470564) (lf 96768634470564)) (lf 2040025) (lf 1523851)) (node (node (lf 11879456909) (lf 7674512142180183867400) (lf 11879456909) (lf 11879456909)) (lf 105015642841239) (lf 13503521126143398363182) (lf 139650460221464)) (node (node (lf 1269787) (lf 7453178237092054122508) (lf 1269787) (lf 1269787)) (lf 106115691389089) (lf 3211529) (lf 16643981340)) (node (node (lf 55528894275589) (lf 7969885235038023893014) (lf 55528894275589) (lf 55528894275589)) (lf 128656686538890) (lf 3391845) (lf 139650057109556))) (node (node (node (lf 7379382255801213173892) (lf 16644915320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 15772459235) (lf 128656282812427)) (node (node (lf 12013723795) (lf 828750301493461000) (lf 12013723795) (lf 12013723795)) (lf 16711622839) (lf 9372026984762365821102) (lf 10201333784)) (node (node (lf 1279039888305586188) (lf 7231799298206673846292) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 15235375299) (lf 3293463) (lf 128655344107564)) (node (node (lf 10846928735012479320070) (lf 7305703374689027883040) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14027448519) (lf 3408249) (lf 136351925076044)))) (node (node (node (node (lf 1204357) (lf 128655745974336) (lf 1204357) (lf 1204357)) (node (lf 1515657) (lf 7674728331454972461094) (lf 1515657) (lf 1515657)) (lf 101553901283135817486237712) (lf 83569326358539)) (node (node (lf 81605370723245044590002182) (lf 114358605185036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 16174686353) (lf 15504007367) (lf 136355146457208)) (node (node (lf 10671562903) (lf 999900281473581064) (lf 10671562903) (lf 10671562903)) (lf 1564735) (lf 2023655) (lf 1026919677798285340)) (node (node (lf 35736342732825) (lf 936849887495585812) (lf 35736342732825) (lf 35736342732825)) (lf 15503794375) (lf 3244337) (lf 128654403960876))) (node (node (node (lf 1409392645) (lf 13422559304) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 891820490707484740) (lf 1417261) (lf 1417261)) (lf 16577667223) (lf 139649519812619)) (node (node (lf 1187857) (lf 5903588682303826657288) (lf 1187857) (lf 1187857)) (lf 101716973625493) (lf 1974473) (lf 810731500911099928)) (node (node (lf 48930482233353) (lf 7231790286609372577804) (lf 48930482233353) (lf 48930482233353)) (lf 140200551866527) (lf 1148553160883421374) (lf 13422362652)) (node (node (lf 12013838499) (lf 7305658333195195957270) (lf 12013838499) (lf 12013838499)) (lf 110514274869385) (lf 3162439) (lf 12080218164))) (node (node (node (lf 319495) (lf 139654620708940) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 7969930296323065118788) (lf 3288719399) (lf 3288719399)) (lf 14564270233) (lf 17047175307)) (node (node (lf 14026940553) (lf 828744803935240200) (lf 14026940553) (lf 14026940553)) (lf 7010591510958326464662) (lf 132507192090799) (lf 9150449835259330035736)) (node (node (lf 86871821664394) (lf 7231844329804901122060) (lf 86871821664394) (lf 86871821664394)) (lf 106115624272048) (lf 3195149) (lf 136347495694364)) (node (node (lf 15369281699) (lf 7305631313796454940698) (lf 15369281699) (lf 15369281699)) (lf 44535388921869) (lf 3359079) (lf 105565599137856))) (node (node (node (lf 614411) (lf 17047683192) (lf 614411) (lf 614411)) (lf 62126769446957) (lf 15504007363) (lf 1106016)) (node (node (lf 29139004465171) (lf 7969714090555602108424) (lf 29139004465171) (lf 29139004465171)) (lf 12416622745) (lf 202317723713584) (lf 17046896664)) (node (node (lf 4228112411) (lf 8191029990041315360788) (lf 4228112411) (lf 4228112411)) (lf 55530505183301) (lf 3391773) (lf 864785691555921964)) (node (node (lf 12282355879) (lf 936849888300892192) (lf 12282355879) (lf 12282355879)) (lf 14966972619) (lf 3506553) (lf 1917114)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (node (lf 1342097980609806346) (lf 7969885246033140170794) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 131955422773392) (lf 1116976279532273688)) (node (node (lf 1433745) (lf 12349341728) (lf 1433745) (lf 1433745)) (lf 12148170915) (lf 127008828350631) (lf 1026904284635299864)) (node (node (lf 12282224791) (lf 7305793433487435923464) (lf 12282224791) (lf 12282224791)) (lf 1432179319744348190) (lf 25233924184) (lf 105565599039516)) (node (node (lf 87046200935750735069642768) (lf 7674728321559367811092) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1646665) (lf 3473717) (lf 7084369478396991160372))) (node (node (node (lf 10000343173) (lf 136352864600136) (lf 10000343173) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 1071964475802632260) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 135254427353238) (lf 12080701492)) (node (node (lf 2214731785) (lf 7453115184498247565320) (lf 2214731785) (lf 2214731785)) (lf 101167217803412) (lf 131407411765419) (lf 8855247886883911794712)) (node (node (lf 119307817394325) (lf 7969660049559096819724) (lf 119307817394325) (lf 119307817394325)) (lf 9371810785588751483038) (lf 3260675) (lf 125351037075484)) (node (node (lf 15235080355) (lf 882806692101259286) (lf 15235080355) (lf 15235080355)) (lf 14564270277) (lf 3490125) (lf 139650056945716))) (node (node (node (lf 1368199) (lf 16643981408) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 17114587295) (lf 1116998269764829248)) (node (node (lf 7674638256168252833928) (lf 7969669054559328321544) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653869361651826838) (lf 140203773485287) (lf 8412616101106624823320)) (node (node (lf 18143888236565) (lf 828759097855049740) (lf 18143888236565) (lf 18143888236565)) (lf 1597507) (lf 3260687) (lf 131957099724828)) (node (node (lf 12148056197) (lf 891813891624452122) (lf 12148056197) (lf 12148056197)) (lf 1495239061920055308) (lf 3309935) (lf 13423296584))) (node (node (node (lf 1663115) (lf 1080992568731107428) (lf 1663115) (lf 1663115)) (lf 11879702701) (lf 8634112179769926238370) (lf 16644104312)) (node (node (lf 10268876947) (lf 7305658325498614562824) (lf 10268876947) (lf 10268876947)) (lf 136902151184537) (lf 16174948529) (lf 139648178061336)) (node (node (lf 6375858207) (lf 7674539170375017906196) (lf 6375858207) (lf 6375858207)) (lf 15369543875) (lf 3195173) (lf 1144024268058198060)) (node (node (lf 11208532105) (lf 7969876233336327274528) (lf 11208532105) (lf 11208532105)) (lf 16040845519) (lf 3416479) (lf 15704997984)))) (node (node (node (node (lf 1335443) (lf 1116998268757999680) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 7674728336952530599984) (lf 129204227498147) (lf 129204227498147)) (lf 1777813) (lf 105557411463179)) (node (node (lf 1695883) (lf 12349390886) (lf 1695883) (lf 1695883)) (lf 12282388627) (lf 1974503) (lf 6641602569237720039448)) (node (node (lf 13745439023113) (lf 8191237149027105013768) (lf 13745439023113) (lf 13745439023113)) (lf 140200686117051) (lf 16711884985) (lf 15704997916)) (node (node (lf 88521290481808) (lf 7969930269934786052116) (lf 88521290481808) (lf 88521290481808)) (lf 48933703852103) (lf 3309887) (lf 12483723316))) (node (node (node (lf 13221601413) (lf 1080992566852059208) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1071965575314260038) (lf 97318390292645) (lf 97318390292645)) (lf 53332287234073) (lf 100064618610742)) (node (node (lf 5436088337) (lf 5903624711100845686792) (lf 5436088337) (lf 5436088337)) (lf 170427993604118) (lf 130857655943338) (lf 102264782553112)) (node (node (lf 7969714099905612644488) (lf 7674521151578461880332) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356162593) (lf 3449251) (lf 786460)) (node (node (lf 1351717) (lf 7305793441184017317910) (lf 1351717) (lf 1351717)) (lf 7969930299079227113608) (lf 3440993) (lf 131953475846196))) (node (node (node (lf 9740205138888510980100) (lf 136354743648356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819243183) (lf 1585320401457315872) (lf 13422362635)) (node (node (lf 10134659219) (lf 7305604282303086018568) (lf 10134659219) (lf 10134659219)) (lf 12953526455) (lf 140203773452463) (lf 83569326784536)) (node (node (lf 10477894764999764770828) (lf 936849886958714892) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 13624713411) (lf 3162391) (lf 102266124730412)) (node (node (lf 125906229502117) (lf 7305658338692754096160) (lf 125906229502117) (lf 125906229502117)) (lf 5302214727) (lf 3506545) (lf 1523788))) (node (node (node (lf 80999653353768227677749252) (lf 139654621642872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 132504104607919) (lf 195719848296484) (lf 136348502524000)) (node (node (lf 12147957909) (lf 7231916385199915925512) (lf 12147957909) (lf 12147957909)) (lf 105015911276699) (lf 1859763) (lf 1117021360649863192)) (node (node (lf 14966595743) (lf 7305631310497920057364) (lf 14966595743) (lf 14966595743)) (lf 1026930679425286276) (lf 3195179) (lf 128654403797036)) (node (node (lf 1368201) (lf 7969930276531855818784) (lf 1368201) (lf 1368201)) (lf 62128917192783) (lf 9060483083) (lf 131957100331120))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1053952276852965440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351817) (lf 909828290939273254) (lf 1351817) (lf 1351817)) (lf 53331750363153) (lf 900803497418096664)) (node (node (lf 79174300680324) (lf 81373255860236) (lf 79174300680324) (lf 79174300680324)) (lf 132504104607917) (lf 61029808136231) (lf 139653278654564)) (node (node (lf 10256632915856673923078) (lf 891813890416492552) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 104466155389082) (lf 17114783975) (lf 139649519812636)) (node (node (lf 14966579351) (lf 7674638249566820237332) (lf 14966579351) (lf 14966579351)) (lf 113812943986883) (lf 3506477) (lf 131952938975276))) (node (node (node (lf 1409359877) (lf 109957605851208) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 7969903263730184568880) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14967054487) (lf 11543085067)) (node (node (lf 1695903) (lf 118761215164496) (lf 1695903) (lf 1695903)) (lf 20669964308) (lf 2040037) (lf 8855211858086892765208)) (node (node (lf 18143619751945) (lf 7969930263337716285448) (lf 18143619751945) (lf 18143619751945)) (lf 140200686117023) (lf 140204243271870) (lf 128655745875996)) (node (node (lf 2617548835) (lf 7305631311597431685142) (lf 2617548835) (lf 2617548835)) (lf 48933166948361) (lf 3522881) (lf 109963242962996))) (node (node (node (lf 1105927) (lf 16643981388) (lf 1105927) (lf 1105927)) (node (lf 96768634470540) (lf 7674737355146901635140) (lf 96768634470540) (lf 96768634470540)) (lf 1777817) (lf 125356808634379)) (node (node (lf 14026940557) (lf 7969660047360073564168) (lf 14026940557) (lf 14026940557)) (lf 100617327796375) (lf 132507192090855) (lf 105563317338136)) (node (node (lf 10404098780955983101962) (lf 7674539165976971395084) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 106115691323553) (lf 3227913) (lf 2080796)) (node (node (lf 10773348923200854310916) (lf 7674755344256643710998) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128656485138570) (lf 3457381) (lf 8855464075059188760628))) (node (node (node (lf 106507) (lf 2081002) (lf 106507) (lf 106507)) (lf 12819226791) (lf 15369789635) (lf 1117002667811340360)) (node (node (lf 12013756563) (lf 7231844327605877866504) (lf 12013756563) (lf 12013756563)) (lf 136901614297241) (lf 9372026984762097385646) (lf 125354526933016)) (node (node (lf 2214846487) (lf 7305586274501646270484) (lf 2214846487) (lf 2214846487)) (lf 1017924579749298371) (lf 3162395) (lf 1080966176693944364)) (node (node (lf 10847144907794593103878) (lf 8781442900588476366880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14966989007) (lf 3424633) (lf 17047175244)))) (node (node (node (node (lf 1335429) (lf 12885688384) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 7674737338654227218470) (lf 828759099600830600) (lf 828759099600830600)) (lf 131955422773448) (lf 1026904284635267083)) (node (node (lf 1187979) (lf 118756651761676) (lf 1187979) (lf 1187979)) (lf 132504104607889) (lf 16040911047) (lf 1117024658043895920)) (node (node (lf 12282175639) (lf 1071957875511640072) (lf 12282175639) (lf 12282175639)) (lf 35738356211759) (lf 16577781943) (lf 864791188308672540)) (node (node (lf 53328528777241) (lf 7674701299961603538964) (lf 53328528777241) (lf 53328528777241)) (lf 13893165251) (lf 3309873) (lf 139649520238636))) (node (node (node (lf 2483134469) (lf 125357748158536) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 909834889216999492) (lf 26941055131685) (lf 26941055131685)) (lf 135254830153926) (lf 102266661404683)) (node (node (lf 1140957193) (lf 828739306377019400) (lf 1140957193) (lf 1140957193)) (lf 101167217918116) (lf 2040009) (lf 98966247473176)) (node (node (lf 88520954929301) (lf 7305577262904345001996) (lf 88520954929301) (lf 88520954929301)) (lf 140200551833775) (lf 3195139) (lf 128656282812444)) (node (node (lf 15235063971) (lf 7231916392896497319958) (lf 15235063971) (lf 15235063971)) (lf 114912455614601) (lf 3293511) (lf 98962489573428))) (node (node (node (lf 581639) (lf 15301640288) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 7969930297422576746566) (lf 4228259887) (lf 4228259887)) (lf 16711884953) (lf 900825487650652224)) (node (node (lf 11879587985) (lf 7231799291609604079624) (lf 11879587985) (lf 11879587985)) (lf 9076653869361651925158) (lf 140203907735783) (lf 1144019868669444120)) (node (node (lf 102265185853578) (lf 7305631306099873546252) (lf 102265185853578) (lf 102265185853578)) (lf 106115624272032) (lf 3162383) (lf 17046437916)) (node (node (lf 12148121765) (lf 7674566195271317061658) (lf 12148121765) (lf 12148121765)) (lf 42336231399437) (lf 3457383) (lf 12886425664))) (node (node (node (lf 1155211) (lf 128658162090080) (lf 1155211) (lf 1155211)) (lf 11216124826914795126800) (lf 15504007331) (lf 15301640199)) (node (node (lf 29139004497941) (lf 8781370829800298774536) (lf 29139004497941) (lf 29139004497941)) (lf 16711622837) (lf 202317723467824) (lf 1026904284635856920)) (node (node (lf 6375596059) (lf 828747003763834900) (lf 6375596059) (lf 6375596059)) (lf 55530505150469) (lf 3440925) (lf 105564659515436)) (node (node (lf 15503646887) (lf 972878685319921696) (lf 15503646887) (lf 15503646887)) (lf 16040714443) (lf 3539321) (lf 16107651184)))) (node (node (node (node (lf 1597575) (lf 136352327729216) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 882806693846089776) (lf 102816082665643) (lf 102816082665643)) (lf 1080978823360086160) (lf 139648178380824)) (node (node (lf 1695889) (lf 108862389141536) (lf 1695889) (lf 1695889)) (lf 12148170899) (lf 135805189808295) (lf 128653061226520)) (node (node (lf 6715326495144419672198) (lf 7453367386077380771848) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691405495) (lf 3080313) (lf 12482871324)) (node (node (lf 106113677910169) (lf 7674737328758622568468) (lf 106113677910169) (lf 106113677910169)) (lf 44535120453701) (lf 3522869) (lf 100067638165556))) (node (node (node (lf 11074084997) (lf 17047289928) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458404) (lf 936857586492899398) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 135254830006422) (lf 1080962874132037643)) (node (node (lf 3288473609) (lf 7674476113383164837896) (lf 3288473609) (lf 3288473609)) (lf 1499191) (lf 129207851638955) (lf 7084369463003828371480)) (node (node (lf 119309428007061) (lf 7231799293808627335180) (lf 119309428007061) (lf 119309428007061)) (lf 9371810785588483047582) (lf 3293443) (lf 15704096796)) (node (node (lf 12013887651) (lf 891813891356016662) (lf 12013887651) (lf 12013887651)) (lf 13490495625) (lf 3178833) (lf 12080382004))) (node (node (node (lf 1630343) (lf 2080864) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 139652943691934) (lf 109960491532360)) (node (node (lf 1543675923) (lf 5903651732698609958920) (lf 1543675923) (lf 1543675923)) (lf 9076653868811560468630) (lf 140203773485263) (lf 1053952274168610840)) (node (node (lf 18143888236557) (lf 882806691430170636) (lf 18143888236557) (lf 18143888236557)) (lf 4765294659) (lf 3293455) (lf 810742496027377708)) (node (node (lf 15369412773) (lf 7305649331493499338784) (lf 15369412773) (lf 15369412773)) (lf 5436465227) (lf 3441009) (lf 1026930678686318664))) (node (node (node (lf 1155085) (lf 139653682069604) (lf 1155085) (lf 1155085)) (lf 106114751783085) (lf 1876069) (lf 16643981323)) (node (node (lf 12147925139) (lf 7674593206973476683784) (lf 12147925139) (lf 12147925139)) (lf 16711622809) (lf 132507124760752) (lf 1053967667331629080)) (node (node (lf 10805829787) (lf 7969687075554907602964) (lf 10805829787) (lf 10805829787)) (lf 15369576645) (lf 3162407) (lf 11543347244)) (node (node (lf 1368229) (lf 8781532972581023940640) (lf 1368229) (lf 1368229)) (lf 1712209) (lf 3383707) (lf 128658162794596)))) (node (node (node (node (lf 1597587) (lf 139650862415936) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 7969876242132420296752) (lf 129205167038635) (lf 129205167038635)) (lf 14564237461) (lf 109960223064092)) (node (node (lf 1302663) (lf 12349423658) (lf 1302663) (lf 1302663)) (lf 12550824099) (lf 2040039) (lf 837764098891808792)) (node (node (lf 48929945346069) (lf 8781532959386884407304) (lf 48929945346069) (lf 48929945346069)) (lf 106115691372719) (lf 136905708208312) (lf 136351925075996)) (node (node (lf 105563922088088) (lf 8191291198819703324692) (lf 105563922088088) (lf 105563922088088)) (lf 44535120453641) (lf 3350935) (lf 1026922981702271028))) (node (node (node (lf 11074183301) (lf 786508) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 936859785516154954) (lf 97318390292621) (lf 97318390292621)) (lf 66526963769369) (lf 109963646132296)) (node (node (lf 5436219409) (lf 828743704423596040) (lf 5436219409) (lf 5436219409)) (lf 105015777091763) (lf 129207784521898) (lf 12483493912)) (node (node (lf 7969822190145161576596) (lf 828747003226963980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 175926223028272) (lf 3482023) (lf 15301640220)) (node (node (lf 29140078338083) (lf 7453367393773962166294) (lf 29140078338083) (lf 29140078338083)) (lf 1663051) (lf 3490145) (lf 136351522422836))) (node (node (node (lf 9740205143287027277830) (lf 17047519332) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 16040468655) (lf 1585320401457250336) (lf 13422911560)) (node (node (lf 10403094675) (lf 6051252706886319079432) (lf 10403094675) (lf 10403094675)) (lf 106115288719513) (lf 9372026984762366017742) (lf 1026904284635693080)) (node (node (lf 1279039888305635348) (lf 7674737324360576057356) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 15235326147) (lf 3211543) (lf 12483657772)) (node (node (lf 125905692565637) (lf 7453232291282698944544) (lf 125905692565637) (lf 125905692565637)) (lf 7449731143) (lf 3539313) (lf 12483035212))) (node (node (node (lf 81000833945388945089052676) (lf 81372987424776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12953460909) (lf 195719848296484) (lf 17046757472)) (node (node (lf 12147925125) (lf 7305703361494888349704) (lf 12147925125) (lf 12147925125)) (lf 105015911211163) (lf 16510632114) (lf 1144050654995480600)) (node (node (lf 10671579287) (lf 7674566191972782178324) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 3309867) (lf 139649520074796)) (node (node (lf 12416589989) (lf 7674737337554715590692) (lf 12416589989) (lf 12416589989)) (lf 53331750395977) (lf 83571943637016) (lf 17047568570))))))
set_option maxRecDepth 524288 in
private def p16390 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x98c05541a98352084a58ec04300452a9e236850f09fd25b6553826e87d70fac58e45d392d625b42128966820f059c2e98106965f0bfc52a4b2d862e0a641814b2b84ba0ce2594c5c508f52c9e13f8352964b073c1574b2381fa0bac1584b2181be054a58fc263066d2c761b083929637140c28f4b198b2e0a9258bc4fd09092c5614983089627171423c4b1185260aca587c2eb05692c36288843696170ddc2114b0983ae0ad2583c511021e0b42582c21f06112c0e23284b896031444087844708652bfe23084198832146257ec26306692bee1b4847895f311a4233802295ef134c0554af58a322bce55c834095e309b411c4aef843e12ea576c21f06052bae0d5822495d309fc1a64ae784d6062c1a84ae580d2019c571c19102c12ace13182ff15652b86284852c95bf01bc06180aa95bb00f404345ad8b5a012256dc46b09710c4e2b3831295b300cc0434ad78a12149a081c1710572040a54ac47315292b5623a84fe95a70d8c27f459f8b3e0e021f2c3e507252b462688524959f0a441574acd87560e4a0c3c187022d2b2e26484bc959306241994ac785320c22562c31b01550b2e16582c509fd2b0e23284be955f2abc0ca4abf87a201fa554c3e508212a860638086953f00841be45b78a9e16da2e8c26909cd15662e885588bab08b4042457b835215ea02fc5d500bd151e2a3804895070fcc1ad83928af715ec10a45f78a1214922fac1850be7037408b45f18a4609a419b45e180b217062a1855d0b81176e068819c86bf0d7c27f45d58a8617462ae81048b9f034420842d58a220b5a166c2cd09f60b521c1caa90705124602b84908263095409845c182ce2a7a001c167000501760338abe8093012402e40598092016202dc04900b5079602681e48103019c040414780d2051a0a4c06902910e0e027838280fb019c03e4381809e0e021c2c04f070904260258108820b012c08241078096041a081c04b020501fe033807e842b01ac10a45b38bea16ca2c0c5f50b0115b62fa856c8a631784298454f8be2153a2d4c5f10ba1169e2d485a68b2f16a42cb45bf8b8216fa2dac5c10b6915c62e085708b9b176c2e745c78bb6171a2ddc5f70b9916ae2dd85d48a5f17cc29745758be616aa29dc5f30ae9001e29d80068a6f14dc00345358a6a001a298c531000d14be2978006836b140c0da4a8180e62a0a53fc07314fd29560398a8081c300fc07043c380ea0f0a044c06f01110f1e03a83c683e301540f8422b80e608aa111c073044508960398224844f01cc113422980e608a21c9c0570725045e029811680cb0144032408780de021a042c06f01090536038814c82a301c40a8417980aa2952097c17900a604bc5504a9588e2008a2c2c5db0b0917a605b8a948b3b132429545678b7616722a5c54b0be2159a2bcc0070bd215e22aac38d0869079e02681e6811b15540464ac184f602aa2d6c5ad0a85177e2ef85a90b4e0d0a12dc07304b602aa1e2c07507890f26067819c82db01d41e4413182da01a4098400185720002098c0db057204c255fc025010116de2db840c953f012409081048a9f153c04645b1809216c22c6c5470b19017e024805e8b6300a402c4003824202d41268001809200042dd857903ca00140018a9e800301242a48565000115fe2dd857e8b3f167c2d845518aa2023255ecab906852aee12e8334842701ac1094ab98bce168a2f4c5bb0a6d179e2f485e68aaf155c0464ab785ba0d3255ac1f3059d2ace0c0833895630fd422b457b8be215ea557c5730a8f17842a34a95809a2aba098c04b0261158605383388aa70a94299ca950a2d04c604685530a6615840844035806a04c2557c02700b115362f9854c8b131624137457d8be615f2556c0b1046609ba555c55301192aa62bc85bb0b5d000602c800102052a9e2a685f30b152a9603a83e30155174e2e9808c8b1f163c0464aa38bc215822e9c5610bc2154a2c7c5550ac6040a29cc5390b1d15762f8855c8ad7174c2b545778be215da2b4c5f30ad116b62f885ac829f01c40a74aa181ba045a54fc10300b215742f885428ab717cc2ad4a9d8a7215e22c4c08d0b1217c42a74a9b84060d4a538c0930bb3025419c453f8a7e17622cdc1d714e1054e03881528a8315042cd41b5888a147a0d9c1b3036a13fa54cc18f08b92a5e08782d2952b17942c8c5f50b2114f62f3853d0b460cfa549c29105612a460d780228b3317dc2cc4a8f83220d02546c29301fa0ac2545c2f30a3d2a262808526950f0c14183829f0449164e2b7828f8bd2164a13ec28f04fa02aa542c01d003e11d2541c1b904ca0892540c263044529fe130822494fb145422d84198bce17a42de440f881e025c20c4a7b835a06ac1844a79860a0c2403981ab04c6089253bc31d060929d60cf819d02f60d32070c2ab01c2040252ec36114b929ce03a83eb06c20f22538c2e9055d29be09780dd020129b613785770be21622535c097014e0672533ca67086904c602880c9026201922b1c5d30ac512461c9848d092213fa534c293055d299e0be850908ad299604e80a3004506be0d681af09fd298e27c8432834b024404f81a0833f0694049819e94c3140428f4a5f814a068252ec07507d60f0a1d7c05107ca0ebc1c94a5b8a2e296623d85e50b8b17d42e24a5784da13ba52ac1b104c207c211bc26d046d) (q (ReplayFast.packedGroup 6 0x234408f816b116615660488009010d05ae028805700a6234406b861711ba05ac2ac86108c2f027c009814c8c2300b40ac80f0816700c405940018142184430b8639083a000243fc05700a21a4647388eb072e23a2345c05300a2233c33fc39711a518e60288b6f1189185e051861701220e5420846178c720e9430b800100ae10744cb4655824218f655780588c73015c3088617000210744c84617873e0e6c30883950cc22292308c41b000118260d381e48bab13ec21b400180021144598455d80ae15742e9c5d307420e7c52045d39472172e1d48a368b63174c209457b8d1e09b432a455d80ae0144483890b073a2422299c413002e00242e944c58a660a9a203c925079e22da09dc9ed073e27aa09bc9f1073e27ca000c137083a000409d425780ae015450885cb141d08c650083a913fd04ee5bc867e826f04dc02b8051118602844cb83a91332106c5b7413790fe0e7c00083950cc2267c1d0839f013e024402a805312d226344c2899d026e182c090897f03460d1416e898f057218f209bc13b05e2082409b898683cf17ac28a413388622de422b41078a321852001c4f908690006000800301430e54330400380ba0144442400183ce107402e8001074229f4528800280032944000843b00072de43484001820e079c02e839514a2028c04f809100ae293c20b816f09ea294c5128a7d040a1294500800113f604cc0ce40018052015c02a8a11016e095c02989c50142027c0908167000618540008059056e0bc41768a450a861a2c2bd86390666087c50a41e783ce015c44841e780ba0e541cd83a10cc2265420d899c827708144c1413780aa261412680b7034e014c4b4809f026225fc55f8167000616c400082b70a86263c2bb85f103ce121c4d04131813e0244262410780ba0e540518091020e10444c6410780ba04c402e839501460244083805700ba0e5405180910742104451b4131872a015c20f86610205041e2088a40820728dc067c39b1461017602b80510262041c48383a9145a28e402e841f131501760838057026201444838053136e015450283ff080e101404f80eb023a035c30485430a8a15242ae854d0a72040c515805d12b208c409b80cf027504de098805100ae041c4838053136e047409b423180ae015450280910012286412685d504dd01760288057120e009c04f801500fe01740ad8159045a27ac4ea8b2f019e284c1188a188c13014402b8907004e014c4db811d00b117e62fc89cd02b2253a2fcc15b02aa250a2e9c4a506f9041e44183a5075204c402b8053020e04642e985f916da107c4de812113e1174e0988883020e014c1d485d30c1204642fc45d3824e04842e9460980ae014c4d3811d12f917e604f809103390fe6589851a820f220c1d48107026e028c02b805300a2111c4948a67027904de1ff8608820f220c1d283a902620fe4203840514a204dc30a86110a3617b42df845d0bf20fdc02b805500a6011c46b841f149626f4505810714862dec30b41078572095408348d796f2185a09bc057026e04cc4fd805700aa284402989c50142027c5bc8b670a22235c17883371489220e02b813100a2220a262c139034504c61cb839f07f2101c20280a3013e01440098b77123a115c098814d11b504c60288053119e0154479804700d205ac09889110a46247c12b848709892dde1ce841b12522de45bb4b7b8a46082427b4b798a122d9a5bbc0a3013e115a46bc047057209542fd81068c7318ac31c81c30d0922ee2f288ad8b220a9243fc05110fd22a645588bd1152055c45d48ab915622b40ac88d69157056c0aa88aa96eb28b44834b73850e0d4a5b8c051120926d61d2811d13692dbe02b8b6f073e0e944c84b6f80ae0144460c8c3072e2302528c44516d528b61cf83a5145924a602b805112520e7c5284b6d80ae014c1cf89c5024227ea5b5c50316cd172e02b805500a20e741d488f488f7172c23d4b698b1a09ba5b3c05700a610d25a6c90b024623324dcc11d1371198604880a30821193e33086070326193a55fc121024e25a24fbc28f0b79276e58b82ae8a9727dc4ed848713e105be05180911699051e2888ad2816702cc0b78159157e152c0a34b65834e16e612b81e68a8f151c2dc4033806603040324b6394ca0e4a5b0c3f307252d7e1ae83c2819f033c5aec3470341051e06c8159028d2d6e285852696b3012c0b9855686cb0d9427f4b1396261792267c4cf0a0e149228fc51109fd141628282e50a3d2d5e28583230a512d561b6847896a7171c23d45c982f6084a2dac5b50b912c66288842e947b0a5c07b82b2946b00f4044490f946a243c1cd8a3c8b972c642e54b5180de01cc0ee8248969f073c15a493d88a2117a49bcb4f127a0f2c49b4b4f879a0f3c4e04b4d89e2105a5a5c451098214aa4b7c449086524ae4bc896f02ae24aa5a4c2a70b2e2d1e2f78518963703bc15345ab8a1a1552262c4c50b56155a225c44b05ee2c6a5a2c07300de09fc1234541839e092215dc2bb0a3215042f7494782b605544a34b43899213da52cca590a292d062818b3f8896147a4a9c15912a506e60db81b909fd2cf60698414959b0d6c5664b3b819e05f40554a3394660e945204b39931a0e944c44b378356088a59ac38900452cc60298b30925b0f341e5892c966713b429f85ea9663015c218421380e6) (ReplayFast.packedGroup 6 0x174c44248b3863a0d3a2bdc57b0c5522ae2028a56914b09b419f4897863a2a1c183889184ca149a444c30303ce13fa442c31d0a51220e532809908ad11a614f846909fd21fe20183ff106520f620183ff107904e628881388bfb0c5c59685110bf920e614c832906091eae14c83290605071e0e381648def01ec44446d5837a154a364c19108b91a9658d86a48d172c6c37b467d88de13fa330c309060a098c11245498322152232ac4fd060518f603d8ae28c73143427f453d8a7a145a319c33706050c2e14c830a8b7716ec2f146178386296a308c50f05a5157e0e1855e8c1712b43d545fd816a17f22ffc07702c917f616e81388bf714341c6842e8be3140429245b5838611ea2cacb530b2911f62da847c8bd3070c15245e185320c5c182403b8076021a299c3e30a65174e27d8a768b8f074c1224195832a14a22e0c30303020532099c133086116e628484fe8b6306440c686ee87f70fec39245a98b5220e422086ee8b5310ec21f86d48b27029c19b458f83221a5a2c1c0010ccd057e075815e8afb029c08b4577957a14522b9c283049505b61f7826502d91596283849882db08ac010816c85a30b442b1c17f01c605322afc8bb0a3515762f2851688b309fc22c455b967222fa2acc023054213fa2a7c113161915261a185439572145a29dca33121514ce1f784f68a4709fc12541df83be1212270c28709ed137e0e9848489870004319445983a6092a1fdc18f0d910d26000861e82bf06440af434580c604f2130c1b104c208aa189c5010a510bd60bb81a08577074412542b9830602ba137c1830299095e17a8b3e84ab06242f8425385d22c22128c293060508c601c8aa083cf12cc54041e584ca02aa0e3c593054d06a6201845a832b13ec18141718bce145a0b7c06b00ce070c0b5c23b02cf160c14782a482730a641674133963204ba098c32316b504262248430820f0a4c182410587ea0624291845680bb01744a989d08207069c12a81e48183030456c40d788de008a05dc48f16c102d60d88a7e815f0fb422b40a189be02a4270408b843e091200acb130a2d001624385b88003011c0008005072a028c04884110836014c345839b073e2702000c047002a0014050839f0a3a000408e808d0872041c2f685bf011602ba050c0a1011a000405a811b072a028c04f8091033a104443f40b5811a000404f809100a2004c004819d0bfe053404388aa815f10e4230860a8143106c023408d888e011a045c00101ae05aa02ec15b02aa252202ac5bf08c1011e051809f00ae014c09940158002014400a804700aa047408f890a80ab011c002805300a223341d089ba808f000400a8051000a0e540298047119a0e7c33089b8808f000400a811d08360144002839516e20e5c3308908802b014400a80a10aba242400283970836241200bc5c703cd005600a80b7015e005c2ac8954802f0e540518091002e13d42094017800a0e7c02b855d0836040a00ac001004e016400a80a10836157200ac00507360154501839f1462150c2d483950146024402b8051082e05bc27484f5121e285c1ef848704a2130a002c08d002e015c1ca800100a626dc08e8661146e02e406b8055140a0144023801500ba28ec0b983d90116001450c824d0bd2150c2a7806b00ce01a4509895913aa083c1208b2e800b005c046800100a6015c4db811d01ae0e540028661146e02e402e8a3b02e60f64045809f01222d72045c05300ae26dc02a8a05008e0b345158255057217ec2c7405d811a00040298057002e26dc08e83950116198451b845100ba111c305408b811a015c00b83950cc2174a00bc08d072a028c0488057002e0024104808b016a02ec51283a90b62288a05dc0b501160004046855901760474013839500ae041412b85e90a8a14ec10282310212257c1d489608213069c00b80090466071c23b837c820b028c0488532817702dc0138057072a014c4e283a90256270c02c85490a72156449c805300ae01544d6824d0146024400b800908260df4274848304de08cc4d540b581760012045c005011a027c0488057014202d404540f184da0d0a05dc09f012202d609c819c8117022c1d483a7148d022e52483a5149d00160028057112d0016000808d004e015c02a8053024e02840848105016a022c0b38169136e26b44e189b1075202ec2f489c50a86151428e85770ab603c400281e5057619f205ac08d0002049c02b805500a602d450789c31446035c09840b5811a000409380b5004e02ec31e41058212023405a8001004e015c02981710176082408289b682e30284046800100a6015c4e180d7024e05ae05a80270bc104260008617021104c62e085e88213015c0488009010e17e2082c1670ca90236028805700a623440008907021223a40b380d7023604145518573072a198449080bd017606540ad808d116502ee22c805c811b02f4028805700a623440b380d7023604142b285390ac6015447a8091008e0024042822d026223e405d823f080a0fec47f85fd049a0232098c05100ae014c468816701ae046c082855f0afa015447a8253035102ee0488009010a08b402a805700a223d411f88ff049a02ec137410980ae01440b5892300a6234406b81310676014402b805311a20d14489817100aa23d41a488ff049a0ae408483130ac905ae028805700a6))) (q (q (ReplayFast.packedGroup 6 0x11d4542800f020128e651189bb1471136e26d8524937f24b458c811316690d3e1a7834d1392149a48bc919079a245a2d6c937137d0f8e1f183c286b30e6c2d6835896c705ec0d0809506652d760f5899c96a70b8c0f6831f1331077657c81dd09092d3606f814c9677030c58bc039010d08d60ee8235162e0aca2aac4490aa92c762648ad6904b209443f8844959b12fc1f78b5e943723ec50d83a5142d2ad610f8248953b100c2754a4d83a215ca4f7c4c90a4d268e0e7898093370a4453e82d9156a0d324cac455132d258e00f8011020124ce143834c9247246c1d28922903f11ac23284b0825b207c096423586ea0dec21089a082cf059c11a492b843e12fa0edc1db01fe0aca050c0a109ce0fbc25f40b980560e9405c492788ca1212247c48f159a02ec25883630909125e1ad8926892b125424b84fe8a43148425984fe89e7149427c84b8882f13cc20b45af837208aa243c35f16390e161c284870b5e2a745b24385890e0d5c1ef8384924f0eac05d491b924e246c1cf8a4c924f0e5c1cd89268b770a0c56c448b8a2e16ec24548cb919624aa214c42909fd04b64f788e5024a268a095c125025604b44b14931822a24b628884328a8f24b44ca43d787ae266c1e7893287af0f441e58930817302e42a383cb07ad006e00d824896630c240c08302965f060c0a740e781ce054a49ac40308c1150603780730a81017602e893483c301bc03982488037002c00d828303c12cb65868644958f01bc0398246925f01cc0388ac68bf317e4497430b80e601c4194830a963f01d403984be962b22ec3224b0d80e601c458a4b098042007c1514b0781ea042c22381408cfb141c33e4af780e601d456141df86f6077a579c21f0116031612480c5010d0c0618084fe95b3073c1224ad181da0a9a567c49909612b2618e864488fb0d1c16743d588fa0f52209c0c707c6104a09fc13d041a04fa562c45315a128561718a14945710dc219844316c1174e0be81770ba5250e18e894306262a2451588b2957f098c5644a9f86462ba223fc31d0699005e00b847e944b003c54f49f3837a296a064c0c90339272e1d28a1e93930fd451249bb8a12115429449b3830627ca4bbc511021e10d249fc21f060e0c0c073826e898f11ac26348cb92ee232c49f498185b62b3a4bbc15b127d138e05084e307ea14a24a6c2650455252e5118528928325040ac8155129925064a0815b139524be4a5892e926b24d44bb8157130125ce4b8815712f5252e4be815712e524fe4a58155127d232e0ac89c8855b2914277405b855a0d4a014c02900b5207e5a6812d024226ea395c72b025a04844d9472b9196048c48146cf8372088a34dc1b914a901fe006801f06f900be017807e857b0af440f86cf031e1caa15ec2bd0e9e063437a42bd8326064434d404b8096013415e4abd8066083a12dc31904a2096c1a64ab9821e050a557c0fd0569103605b8b6900910f5e1eb840c954726e401180f305612a860858434952f03f42268422950f14242928a8187da0f0a299c4fb0865132e29984cb0971065e0cb8321069529fe16c8a9294fb0b6456743dd850e0d421c0c04312d50d661ee8359070129de06383e3010e00441e14a6588ca12ea529c4c90975292e2278a60834f114422e400587be069c0024655887e28ea2bcc08704950e0e577821f0ca9040e0d38579020505b625a816c800b121c1c18004806f00dc5484277850a09dc0554897863a0d44142889689bb141c26e8526948b05c42eb4a43852e0ac2520caf30a2d28ee0778b489473134457b4a33840a092a515c34d144b097c59d4a23864e0c940554a1580c6043c509c449028128460898435138a10ca507c11305a5282e27d80e8940b042c0744a01924a115a263c4c7097527fe0388073061125ae03a896a8573115c15c89f383120c12492c093124927c614982b082ff115c58c40e382fe038c08b496b86ba008a46ac35d0a660f0a463c8d51302231c090896a93530a1c12548d593aa235409389a893ab046c08e88ec93a30c8449c49cd84c608aa4e2c3f1072504ee09d88e49383143c4d884fe937b0d6c5b144cd897e133411149b9852a0a5c01149b1853626c24dbc0a7072510b621684fe93630a7401149ad87ce10424d5c193134f0ffc23049a1947a0acc14a8022933f144414e84fe933b144454b4999821e0b324cbc115161926460728434904b101443f882486330c64562498f9382233c1cf89bc830f10d40c3842e931b005c5aa4987812a024c19b425d84ba0cda4c2c961055d24460fb82d291230cac44883028afb24442be427d84fa0d4a4c1c50d09fe035e23680d692d314244448ad692c3072c0ea802291ff144447f495f88a61492296c451098214b24aac36d0029237613688dc92a70bcc0da494f84da177e2ef84ee929324a419f494395120fd41894387870e0d9a49cc433086a0fc422b49298a7e1692492c0a70821247e1328ad692270e241b3491187da0f12487c3e3078917762df85dc92170c2458f830489db09b42764897863a225a47fc2e3152d23e616f8b0691eb114429448dd83260d0a46dc50911090b5608782d4816b2cb405a8139862e04e2469c0010c0d233645b830291870c141838073116d22ee0388073060d22de14f82a10045225e183830500e613ec44b457d94e60f142be84368ba7) (ReplayFast.packedGroup 6 0x418c4357800226e21a4c001136109f6000827c867f00044b0433d800222da195c00111850bce00085c88427000410942d980022b7a055c0010155008e00080228473132410f80910a49028e0de80a2846f11c42dc41a78a16069a108c22b129a098c29341a780020c8c54541a58a16266a048cacb0122294a0d1c0010a160b6208cc4fd0532095425d40a385da29a2017c02f106d027e27f808d80022a5202bc001130900be418802f1066028c4168057100a027c2d185bd011a09ac27b83f702320c3419e893d0b39046604f85a3105a015c40281190681027e01788330bce145c04f408d906200bc4198057100a2d9c19f402f80ae2014051802f0be2023441887d504da1dcc10f8aef012212f2046c02f105a015c40280a315120c3419f84e90b4a14fc41284ee805f13a4051882d00ae2014418865d0cb21f5441a808d0a2e17942f585ef0b0214fc2d3881f15de1dcc1368a5701e20cfc43f83fd081605a40c882590aa212ec2a68211046e00bc11c40a38002015c40288310cbe1f5426084d90992135c41981a3106a028c186832d015620c43ea81a50ee6087c1408245094e2b640de882f08f61e9a0d2c4ed04da25220d1c831099220cc260808c8233064439640a3906204642648833098220b402b88050faa112c3698193014624fc3b941199062132441984c10626023441a40b38656136429340a381e224a4276409f895620d2048c4711501023628b85eb0a7e015c40288310faa293c276826b0ee6087c0458ad9037a154c3d340578a1200040468835106220b402b84510faa0c7445d852713de13041fa84d91066293c28b826b0bda0d442df818b16de1174055843f03321b4a046c0010faa0c7445d82f31285015e46d87d4808f11842ee8a568013245c458400194a20002002c357000900060008443008d000633680570b06000400482f111a610fc17484c31476187a02bc001011a19b404f80910c0e067430f818f1129014e45f88d9115e2414059890c80a30e6c4fc401385262dea004c01308860022009c0090872068c08c80010ca2027c00988d300a20bbc3338349031a2bd4186863f029a041a028c1190346002402882f90a22000433384390a3217b42df81a300ae014c336864f034e10da028c51d0231002632580a303460464328805700a6014431a8b6b0c2a1a1425682090d1e0024315857b0349002608c8205041202440048578834b069439585df0b420fdc2e28afb0779192e05184a9094e160a051c0a30c6b00045bc8668814712a40518b790d0d0696328805300a209b439580f08147145c2f285c5000211e41b4865b0146024402b8051077a12b420a41a38002196c0d2811905da0bdc0298051089a04f407586750a2e17942c882a70c69050e186859c823304640a1864b0886235a0a1c64b013e02440298051089a06840a141198232027c04881a30c96014c02884430259192e000865a8b5f0c7445d888487ff288c59a43d585e22c62132c1f7159d095e25c84bf04ca1b3a01bc2630b5d005e07e897f05d603f45a780fd161e010c4e382eb151a191459184fb052e251400b82570046000401b4257964613ec12b82eb151a0dcc1ba87e10ec61f5c3fc871b146a10ec03d841b111d005e07e8b0f06d2271c1758a8d0c8a2c8c27d8257037a251400b87690c9625443ec87e50e3e0ffc03d83d4802f03f4587804305d62a343228b23052e13ec4a28017006e0dcc3ea4037804600dc0298a130c7d005e1b481bd0876005a4e3c2eb151a1fa24bfc4470845254620b8aa306e62a5a4a2c295164511a6234855892770cc44dd41599472288c56b415582aa05640ab897e82ab221c0aa8950926f149419c406d80ce01b44a2409981322c3419a45ad81f6108a26fc9370b5a24ec1e889c687df24ac1f78aee824b119426f405f824a017a17ec21f048d039e0c082fd01cd2df6238847301f52dee18e8302953f2a7c53142c98592099a1a7c185022d0b665ab832305b20d3a5bbc151029e158c00f80a7072610da5bac40309dd1126031844915712dc61ad89c495b7135456d4b6f82f626ea5b3c30d163922e61f783c28247048c45c4ac980de090a562c11301d12a7e4e28002839307240e8802295230b0421a4a4995ba090a2c7c58f10361d2c0c686f08b5f13ec2d74a47904a228207dc0f501f6008a2aac50d0aa928de5648b14882f11345b340d381a6105a4eac2dd153d25de143824485bf111c4bb419785be065a4b6c4431615248e2848ac49243031c56e403780a200da15cc3ed0571247e192891e823f047c4ea41e5897212fc1f981e49237030c56e49198186021a48ac03f15211c9e01e835d06f912d60c18b4c8163099425a8aea80fb02c44b6807c87331c9c48d83a1073a0e6448c47278e4e24541d383a31241245652383a912291c9e4918a488d972dd451b458f8b1e063c0c987268b1f163c3654b6d8b8a2d525b4c395081e229a545c2dd16690ec62818a8a81770ec405d4b6781f60de42114b338a1620e414c832905a1293e5998516948b130452249239246293a2e3c27f0b8d105e1f4841696cb12fc25c826509cd2d0621a80dd030d06ee11081ba84cf099c0f8433783020cda4cdc32313352cd61a78528910b0c741a788849633066458c42e785ce2d02522ca4509d52c66144835287730ee4207447592c6)) (q (ReplayFast.packedGroup 6 0x16443dd82a701d6145c2f285c5088e108c1b4847910b1006e039806f0036091a0f3c9ff03ce03ea119c0fd05da2d3a0f3c29f0436076e1848b31169902fe37480bf087e21420b0c21b0985041e1ba8356817f14542f285ef0b22169c05f810703b608cc3dd85150bde169c2f685bf0b1e0d04186825101e20584382878d03ce1e42128c8710ffa1d5443d81e78d920a4c12884510b72079c57042338cba07742c780f083b708cc0e781070a2a17b42df858f0aee076c5a884a906ea0dec2dd87250b7915de05f82330b1e067c02385130962110c44d42338a260be42c7865e83bb1bec58d875482c31d9436188dd0fe9041e05f85150bda16fc0838822828b2a142dc41079036163c49a880c817f12942bb881303ba14542f785a70bda16fc2c78341061a041c14980bf12d221da083c71d0fea1ffc364850911e902fe28a85ef0b4e204c2bb858f06820c341a181dd09d217b42df85e5020e0514256858f0b7602fc2f4856d165208cc0b045e98f1a269c3be41dd8aee14542f685bf0bca16443dd82a701d617a4345896d03ba16ea2f4c7bb0ee217a425288208aef204c3b1858f0aee129427485150bda16fc2f284ad0b7602fc43b8b6d109516ee34b872e8aef16ec0e785150bde169c2f685bf0a1212b40dc802f0d2e15dc1a080eb061a2c444a68ad68d2f1a5c3a589ab0e6d1d8e28a85e50b22144c3dd82a5037a127417c84ad08c51c9607585768d2b13ec331838906ad0f3622a83cc88c70a0c23145b182f2083a247cabd0495118e122824b02f22af20eec7bb14761ba20edca3d03ba121427e81da87f71a542d883fb1031068623181a0858f13ec163406d80d201b201bc2fb006d040e56684ba809b013408143f387e6123a12dcb0d04b50d660158358846b2d4411a41dd96a20772261c8bb09851a56392869503261d22352c7b301e21d5a345c51b0bca164432e86170d161d4232ec6a50e09011e02381cf0cba0bb45574633966218ca32ec047039e19745888b0d01fe0a4c3b1467d8a1a13f43fc835684eb092c12482750455197624d84a1005e117428d85e50b8a1fdc5aa87e2808f126c24e804681e70d0c3e886c48137114c30a40478136011c07987fc8137011c04d887a8c932c34149865d13e1026e02388070136011c33e88050c92199c58887fc8c932c34324409b8942011c017845d0135201e14987fc900b11b42dc409b837a296443a4099813602623fcc3910931143e148850f05b607bc1698113154e0cfa3e8c18d0e41011e02387ff161a0a4c31c846d08de1f423f2c43b08821bd22e4c1d500820ad2023c0470fda03ce58680f2808f011c28382e9165a17243f647e18cce0cfc15a4047808e2c3414986390cfa11b43e8c667162208144f84047894200bc22e87650fa21c7436187f5031a1014023445d88761104372405785da0d5c02b438d871a14345a0842288172b5c229845c80af102c00e80568c2b142430a45ff888614341c6866316820ac22bbc5190aee1794135856d0bfe092a3ecc18f08c11036126840c80fb093403e47d788aa17da0a5c179048904461508111029603a21e4c8b308fe174c1e446d7969a29e20c0c0e703022c84158466586f20dcc1ab4663852e061a0c2c189030a10c219bc29314d2198c19b8a788cc70a4c5348aeb060502fe33286631076201c05f86d6849f093c12247699242092a3b1ca3d0b451cb606182468e570dd4011471f86ea0a54333431b86720d4218cc33f162103ce176829314d227c40ea80f30b450bae175831b0632066413e469b94ca2b0c26b83c289a70a643f6432f865e134c5ad41d983ae26020e6c1d9039a008a31ec095015210522b4c4430ad210ca2dbc465133d16260c484568ad3062449c45518a222842233c191134d093e01d82468343119c54f4175812e029c0d0416590721fb206cca85133d02fe21f85190bde169c2f685bf0bca15b40c98a9908c215dc1a083d9017e05d412785890b6e154403d863d0ad2059406c81488d1f0a0c045415f820e27c40a2815e8d0f024c04b84568d0b110c21146758072092a163c2c7086d199e07f86668cdb03bc0c689788cd30df421145e196ae0fd409842d185320c5c16885e08ccf03dc011465f833e22521a4c3490a3d197607b85a28cb7063c49a465985260ba4592465188d618e22ecc17b0bb20672327c27f157a148a325c2e9169d16762b182d689e726b42ce84f2812313242848b1d0a4a1a6c048463f85e22ba231ac2d9048518ae27185268c3f141c2d7461587aa0002303c18d01e1101e4448b5a850309d414080aa879f025452f419b812e029c0cd43cd88a602aa1e5c3cf080e0f341e58956880f28bc1e8895a8013002420383cb07a222d21e7c95d147e0f3c51844db8a12114c26d4159924605622bcc50905e216ba1ffc2890af1000600083fe8b5f00042d745ad800216b22f8c00116f911a600084688bcf000448a41c98002072207dc00101f5079600081e48bbb000459a45c98002221211ac001046916f600089a083bb00040ee40d78002035a2d1c0011305168600089be82b300040ac459d80022a92243c001090d0e0600083808b0700044e0457b80022be22acc0010ab115e60008ac089df00044a544c38002233213bc00104ed11760008a2284b7000412d440b80022a8a1fec00113910fde000896a8633) (ReplayFast.packedGroup 6 0x67c15e822711c9009600f809b124a26cc02c80530861005e00b8013039607541288471003e00040cf802f02a200ac07185bb06c2022401281cb005e007c0ea82ab010a0254146822301aa13c42b04085810a1b12071c4cd09710216238812d0852107c1b380cf07821042015c471003e067c08b80a50126029c1118085097e00ac20885bb07320094155842c802f004c0e581d504a211c40eb87f30526192400b409b829a242a02cc0e30bea0c12012c1270e41005e27f85030961004e15a82af052a199c15784fd09f629a4009836104ad004e15784fb056a1074331400180b2069400b805905d200040e78025039608a400987ec804b2cb402c82e90136009209ac50909ae257a04dc5090bba0c9c19285af0136185426b8936804b0ba40128b2d000201640e581d50267110c1288695046d016600b8058825f11c425f80a106c20d7431e83bc824309fc25080db8296083a02cc025095a0ba401280010396073c0ea805914fe0ac44f8829709fa048452a822f0942174406d41218ffe04842508060824309ec2bd40618446028202dc2070779016602c800103aa072c012844300b629ac0308321033a023c22b85a080c30ba400082ab0a220d340f9847c80b70ba454d405980b2000459681cb05d2009407b87e108860e241a6805b0bea29ac533813280b3080c000c02505d20abc53e8b2d000201841dd869480030094256802505d20abc53e82950002083c250805881b715843ff400185d229f413d8025056a0abc5968a69052a09fc11184a1051213ec27e80db0bba17d400040db81421ffa000c0010716114c21b402585d2009201ac375090900960128207004a0ad401a820b06a502e605b8358816301d403783cb0cad01260c78718808f13e41b3402585d206d4024802503b212c453e82910a1e1944023868c80930ba40da804880db172c219404985d201240128b2d079e12c2024c2e900922cb41c8829f0c720a5c14a87e0809301241018b2d05d20a7c31c850d002e198c012840f056a014e20f858c8093009417480170092094c0368053096101b6535835280a70ad40ea8b2d0396192c0fb82b106ae0a5c27e84fb13e20ad400b867d00a60e0403685dd0696095c23784e480db0d5c14b834f0b79014e1c88367069a0f141a984d50bb1012600b802505d2012414a82ab041e014c02c405f81260ce202cc2670af607c2029c02500920ba407f8b2d06ae13ec07b8017081e0e440178187083e033a024c0f701fe2cb42cd85a309610096255828b004900ae53984c707d500961748025005629f4148810f00bd00ae1748353004a06641a6817b005619140ac8339045e09a42e784f680570d4c0cc834d02f62c3414982eb13e229a407c8135025e00ac024838f00ad0126218800307ea132c27086d680572aa44d68430804b00ac012841d14fd0096015841b05d20d4c237834d02f601b419c8509004a06cc2c1402585d20d34036818100560d4c0bd846f06721424024819d011e29ac2e782d909d20cec107802f03aa06bc0e7825101220484067842515a60aac029802504b6281a012c0251142286c59c824d136a0162029c053114101b6174802b083a27c2015c2e9069a0d4c0bd819d011e29ac0158a7d14fe0a4428881a300be044c28f85e706c605fa02fc511122100ae174834d06a605ec237802b067201242848a6b0b9e10cc08284f6809304bc521811680570ba44f8842105d20d4c53585cf09ee0d340bd819d011e29a40e581f70cb202b423782d909d20ba44f88a69007e17cc1e48293067603dc128814d08ae0d5418480b100da00ac024805f079620a4368843f104d017e2bb824d04e614e402f83a7075228c202fc9090746233c48e83d916b1012629d83cb105500ae0ab80b911f600ac51089af13a605cc06d805e805700ac02485450aea0f2c1b840b9943e240c51480b9144d055e0ab8233074e0ea450e423392020e8c47e41578986240a090c57d003e0f1a08dc23302421a4408d8546824f17e4454839b1282221c093815712e117a65af8b648243047409081268a8f230446243d787ae151c4c9412792f60e6c4be4121824e04844b2839b12cd172e05385f28b9305f455845bd89f619f41c88105086d16ee2e4807506ba09422c1c49d04cd096e5018a09017223c2119c98f0466160a114c2250452025405280a904b51636067802e8b0719fc468457b88de0d2a128c35704a115de2bb88f7074e28322bbc3a9074623ca050c0a10975158625d84bd00ea0232261c9cb1451089e11389ec89070e944ae4059816e09cc2c6805888f3286450b839b11f511be04a80a5033900960138025110d08ce1d2839b1385033e3658233019e2422236c46d12120e74483446d8742172a1e7c25303ae057c4ed429f89fa11b423782518cce0ac2119ca2d072e2412117c0a90ac1089e1d289e882bf120c38f82ae81af15ec1a440bf954e035c2c140a38466028c409878510a21d042a4826d094a218a051c2511026145c2f785a70bca15b411980bf01461d44437819106820c343fb82ed02bd028e05185170bde169c2f28b290eca1c743fa819106860bb41178895113e0f3c11340a38a2e17940518b28846702fc11982511026145c2f285910f760a9c07585ed0b7e02fc14f802f10a2210c3a081910876269a14fc44d1615094605f85170bca)))) (q (q (ReplayFast.packedGroup 6 0x7a445182f903f607640dd80230bd2042c0ba813e83d3106c49341d985f207ec0dd80fa83ab1fcc0e7c0a308ca16e20e5c0c5162e025411541b38b3a0c120d2c21d0205068e1af81428007123400140a58a160294198862a833b0fac5b084bc8327158c219415f87d20f9c29541598182246409e4099843e026411c4143835e2b52099c1b90421049e19284dc821b0644202843b08c1041e04a827904c6093a047c6bf0fba1c6432d87ee811b1b240c8845102860d0202cc91f166d010610f81da8027023c0324001808200044f88293164a29a40e58059020e023400941078082000453481cb161a27c40ea8293164a068c02c400180021fca07fc4f1019d03e603080a90bd1000602080010fe2111453040f3897e12e426c8b3681c725044b98886813313e452940418002010417788648093132427b8a7709710106102804900822c441498b0d01c5015e25d84bd08e20f0a024c2ef00021fc2020c2db0a120102000c0490002268c051804100ae2b6c23584d501e607e404c40f38092073c00089a30146015c24d854100821274250802f01e60abc5a784d515b611ac283824b08261c9c01c835706c212640fe80ce81e7012400089a30146010402b8adb08d613540fd80998aca0e4454340578092049c14181270092073c07982af09fa13ec5a780990002268c05185410082144c07f80f900ae041c1408455021a25bc25840ff81e601240e782af052a2d3c04c80011346028c2a080410a2603fc09984b0824f03cc02489a3039e092c0938ad8820f0f0426b84b881ef2bcc01c8ab481e703cc02480011346028c2a08193008103ce02481cf056613f427d8b110002268c051804101e613244f78a53157e1492079c0f30846110c04c8513096103ce02481cf056613f400089a30146010407984c90506235425c40f38092073c28980990566150433284b08133000402489a30146056404c80f30a82057a079c0010092268c05181590a82082456c821d01e5026611a80498092076404c40f386ea199a04cc0490002028c232815915ee010408385b8811b07dc14880010a22147c16982cf08e2044c04c833e809301240798291152626040e5808d00b206743ff808d81e601244c081cb152603dc07f82910a3e11c404681a50c89067602480f30366072c0ea81e9033a2ccc3f641e9861619120cec291033a007c12841b3930201220cec08d0a3d032e1fa8b6480930004051819d01e6032c02440fd881e291c3f440cb81fa111c15a81cb0195012600080a3033a03cc0cf88950d7e01243f440f380020b6c051804101e6067404840f385b6000407980a3008206740d941d788ba128401741b38872028c322819308460da400a87ea83270aa407b819281e70b6c00080a3033a0bb40cf81b301e61b1a0d9c5190bde169c3f787190d7e181c3af419d85262c34020819d14d2072c0ea81a3846e09420cec041040a2c445868293147a064e07f808d0b7104de1fd865e81e7202c40a880f0e46100c21f818f11360ee444c409b88760216256802e808301043f94053810a03cc0c9874c80830104252801305da026c09b80530fca00ba09bc01305de21b204dc4ad0081014e09b89f300260004176819f00a600bc15e809a826f000400982ed033e014c1fd802f040a026e020801316220834278841d0842068a029c01305de00041768041095a0814106809b00a5016633080591699038e51e80ff013d026e5888293161a28f407f8561011a088425c866706c20fdc04d892501c503ce36680850e51038e0cf802f057a01463488137074a014202cc0a5044a2cc2020c00103660164020880080b3010400982ef1006038c00980590a2e17bc2d3804102b20bb4210823501e5038e00087d3008301640ac81d71622010400084650526038c57b80f70e550166000801305de014c02c87f281e71dac13680f281c706ec11081e90c6501661498b0d033a004c1768001040a07ec5888059147a03fc04681bb0cce110c1c480e280130f5c004811d09bd07c61f58a830971067600982ef033a12c206ac0d50d3106ce00982ef00a5017602e8720834b2c343338318834727d44fe83a511d90676009800105de014c3f982930ca1041e1bd81068303028c346417f91c627941cd89e2804b239401289e882e702a42c9415983ae249a0abc095012e139a0a5c9b3096a242a071c01f086226cc137890a8027004c54680e2825f082c12540c5818a0912093c0c10b61038e00980e3039e2aba071c01301fa0ac427d8b3f1006004c07e8aaf03960004051844701970ac427e84fb084616ec12b4085831e063440e4013802612b40658207010a032c0e781cb0026000407182b101ee049c586866706e6026c04980a7082a0e2402d41278c9a199c1b985ff07120ef45a0863d09f2088c1b3812f121d038e14982ab0c9a199421140d58de6064436640cb94d2004c1578085056a03fc3228694810b110c0094053814621f2012c39b13d5004e5968025164a0a4c00987fe804b004c00087f3052627c419b80f7014a026a00bc0a30df9004e0098017039e1274231401780262c9414a8b4f01fe094427d84fd002e0092015c0cb049500965a08361071e0e445b24017802610745a740138026081c00981d50396094400b89f10002007c149809b08e201640cf8925004a10a41ad812d0da6) (q (ReplayFast.packedGroup 6 0x59428d85e5033716440cd416582ca023a0eec2f107aa18fc1a9832709b60882047c1a5027e09fc02f89d50002017428981a90452036c28d85e50b22023c0cdc19b01161c5c32a86bc811f0694289805d00be04fc4ea822901b606a413f85910a2a17b42df808f03170c74045835103ba062c1124229827e09fc02f89d5000225dc4d48179018212b4107802f05e2146c2f2859116da066c106c4c916860864063892509e506a609f827f00021eec045879c834b04fc13f805f045206943998a3b0dca0bc423f87de834b06940b2c4a102c9069609f827f00be275402e8513045206940d480db8962018c06d41a996921fa404586f101de1d2a0d2c22900be04fc4ea827f12ee26a40bc80c1095a083c01782f10a2a17942e28591054e2d5436e80ef0e6504fe10681a900be04fc11182f114b2070c3bb8a59038614540d285eb08fe14fc1358b750f0d06960d2876684470004178879d0a1216ba09fc1a905e2017c14584ad027e11fc017898d044508360d482f100be08a41198507041908ce11981a905e2017411c420d8b5e083211cc51311461134258423383520bc402f828b095a11fc0b287de845300043db422394b2070c3ae41a9835229640e1870314761a8a106c55f0ec106a602f8001027e1edc053c5150bd617b429f85bf0352029c38441a98e16083435a86ab153a06a418e8b4a841b063c49a87bc827f000428a8b13095a00bc1b6813e83ab1bbc58d874883631acc21f87c280bf017c02e885e834b100c11941418e1a022432d86b281131bbc3a48a3b0f85017e02f84a103aa08a202fc2290002017c3da8849087e10ec371882b034a068202fc14100be017428980890962069603181a501b709fc17880da834b083450a8b3b0a450226111822910ae10ec0a0802f0e8e105c044878b03861bda0a0c2290002050421f86ec82831d3c3e286f501de131202fc2290282017c43341418452050404d86170f1d050600087c50876182a02fc43902820b744d489770516022c0d2821900be108a0a0c9a9018225dc1458b731266073c1078b3b093a06c41648140845308a43f9823583be219a114c2230452157c3bf4229844608a452c81c30f261e3c383840314761aa4178823391420ee4451422994b2070c256898d0ee9089e30b8700844b106449a416582ca0fe2111c0010f8108861798634842f1be43a98b1b0f8d0846144827b146e02aa106c2e30891082e00f855084130bc430a411985f604620f4c1990695065610f893f0329057e18e821707ba174c16c84d102be13820efc21f15e6003400881df09fa170458241df92560fbc1e141cf96e624cc53580c305e5017e59d8b1700be0f720e5c09500be0d420dbc30d09820e0a0d0c6170efd05961b6802e819f2c241b240b1819e02c202ec49b00b902d6197893b015500d62548034814b00e40e5405d80ba076442184a500ba06840ec80b512da02945a68164816b129405a805d03b200d4017819f081e163c44c8401036d06860e78866806b111c01a4131888e16b206bc37b06ea035a01acb0105be043c4e281a1006902d624d80b504fe077c05a81cf00ba1ffc191850b0262097c14584e283bf073c2fe805c816b126c05a419780460e4421b40b5839e017405a824b018209140cb826103bd065e18b8ab6816b073c02e81e9032e02d4191850b069611bc252862a816b01740e781e9016a1ffa0cbc1e900ba065c191834c832f01740cb81fd888e1444087893883e30c5c4e641e985ba01720efc2dd041d0766232892706ea2bdc1bd8348839f1194493837b15ee01741ba8348836f20f443841a5850e06dc4d4897704322b74490891b01262d0c18d413f8f361eec3da8103863a2c7203bc31d06a229ac2e982d880bb01740818523018209fc24d85c702f212a403b8001041e0bc409f81a5005e10ec43941a580ba040c24d85c7094a01dc284891f0c560c74099413f8f761ba451d874080ef017408185230936171c25284a900de1194493821d03e2077c1ba8add0046025c03b8439027e17a203bc05d0206126c29180770b8e12a42528465124e087c0ef806f043a0dd40118add012e0da40f881a516ca0efc28d85e50b660f4c3f341a5883604fa081c4a5034a12a40818851087620c20d2c1030e82040c02e80010952103c3dd88511476291c17886e883371eec39b8b1b0dc1040e493837506f6040c25481d5094a249c1ba837b020612a40cd8447081e229c41288568337249c1ba837b020600043a387c110ae1954376410388ca2bdc28485b908d2073a07cc6a101de1d5a053c7ad14761b6a050c21f0205017605184650142249c1bb805d01f206dc252849b03e217a404b8add04960824105840f08da1f6a02ec0a10146119449381a503be2bdc1ba802301f206dc252849b0bd2025c0538add029e092c104820b160e066c210841b00b906de579803d156904fe28489910b7103e624d80a1014611940ef8af3124e12941bb80fd01461194493837703e202840ef837515ee1a6c10e80230002144c17c8509088e2a82050c49b094a04fc051892708ca2bdc1ba837b067a07642f480f9015206dc05041d9814604fc493837b15ee0dd419e81cf89f6119412b869b078602a4367413f8146249c1bb81cf027e075601781bb8876215a09fc0010146249c2328af70a260dd41bd81d5039e) (ReplayFast.packedGroup 6 0x6f402e41d785ba2ba20eac1bd000d034628080d0839b0b740f7864e838f142451581c5961208da016c02d006222c20d9c299036502860e980a0807300e406f8100838306f423d40c982f603220dcc40b0bed06de17f89cc8363000408041a994ba10ba07cc0f90699063e0e9805c82bf14fc52b4121820a0ae425e40e981de063c0e340a785ba2c9a052c4fd01d1018603080a511d60e7447640a5873e0e844fe406193f223a41d489fa806b018457b82dd00690186232813900c214442db812104ad01862328af705ba04e42528b53014e029424d806082432bdc25481d9039a0f040fb8af705ba129424d815f02420ffc16682dd08ca0b2c1a6415f863e0c8c23282dd0272008428f80610586057a09cc2dd062e0d340fc8138814311940508926834b0bdc525401385c206d2005c00b00250686061803a825709343044091925e0242094cb0509fa24aa091c2f1164d047e463812b0246047c09488c8824704ac09188bc83372564457839b12ad062e40487310db219b43d44165931622fc1cd898882bf074c327415594ea0d4a0a4cafd1576091a057c367015e10da071c0e30bf20e5c0aa89cf02aa251c4ba4141868e04ca09fc963084504ce396824e806b126c254803503a6193c0f681eb0b8e074c28881d905a208aa083c511020d023e14e8ac4806b029c047803482430c8408a82cc820f0a7450740f9848e092c0d581f081db0f041b9838681d70a7406e80aa81b70a6457640d1853202cc44883290c55032e2388a9e817f06e406240b385320ca457640ab83de1842053cb53064617844dd83ff03d202aa052c29b16b9024614c80be811f2c0416f83f1088e07f42c4817d133207d455c408d80e62b2203ec02d00f9022606584b880f3132458e87d7020e0cca02fc26b0daa022a026c31d0329012e1788063024100a64f98007800e017442c802903be001c02e87ea805300a4003805d10be012c02687828097012c003805d0322213a026c543068203c41868b1d10b5012e003805d0e7d00a602e800700be204200ac0a504e9001e00080151086001c00a80890c2e013414c81df0052131402580f9065201e2044c04d00be005400387a30e121ebc0c887b50a160ca42a187bb03be27bc35240798ca20b7c16a877b06fe078c245404d802a1f72014c2270e110056000801506d20db40178029098a03ac34240298f760134003802903be0ca42858299080d013e20182ac809b00a43e082350097185c3c5402980961e74003801506da0dac01784c514b607040e2871901de03b435f87e90c82190c2a482e300c614bc4408545016e00a2025c05f000e1e6438a8015098a0db407580ef0f96285435d4007800e0224000804b00be185c051804d107e013c2a4826b011e022c3ee404f8e721c5c380808b04d6293c0db853c809b017c405404b80be028c3d187af0f661c240c885170f3617bc2d3834301e209ac0458756800f017c04480010146005452d836f06d6001c28b85e30b32012c02686170382013c04680790e06077c38c40798a2e17bc2d385ed0b7e17ac29f85e50b2215b4568854903222b9454785370a6a14c4188830f0a7215ac0a48ae300f22ab41e88aab153a0f8422f408d8c2e1fa40ef8780809f1f3c0ef876e809b017c28b85ef0b4e028c3d2879d0f6e1c2c0c8834304d6022c3de80f10eb1001e02f801506da00bc52d836b06de0da4000808d012213140758007009a03bc250897f0d7101362508712800f070430b805f0146145c2f285eb0bde15b42e685a7014e1c440768ae5151e01342458489009e0f7c2cf8006814f1d6c0ef87e8812300043cb408d8f2a1c3c26280ef01d625fc35b408980be022400080a70c2e02cc048808500be145c2f785a70bda16fc051808d0d1e034438b408d8ef2023438040d18a2e17bc2d385ed0b7e028c3ef808d88760232059c05f01461db434787cc80ab17b421d8054814f028c3d187af0e120644520830d163a1ed2048c05f01461f9c0ef81a0811f185c3bb4089895a255401740778b5e1faa02fc05d00ee022402f85790fd5022603b800100ba024402e805f00ee023c13f8001014e022428c85e50bda16442df821701a2066c28c85e50b22062c05940d182821ec2053c05d00be01dc047827f12ee26a40af84ad041a1fda047c001011e02460d885170bca16440ea843f0dcd023e0008091011202cc18e85190bd614fc5a38597042e029c068808f0449034639a8a3b0dbd02ce3cf86c114761c6a048c09101370c7458e8858812302443fb408f95ce2dd203bc05f00ee023c28382f10b5e191426d8208811f023c0eb8077811e01dc21c84c501d600541b4842280ef144c02e805f00ee2754047809b01b609fc00085090f6e10fc355831d01160d44237862a813709fc02f89771352057c256820d0a1204ca03bc07700be15e404d86170ebd026e03b822300bd01de02f808f0136000409f843f00ee02cc30b86a0816710fc059831d0c2e1a9c56b8403148902ce30b869e80ef000409f843f0d6a1a4c35686030d3a1424201807b0f7604d4355831d11b602cc4dd83cd04220c741a8807701a2223209fc13f0f6d026e04d805f024f0bc4145847f0c8a248c104409b811e026c093813f8c2e1e02093c08f0136000435884410109023e09f827f00be023c09381dd035204fc0d2827f0002))) (q (q (ReplayFast.packedGroup 6 0x133c005840f016100b605382dd04fe068407c402b801200ac01682df092a23fa016cb0105be0fc40a3839280570b7c087801b001e002400285110aaa0e240a14027800211d200ec68506f20784011401b83ea00140038864802b1444089808f036e0b5a006c00d0029004608981b0801f07d4002818f10c9003600780be8013134c002c00d000a0a7400080090536004403a802306c20b7c08040118012108400284fd09720044580810500360b8c0fb89988037004400284fd097e01cc006829b053a008c48982e700122c041b383910972009c0448687162e15ca008c00d000a0a740008101001100360fa80050532002401f81f88013003400284fd14ba12e424b800d000a13f40048a5d0972004405d8422801b00240e8800c802712ec45c84be801b001414c800700561fc2004c00505360a7400481e10046004c1ad802b05be13f41fb84b9001a0a64003801b033e20d4029801c805714442228a910369006e002829b053a00240f0802300260d6c16f84fd07ee12fc25c800d003500760158007003a04ec030851d0fe100ae0698768803b00cc0158064803707340f08523034e0b7456e81cf02ad004e002829b053a00240f08023001a0764211897f088a004c14d829d03c2008c27e801b06c20e44215838f09720074013c4c907e50076003883516ca0a0c1258033010e030c05380530dfe047443c836d108d006e0f084fd06ce265c2ea82c707820a04160848e80270a640038835018a0a740a8829b03c2008c27e8511084a109c1b383ed02da006c34380650025006e0f085110fae27542938281033e014c15f824b00660092009c36707da02bc500868702fa046c04380e30d31002600284fd163e0d24004800d86e61a12004c0050026002400d842312fe111409284fd05360a74011842506ce0fb4006819f02fa069c22b400d853613f414e802306ce0a6400689950fe500361f684fd0a2208b422b8281005e00342748b43016a081402480cd03ee22744658479033601f40b2400d89fa0034132401b800a0a6c14e802309fa002428880d707ee0d6c25c841b0a0a10d408a8ab10992003626a84b08013001400482c50532144429487f2801300240098b01000a0a6c14e8023037a13f40008511125a10dc0cb844506b60d841c781e5097212fc056823d048200345b2801b03ee07aa00dc4e9053208b416182bf15fa032444e833b04fa173c01783cb0ab6286c013824d04e2162c2a6808112ae120c457400d960214442648b570a52103c0cf82bf11960f2c38485530e750026580800505360a7401181bd0532000404981151262265c032803b087211141ad836112762494006884d00121bfa009c005053a0a6c14c851100e2004c0c181151262065c22181e88027001414e829902a5003628d85e50b220a943d040058a3e19442398471002600b4221800513fe2c14059821f01b62cc40ce800d004602a42a7400d801a0532002c005005a1114221801d0a3e1944000851103d2023c0e8847108ca11cc011801b096100160168443003a194428881e1000a027c0478af303d1001601684450886010c009801d0a3e19440008039033e0014019812e800b001c41a805308e201140028245033a014427a840e800b11c411684b3096e08fc00284f7103d0016003886100a6103c1f284e9000a07ec012818a800b0adc2a58005106a237c1cd89d6800b00f400289d913be02e44ee4005808227944f3817f0009010605b824d14da04aa01ec8e111ce23bc1c288e880731114221803d0072092a016c01d0a3e11c42398511084600b4089804103c2008c1bc803d149a141440f4041890e080c563402d803a004c021819f0846147c23884730a2210d4496802d075a03541bc811f013e010418586be8087007428f810f088e285401640138a22004c08788f9088e27544e84013803a147c23884650026108c06c80430cd2035409040d9803a004c211851103c2036406a8379013d0366009865104160362009c6510a3e1194009844302aa062416e827f0a4609140e784b083130b740fb810682ab147c23880d9024309fc56381c881b314440f0809f05ba09fc291808302a900e6141881e803b1444000851f08e611c406c801d0072048401181e103fe07cc4ce8100824300fc0fa81f8803b2b1c07d801c81b3147c089841d005a03640eb8511064615a206cc51f083a10842328002807327fc582821f01f6037c01c85e7049102a6054821f024102a60c4833501521622020c883013d007656389630bce19d40804003853a147c2118113125a144421a83f103ea007400c801f0262000c24883b301b201040fe819f03f6082609686be83fb041c10281f9800e1fc20fac4450a0903561da8511022606e2029c05301a903ae16e80ea83730eac21a41ad812e142427781b909b20f32064c34d01920d4a0d5c1ad0356170453d4187887a10143ec406d80da108c0c381fd00fe28940fc406d80da2d020c3c187086a03940fa41f983f226f20fac01f001a07d421141fd884610d45b8843280db258c1c989c500d907e60068011136e045a0fac4ff090219a20f8c01d001a2a142ac41ed80521fea0f5c205059904764d288e7023a25ea04bc097013a135c0dc40cb80020be205ac923016900b623580ca804f009c01641978a1a065a0f4cb2f16ed078e221838c83bb) (ReplayFast.packedGroup 6 0x540338629004203a43004021802a007433b82f7149618b200ec01b0cee019c035801d05ee008457885870ae22b945258680804319dc01084ab0cf5008600d81910cee007417b800f00d2019c44a888b1126030c17a401d8002008c00e86af0c2605bc252860e803b000433b80210039008e00d806700d62bc42c385850ae2169457286070c19008600d806900ce0634077815d003f15bc1478b1a803b12ac31b401b8002186c007861d002a1864033806b003605ac136862303861294310401b802a1864000861b0cee019c03581670386129c31040158cee005433c4019889619da007c9530ced0036275852d08b5002e572861a800b003c5a281ad050a001404182ba800b000c0078017001a025c00283c315b60054005869b159612c2006c0010389002e00c800f168a06b40058097002e005400280030786008c56d801d1606003400d401d8002041429080e5038d006e56d8285160612e400d824b018e2d0c258401b850a024c1028b270bb62d0c40f4019801e2d1404b850915ae26ec26c82770bba0d4416c8a32802f003c026800f002a001404c80170032207c2dc4019801e039c0ca40178006003c00b84470032087c2848b0502520c1c52e8119086d006610f8563160a0c1c150832d022d005e0078003043e142409a819500ae09540c981a90251005600180050029003e0028003001e00562538011888a1424000844b093e01b2007c865000e074c432802910b1003600f807f0261001600284af001a0026014886c800b003425780050052002402687f0801300340148008801b00341bb885f000a003c0068377009a1faa007c00d06ee2162002c4af000a000c065800d06ee04dc2578029000a067c02980050006032c44a400d80021a140028443001a00fc08080dd01be258c0078003095e032c0cf80e103c612a400a83e300220ebc5a084310a12052c0f68802802b0034221805b0766110c006805b14ba1a14002803f0202037406f800f000612bc065819f002304b400b81290d7d003e0008685000a110c006803f020212a4070800303c6003c0a2804d07621fc401487ea801f00341028685000a003401f810101be003c070800306a60d342ec8b0510cd003e13f86850886001400680e1047a076c100803f0006067c25780cb0002040406e8208801b12bc0018005001a001c0cf80cb00a62252006c27f000e1a14001800503c6110c122824b02f20304107800f0762003407b87f0801b092c59d800707622c5c0498b4d001a225c43e400f895e032a006c24b001a2c5c59d8509039500160028015158e110c342800f002203d454b8417000600640258123039229bc1c4804708690066225800f0006004a00ac00f0006112c13f801381462192008c90f14ba018c1de400f895a003a005c0210015003e00a80050886003c00585ac801f018c002844307121a142f880ed152e000c1de8231167a0bf458485b90fe5001620b844306e60014007842100160044009801902ea0eac533401988860d12008c10b0ac6008c1fb80108027110c2fd8019000a0dcc53181090a66004c52e838b0b72086427384b88033001400a8373000a002c21084170886008c085834506e6105c002800b0046042c210800f0886000c0ba8b5f0032087c03c801b097217241d581088037298c59780a4803312fc02b813307fa298a005c473001500560388075002304a4322400f8c7e00140018b450246246c0bd83470282066417e8219035a0ce2005c21d002500163f68443001e002c0028373082e22ec195833d0ac6079c0ac8522801f00141b98417001e05843f6400f80160dcc20b84430842031400e810b0022003c0ba8344802309d4115809515b9003e08581e1082e110c08881590502092a005c00506e60ddc20b8443162a002c195833d0ac6003c2d5814510cd002e0028b1506e6105c221800b035e008c08581b88017110c005810b01ea282c597814f021205dc1d6813c8017001458a8373039100161b98377000600140008509001606bc2578011003212840a182a3063a0602008c00500160ddc28481af00c60dcc2218003039203ec0858b070b5604f417881f116c5002e0038009895e2192002c44300060eac0c28009001608bc002400b86e6110c1d581850012002c001801500e6023413f8010802b0dcc20b80fb04360312008c98704ba2922005c417000607840628ab3006e098c19c821b140a008a004c443075606141b9841700060edc0088457001202741178b070015004622183ab021210bc27d810b06e6105c00786450391003e4ff800b8356008a004c45705e205ca002ca7116562b7410982428007006c0028009001e00ac001800b0a2212840d1400b8d0a00fc28f8027088600442d54003800600ac00d800f03ea002400285110016147c0a181a306c600540008475027e081c0cf8511045a07dc258820305a622742748427004a0af401780ff0a49009601289e911ca25e44f0803108190056102801a8017006c002802c8007006c0e88009154e003c1be802b001610740d880eb0005002e0048aa7000a144400d81af001601bc120803b0046024c047814f0f56219a005c005003600b40048aa7001e0df421181ef0a2206bc00581ff158e091c00a802280170024553800f06fa07bc015851101560b3c08381150856109c2d180910292)) (q (ReplayFast.packedGroup 5 0x145c2f785a70bd614fc15b8a5709da03c445288ab07b6102412c8169062a19ac005400592a6008400281390fe10016004802112a6007442e80010f7e001400c401d92a60084423802112a600743c4874500021efc03d885501d21bac1788023001100764a980210e8a00043df801d001e126c0e985c708b209fc0bc80c1041e0bc4375802710a900764a980310066007443440338042254c436886502061fc2018c95300421294434402180420022017c4a70e7d00b60088025894e213a003c007037a154c012402b83aa154a014c1dd0aa5009e58d89f7030d0036202800c804b00a400087b8804714242d787f0804300840c780250042017401180590a12000423280f30d3600d406740258fda008e010805d0a1208142d7402180420e5400740218042001c24e82050c3e03f2010c5130962049c28984b1000200a42d487b9005214542f285910046008436040238052026a010cb1b0e35002e2b3800b0aad007e25387b88037129c37340158022129c42d4011836a0b9423b800f072a0044004400f802a006c042800f10d1006e017801f0946007c02e81bd0002006a00fc4ad003b00a442d401b8aa61ef200ac01b003a063c00d801d002a00a442787eb1082216402f804e803b003c41a801b002a007400f81bd03be1fc200fc2a50952165442e401d801e219200dc00f003620d4254800f0f1200542da885c8037002400d801d002a007c30b802f00421304254881104da293a010c02106522d6a010c617095220443e4800b04da185c33785530a7a131428b8a4f055a06fc12c83110bca17bc1ed85810b4e03c405e85570afe0854578815b0e7d007e3b9802909521e0a00ec00f0fe200543ea84a90ebe185c3f5401b802a003c01784a900362174004801d003e1b9c1788076803f1314077873e803b1424004401b805200662da8788802b000400787bf0f4e12a401487b8801f12bc0174009801221b400784af106d003e00a800910da0bdc007844f1145002600087c10a2600242a981dd10bd005600087c1002a21b4376800f0a3217942c88b1b0e8d005622284ab10ae21ac2028b69001f003c42f81bb094e21b2007c00f0dda10f442b400f88960022005c00f0aba00642b680150002002c3db4019801e07544564015802a1794329800f0052006400e8001003e19cc026801b0c5d007e341804d0c8d007600780290d12000431d85e50037164400781dd05490066313800f005217942c0806700d608ec0de800f00ba19c200ac517001f005400780190c0a0004318801b003e005400780190c0a00043188067003603bc0348162802b005400e802100021892010c01d0036) (ReplayFast.packedGroup 4 0x30956000c252800510ba1fc40008789002e0022000c005000216d43df400580061294003400380061fbc00180050f9e002c001871903220034007801d0fe2129c3f5400d80220644007840500321fc2005c7e90007000c00580250022000a005c00300160004008801e8017002c0018009001e004400a8027034a006a001c00d000a000c009400d8002002c006886900561ef2006c005000200343d2802b102d0076202801988762bfa006c00f00320034003885d10aa064420285df04d609b43c481c10115006600087bf0f6e145c0c8840500a90036007802910aa003420280a10b4a057c3c4400d90aa064405080f10f11002e00180050e461cf43a1800d0e8a028c00381710bae028438188ab001d000e004800300160054434400b8006002c01688548017000c005800f080a0ca400c8191003a219406d894f0f11007600784050a160ca414c801115120c4c228845f0b86169c078801d10720c0c0d980d109260c0200ec4a70f0500663a2800d802200ba005c005102e004425388108007000c004800f0652145c2f685bf000a002c40a88530e8610ec23388448017003c28b85ed0b7e0014005876f0f020434381400b801e142c28b85ed0b7e17ac29f800b101e10ec006400b801e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16390 : (runProg 6 (evenMask 217) (s16390,get4 s16390 0) p16390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h94 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s16390 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5585 u29 29) u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),Z7548,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2042,Z3983⟩,⟨⟨Z270,(R u61 (R Z5991 u28 28) 61),Z270,Z270⟩,(R u84 Z1220 84),(R u116 Z2589 116),(R (R Z4671 u63 63) u112 112)⟩,⟨⟨(R Z487 u78 78),Z6834,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1490,(R u121 Z3045 121),(R (R Z4926 u78 78) u102 102)⟩,⟨⟨(R u71 Z745 71),Z7078,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1787 u43 43),Z3528,(R (R (R Z5285 u45 45) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5639 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z7709,Z1067,Z1067⟩,(R u110 (R u106 Z2180 106) 110),(R Z4099 u78 78)⟩,⟨⟨(R u71 Z328 71),(R u61 (R Z6551 u28 28) 61),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1280 121),(R u116 (R u84 Z2702 84) 116),(R Z4773 u102 102)⟩,⟨⟨Z551,Z6864,Z551,Z551⟩,Z1585,Z3255,(R (R (R Z4978 u29 29) u63 63) u78 78)⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z7166,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,Z1827,Z3615,(R (R Z5339 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5726 u45 45) u102 102) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z7759 u28 28),Z1108,Z1108⟩,Z2262,(R (R (R Z4389 u29 29) u45 45) u109 109)⟩,⟨⟨(R u71 Z361 71),Z6740,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1370,Z2825,(R Z4820 u29 29)⟩,⟨⟨Z596,Z6924,Z596,Z596⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3339,(R (R (R (R Z5032 u45 45) u53 53) u78 78) u109 109)⟩,⟨⟨Z873,Z7267,Z873,Z873⟩,Z1909,Z3763,(R (R (R Z5396 u45 45) u63 63) u109 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5830 u45 45) u109 109),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1167 71),(R (R Z2480 u46 46) u64 64),(R Z4486 u112 112)⟩,⟨⟨(R u65 Z421 65),Z6780,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1427,Z2873,(R (R Z4855 u53 53) u102 102)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7018,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u65 Z1698 65),Z3425,(R (R Z5228 u29 29) u112 112)⟩,⟨⟨Z915,(R Z7434 u28 28),Z915,Z915⟩,(R u7 Z1997 7),Z3854,(R (R Z5536 u29 29) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z7592 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2049,(R Z4006 u102 102)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R u61 Z6047 61),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R u84 Z1225 84),(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z4691 u63 63)⟩,⟨⟨(R Z519 u43 43),(R Z6843 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1498 u94 94) u125 125),(R u121 (R u107 Z3056 107) 121),(R (R Z4941 u78 78) u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z7129 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u107 Z1793 107),Z3545,(R (R Z5290 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5661 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,Z7723,Z1074,Z1074⟩,(R u107 Z2223 107),(R Z4227 u112 112)⟩,⟨⟨(R u71 Z332 71),Z6713,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1317,(R u116 (R u84 Z2708 84) 116),(R Z4783 u63 63)⟩,⟨⟨Z559,Z6878,Z559,Z559⟩,Z1592,(R (R Z3260 u125 125) u128 128),(R Z4989 u78 78)⟩,⟨⟨(R u1 Z823 1),Z7198,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1836,Z3620,Z5361⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5737 u63 63) u102 102) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7799,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u107 Z2277 107),(R Z4412 u29 29)⟩,⟨⟨(R u71 Z365 71),Z6749,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1384,Z2853,Z4832⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z6928,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,Z1649,Z3357,(R (R Z5036 u78 78) u112 112)⟩,⟨⟨(R u84 Z891 84),(R Z7297 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1923 u109 109),Z3782,(R (R Z5482 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5835 u45 45) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1175 71),(R u121 Z2542 121),(R Z4510 u63 63)⟩,⟨⟨(R Z436 u105 105),Z6786,(R Z436 u105 105),(R Z436 u105 105)⟩,(R u84 Z1431 84),Z2878,(R (R (R Z4879 u45 45) u53 53) u109 109)⟩,⟨⟨(R u7 Z713 7),Z7048,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1712,Z3443,(R Z5233 u29 29)⟩,⟨⟨(R u84 Z944 84),(R Z7445 u28 28),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u71 Z2013 71),Z3861,(R (R (R (R Z5559 u29 29) u45 45) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5626 u45 45) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z7614,Z1023,Z1023⟩,(R (R Z2078 u102 102) u112 112),Z4038⟩,⟨⟨(R u71 Z319 71),(R u61 Z6143 61),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1265 121),(R u116 Z2647 116),(R Z4730 u63 63)⟩,⟨⟨(R u107 Z532 107),Z6848,(R u107 Z532 107),(R u107 Z532 107)⟩,Z1559,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4958 u45 45) u78 78) u109 109)⟩,⟨⟨Z774,Z7145,Z774,Z774⟩,(R u107 Z1805 107),Z3564,(R (R Z5309 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5683 u45 45) u53 53) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z7743 u28 28),Z1079,Z1079⟩,(R u107 (R Z2237 u105 105) 107),Z4263⟩,⟨⟨(R u7 Z337 7),Z6723,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1337 u94 94) u122 122),(R u116 Z2713 116),(R Z4792 u112 112)⟩,⟨⟨Z583,Z6895,Z583,Z583⟩,Z1598,Z3321,(R Z5000 u78 78)⟩,⟨⟨(R u65 Z849 65),Z7241,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u116 Z1852 116),Z3651,(R Z5367 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z5819 u45 45) u53 53) u109 109) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z7827,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2401,(R (R Z4438 u45 45) u109 109)⟩,⟨⟨(R u71 Z369 71),Z6757,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1390,Z2859,(R Z4838 u102 102)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6941,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R (R Z1656 u94 94) u128 128),Z3384,(R (R Z5043 u53 53) u78 78)⟩,⟨⟨(R u84 Z902 84),Z7303,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1937,Z3818,(R (R Z5517 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5847 u53 53) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1206,(R u121 Z2550 121),(R (R Z4627 u45 45) u109 109)⟩,⟨⟨(R Z462 u42 42),(R Z6808 u28 28),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u84 Z1437 84),(R u116 Z2910 116),(R (R Z4885 u53 53) u112 112)⟩,⟨⟨(R u7 Z722 7),Z7060,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1734 u42 42),Z3456,(R Z5243 u53 53)⟩,⟨⟨Z969,Z7461,Z969,Z969⟩,(R u71 Z2021 71),Z3866,(R (R (R Z5564 u29 29) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5632 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,(R Z7690 u28 28),Z1053,Z1053⟩,(R (R Z2082 u102 102) u112 112),(R Z4055 u78 78)⟩,⟨⟨(R u71 Z324 71),(R u61 Z6331 61),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1274 121),Z2665,(R Z4749 u78 78)⟩,⟨⟨Z546,Z6858,Z546,Z546⟩,Z1581,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z4971 u29 29) u45 45) u78 78) u109 109)⟩,⟨⟨Z801,Z7154,Z801,Z801⟩,Z1820,Z3572,(R Z5327 u29 29)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5687 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7750 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2242,Z4306⟩,⟨⟨(R u7 Z341 7),Z6731,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1358,(R (R Z2766 u118 118) u125 125),Z4808⟩,⟨⟨Z591,Z6910,Z591,Z591⟩,Z1605,Z3326,(R (R Z5009 u78 78) u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z7252 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u116 Z1861 116),Z3691,(R (R Z5391 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5824 u45 45) u53 53) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1149 7),Z2463,(R (R Z4481 u45 45) u109 109)⟩,⟨⟨(R u1 Z392 1),(R Z6769 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1421,Z2866,Z4847⟩,⟨⟨Z657,(R Z6994 u28 28),Z657,Z657⟩,(R u1 Z1672 1),Z3412,(R (R Z5200 u45 45) u109 109)⟩,⟨⟨(R u84 Z906 84),Z7412,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1986 7),Z3829,(R Z5530 u29 29)⟩⟩,⟨⟨⟨Z262,(R Z5862 u63 63),Z262,Z262⟩,Z1212,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R Z4647 u45 45) u63 63) u109 109)⟩,⟨⟨Z480,Z6822,Z480,Z480⟩,Z1443,(R u121 Z2955 121),Z4891⟩,⟨⟨(R u71 Z736 71),(R Z7072 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u106 Z1753 106),Z3505,(R (R Z5261 u102 102) u112 112)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z7469,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2035,Z3895,(R Z5575 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5586 u29 29) u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z7589 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2044,Z3988⟩,⟨⟨Z285,(R u61 Z6003 61),Z285,Z285⟩,(R u84 Z1221 84),(R u116 Z2602 116),(R Z4679 u53 53)⟩,⟨⟨Z514,Z6835,Z514,Z514⟩,(R (R Z1495 u94 94) u125 125),(R u121 (R u107 Z3047 107) 121),(R (R (R Z4929 u45 45) u78 78) u109 109)⟩,⟨⟨(R u71 Z746 71),Z7090,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1788,Z3530,(R (R Z5286 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5647 u53 53),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z7713,Z1070,Z1070⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z4111 u78 78)⟩,⟨⟨(R u71 Z329 71),(R u61 (R Z6555 u28 28) 61),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1282,(R u116 Z2704 116),(R (R Z4776 u45 45) u109 109)⟩,⟨⟨Z553,Z6865,Z553,Z553⟩,Z1586,Z3257,(R (R (R Z4983 u45 45) u78 78) u109 109)⟩,⟨⟨(R Z809 u112 112),(R Z7192 u28 28),(R Z809 u112 112),(R Z809 u112 112)⟩,Z1829,Z3616,(R Z5341 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5728 u45 45) u53 53) u102 102) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),Z7769,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u107 (R u106 Z2270 106) 107),(R (R (R Z4391 u29 29) u45 45) u109 109)⟩,⟨⟨(R u71 Z362 71),Z6741,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1378,(R Z2848 u53 53),(R (R Z4822 u29 29) u53 53)⟩,⟨⟨Z597,Z6925,Z597,Z597⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3351,(R (R (R Z5033 u45 45) u78 78) u109 109)⟩,⟨⟨Z882,Z7273,Z882,Z882⟩,(R (R Z1919 u102 102) u109 109),Z3764,(R Z5397 u112 112)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5832 u45 45) u53 53) u109 109),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1169 71),(R u121 Z2535 121),(R Z4497 u53 53)⟩,⟨⟨(R u65 Z424 65),Z6782,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1428 84),Z2874,(R (R Z4858 u63 63) u102 102)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7038,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u65 Z1701 65),Z3427,(R Z5229 u29 29)⟩,⟨⟨Z917,Z7436,Z917,Z917⟩,(R u71 Z2007 71),Z3858,(R (R (R Z5538 u29 29) u53 53) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5600 u45 45) u102 102) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z7605,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2050,(R Z4022 u112 112)⟩,⟨⟨(R u7 Z314 7),(R u61 (R Z6063 u28 28) 61),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1226 84),(R (R (R Z2637 u49 49) u52 52) u59 59),(R Z4714 u53 53)⟩,⟨⟨(R u107 Z523 107),(R Z6844 u28 28),(R u107 Z523 107),(R u107 Z523 107)⟩,(R Z1499 u125 125),(R u121 Z3057 121),(R (R (R Z4944 u45 45) u78 78) u109 109)⟩,⟨⟨Z758,(R Z7130 u28 28),Z758,Z758⟩,(R u107 Z1796 107),Z3546,(R (R (R Z5291 u45 45) u63 63) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5662 u63 63) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R Z7734 u28 28),Z1075,Z1075⟩,(R u107 Z2224 107),Z4246⟩,⟨⟨(R u71 Z333 71),Z6715,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1322,(R u116 (R u84 Z2710 84) 116),(R Z4785 u29 29)⟩,⟨⟨Z561,(R Z6891 u28 28),Z561,Z561⟩,Z1594,(R (R Z3261 u125 125) u128 128),(R (R Z4990 u63 63) u78 78)⟩,⟨⟨(R u65 Z843 65),Z7208,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u116 Z1847 116),Z3633,(R Z5362 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5749 u53 53) u63 63) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7800,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u107 Z2278 107),(R Z4414 u29 29)⟩,⟨⟨(R u71 Z366 71),Z6753,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1386,Z2854,(R Z4834 u53 53)⟩,⟨⟨Z637,(R Z6936 u28 28),Z637,Z637⟩,(R Z1653 u94 94),Z3372,(R (R (R Z5038 u53 53) u78 78) u112 112)⟩,⟨⟨(R u84 Z892 84),Z7299,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1925,Z3783,(R Z5509 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5836 u45 45) u63 63) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1182,(R u121 Z2544 121),(R (R (R Z4621 u45 45) u109 109) u112 112)⟩,⟨⟨Z440,Z6788,Z440,Z440⟩,Z1432,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4881 u45 45) u109 109)⟩,⟨⟨(R u7 Z716 7),Z7049,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1718,Z3446,(R (R Z5234 u29 29) u63 63)⟩,⟨⟨(R u84 Z945 84),(R Z7446 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2016 71),Z3862,(R (R (R Z5560 u29 29) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5628 u45 45) u53 53) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1044 u29 29),(R Z7645 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2079 u102 102),Z4039⟩,⟨⟨(R u71 Z320 71),(R u61 (R Z6255 u28 28) 61),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1268 121),Z2652,(R Z4735 u78 78)⟩,⟨⟨(R u107 Z535 107),Z6849,(R u107 Z535 107),(R u107 Z535 107)⟩,(R Z1574 u29 29),Z3071,(R Z4961 u78 78)⟩,⟨⟨Z777,Z7146,Z777,Z777⟩,Z1814,Z3566,(R Z5311 u63 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5684 u45 45) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z7744 u28 28),Z1088,Z1088⟩,(R u107 (R Z2238 u105 105) 107),Z4266⟩,⟨⟨(R u7 Z338 7),Z6724,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1339 u94 94) u122 122),Z2758,Z4793⟩,⟨⟨Z584,Z6896,Z584,Z584⟩,Z1600,Z3322,(R (R (R Z5005 u78 78) u102 102) u112 112)⟩,⟨⟨(R u65 Z851 65),Z7244,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u116 Z1854 116),Z3672,(R Z5370 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5820 u45 45) u109 109) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),Z7829,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2444 107),(R (R Z4439 u45 45) u109 109)⟩,⟨⟨(R u71 Z370 71),Z6759,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1391,Z2860,(R (R Z4841 u45 45) u109 109)⟩,⟨⟨(R Z651 u109 109),Z6942,(R Z651 u109 109),(R Z651 u109 109)⟩,(R (R Z1658 u94 94) u128 128),Z3385,(R Z5044 u78 78)⟩,⟨⟨(R u84 Z903 84),Z7345,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z1949 u46 46) u54 54),Z3823,(R (R Z5520 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5849 u53 53) u63 63) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1207 u20 20),(R u121 Z2551 121),(R (R (R Z4635 u45 45) u53 53) u109 109)⟩,⟨⟨Z469,Z6810,Z469,Z469⟩,(R u84 Z1438 84),Z2914,(R Z4887 u112 112)⟩,⟨⟨(R u7 Z723 7),Z7061,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u106 Z1740 106),Z3471,(R (R Z5250 u45 45) u109 109)⟩,⟨⟨(R u84 Z997 84),Z7463,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2022 71),Z3868,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5634 u53 53) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z7692 u28 28),Z1054,Z1054⟩,(R u110 (R u106 Z2173 106) 110),(R Z4059 u78 78)⟩,⟨⟨(R u71 Z325 71),(R u61 Z6335 61),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u121 Z1276 121),(R u116 (R u84 Z2696 84) 116),(R (R Z4750 u63 63) u78 78)⟩,⟨⟨Z547,Z6859,Z547,Z547⟩,Z1582,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4973 u29 29) u78 78)⟩,⟨⟨(R Z805 u78 78),Z7158,(R Z805 u78 78),(R Z805 u78 78)⟩,Z1822,Z3579,(R (R Z5329 u29 29) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5689 u53 53) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7751 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2259,(R Z4311 u63 63)⟩,⟨⟨(R u7 Z342 7),Z6732,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2767 u118 118) u125 125),(R Z4813 u29 29)⟩,⟨⟨Z593,Z6911,Z593,Z593⟩,Z1606,Z3327,(R (R Z5010 u78 78) u102 102)⟩,⟨⟨Z859,(R Z7253 u28 28),Z859,Z859⟩,(R u116 Z1864 116),Z3756,(R (R (R Z5393 u45 45) u53 53) u109 109)⟩⟩,⟨⟨⟨Z163,(R (R Z5825 u45 45) u109 109),Z163,Z163⟩,(R u71 Z1158 71),(R (R Z2475 u46 46) u64 64),(R (R Z4482 u45 45) u109 109)⟩,⟨⟨(R u1 Z398 1),Z6771,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1422 84),Z2868,(R (R (R Z4851 u45 45) u102 102) u109 109)⟩,⟨⟨Z663,(R Z6995 u28 28),Z663,Z663⟩,(R u65 Z1689 65),Z3413,(R Z5215 u112 112)⟩,⟨⟨Z907,Z7415,Z907,Z907⟩,(R u7 Z1987 7),Z3830,(R (R Z5531 u29 29) u63 63)⟩⟩,⟨⟨⟨Z267,(R (R Z5870 u53 53) u63 63),Z267,Z267⟩,(R u84 Z1213 84),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R Z4663 u112 112)⟩,⟨⟨(R u106 Z481 106),(R Z6829 u28 28),(R u106 Z481 106),(R u106 Z481 106)⟩,Z1484,(R u121 Z2957 121),(R Z4898 u53 53)⟩,⟨⟨(R u71 Z739 71),Z7074,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u106 Z1758 106),Z3517,(R Z5263 u102 102)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z7470,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2036,Z3915,(R (R Z5576 u29 29) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5590 u45 45) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z7590 u28 28),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2047,Z3999⟩,⟨⟨(R Z294 u78 78),(R u61 Z6011 61),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1222,(R (R Z2611 u118 118) u122 122),Z4686⟩,⟨⟨(R Z515 u43 43),(R Z6840 u28 28),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z3048 121),(R (R Z4933 u53 53) u78 78)⟩,⟨⟨(R u71 Z748 71),Z7102,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1791 u43 43),Z3531,(R (R (R Z5288 u45 45) u53 53) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5655 u45 45) u102 102) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z7714,Z1072,Z1072⟩,(R u107 Z2220 107),Z4191⟩,⟨⟨(R u71 Z330 71),(R u61 Z6611 61),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u116 (R u84 Z2705 84) 116),(R Z4780 u53 53)⟩,⟨⟨Z555,Z6869,Z555,Z555⟩,Z1588,(R (R Z3258 u125 125) u128 128),(R Z4985 u78 78)⟩,⟨⟨(R (R Z810 u78 78) u112 112),Z7194,(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,Z1831,Z3617,(R (R Z5344 u45 45) u109 109)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5729 u45 45) u102 102) u109 109),Z87,Z87⟩,⟨(R (R Z1124 u94 94) u118 118),Z7778,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u107 (R u106 Z2271 106) 107),(R (R (R Z4392 u29 29) u45 45) u109 109)⟩,⟨⟨(R u71 Z363 71),Z6743,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1379,(R Z2850 u63 63),(R (R Z4825 u29 29) u63 63)⟩,⟨⟨Z599,Z6926,Z599,Z599⟩,Z1638,Z3352,(R (R (R Z5034 u45 45) u78 78) u109 109)⟩,⟨⟨Z884,Z7274,Z884,Z884⟩,(R (R Z1921 u102 102) u109 109),Z3776,(R (R Z5402 u63 63) u112 112)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5833 u45 45) u53 53) u109 109),Z189,Z189⟩,(R u71 Z1171 71),(R u121 Z2538 121),(R Z4499 u53 53)⟩,⟨⟨(R u65 Z427 65),(R Z6783 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1429 84),Z2875,(R (R (R Z4876 u45 45) u109 109) u112 112)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7045,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u65 Z1704 65),Z3428,(R (R Z5231 u29 29) u53 53)⟩,⟨⟨(R Z938 u20 20),Z7437,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u71 Z2010 71),Z3859,(R (R Z5540 u29 29) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5604 u53 53) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z7607,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z2053,(R Z4023 u112 112)⟩,⟨⟨(R u7 Z317 7),(R u61 Z6083 61),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u84 Z1227 84),(R u116 Z2642 116),(R Z4716 u53 53)⟩,⟨⟨(R u107 Z526 107),(R Z6845 u28 28),(R u107 Z526 107),(R u107 Z526 107)⟩,Z1553,(R u121 (R u107 Z3058 107) 121),(R Z4946 u78 78)⟩,⟨⟨Z770,(R Z7132 u28 28),Z770,Z770⟩,(R u107 Z1799 107),Z3547,(R (R Z5294 u53 53) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5680 u45 45) u109 109) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z7741 u28 28),Z1076,Z1076⟩,(R u107 Z2225 107),(R Z4251 u63 63)⟩,⟨⟨Z334,Z6716,Z334,Z334⟩,Z1328,(R u116 (R u84 Z2711 84) 116),(R Z4788 u102 102)⟩,⟨⟨Z564,Z6893,Z564,Z564⟩,Z1595,(R Z3263 u125 125),(R (R (R Z4994 u45 45) u78 78) u109 109)⟩,⟨⟨(R u65 Z845 65),Z7220,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1848,Z3642,(R (R (R Z5365 u45 45) u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5752 u63 63) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z7808,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u106 Z2283 106),(R (R Z4420 u29 29) u63 63)⟩,⟨⟨(R u71 Z367 71),(R Z6754 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1388,Z2855,Z4836⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z6938,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R (R Z1654 u94 94) u128 128),Z3373,(R (R Z5040 u78 78) u112 112)⟩,⟨⟨(R u84 Z894 84),Z7300,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1928,Z3784,(R (R Z5510 u29 29) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5837 u45 45) u63 63) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1197,(R u121 Z2547 121),(R (R (R Z4622 u45 45) u109 109) u112 112)⟩,⟨⟨Z446,Z6789,Z446,Z446⟩,(R u84 Z1434 84),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4882 u45 45) u63 63) u109 109)⟩,⟨⟨(R u7 Z719 7),Z7050,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1724,Z3452,(R Z5236 u102 102)⟩,⟨⟨(R u84 Z948 84),(R Z7448 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2018 71),Z3863,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5629 u45 45) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1049 u29 29) u53 53),Z7669,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R (R Z2080 u102 102) u112 112),Z4042⟩,⟨⟨(R u71 Z321 71),(R u61 (R Z6311 u28 28) 61),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1270 121),Z2655,(R Z4745 u78 78)⟩,⟨⟨(R u107 Z538 107),Z6856,(R u107 Z538 107),(R u107 Z538 107)⟩,(R (R Z1579 u29 29) u63 63),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z4966 u29 29) u78 78)⟩,⟨⟨Z780,Z7147,Z780,Z780⟩,Z1818,Z3568,Z5314⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5685 u45 45) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),(R Z7747 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u107 (R Z2239 u105 105) 107),(R (R Z4282 u45 45) u109 109)⟩,⟨⟨(R u7 Z339 7),Z6725,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1340 u94 94) u122 122),Z2761,Z4796⟩,⟨⟨Z585,Z6897,Z585,Z585⟩,Z1603,Z3323,(R (R Z5006 u78 78) u102 102)⟩,⟨⟨(R u65 Z853 65),(R Z7249 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u116 Z1858 116),Z3677,(R (R Z5372 u63 63) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5821 u45 45) u109 109) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1146 7),(R u107 Z2446 107),Z4462⟩,⟨⟨Z386,Z6760,Z386,Z386⟩,Z1392,Z2862,Z4843⟩,⟨⟨Z653,(R Z6982 u28 28),Z653,Z653⟩,Z1659,Z3386,(R (R Z5051 u53 53) u78 78)⟩,⟨⟨(R u84 Z904 84),(R Z7355 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1950 u46 46) u54 54),Z3824,(R (R (R Z5524 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5857 u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u84 Z1209 84),Z2556,(R (R Z4642 u45 45) u109 109)⟩,⟨⟨(R u106 Z470 106),Z6811,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1439,(R u116 Z2923 116),(R (R Z4888 u63 63) u112 112)⟩,⟨⟨(R u7 Z725 7),Z7063,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u106 Z1746 106),Z3489,(R Z5257 u63 63)⟩,⟨⟨(R u84 Z999 84),Z7464,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2023 71),Z3875,(R (R (R Z5568 u29 29) u53 53) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5636 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z7707,Z1056,Z1056⟩,(R u110 (R u106 Z2175 106) 110),(R Z4071 u78 78)⟩,⟨⟨(R u71 Z326 71),(R u61 (R Z6411 u28 28) 61),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1277 121),(R u116 (R u84 Z2699 84) 116),Z4768⟩,⟨⟨Z548,Z6860,Z548,Z548⟩,Z1583,(R u116 Z3117 116),(R (R (R Z4975 u29 29) u53 53) u78 78)⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z7163,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z1823,Z3611,(R (R (R Z5332 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5702 u53 53),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z7753 u28 28),Z1103,Z1103⟩,Z2260,(R Z4342 u112 112)⟩,⟨⟨(R u7 Z343 7),Z6733,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2769 u118 118) u125 125),(R (R Z4815 u29 29) u102 102)⟩,⟨⟨Z594,Z6912,Z594,Z594⟩,Z1614,Z3333,(R (R (R (R Z5029 u45 45) u78 78) u109 109) u112 112)⟩,⟨⟨Z864,Z7265,Z864,Z864⟩,Z1866,Z3760,(R (R Z5394 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5826 u45 45) u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1163 71),(R (R Z2477 u46 46) u64 64),(R (R Z4483 u45 45) u109 109)⟩,⟨⟨(R u65 Z415 65),Z6772,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1425 84),Z2869,(R (R Z4852 u102 102) u112 112)⟩,⟨⟨(R Z673 u30 30),(R Z6996 u28 28),(R Z673 u30 30),(R Z673 u30 30)⟩,(R u65 Z1692 65),Z3422,(R (R Z5224 u29 29) u102 102)⟩,⟨⟨Z908,Z7416,Z908,Z908⟩,(R u7 Z1990 7),Z3831,(R (R (R (R Z5534 u29 29) u45 45) u102 102) u109 109)⟩⟩,⟨⟨⟨Z268,(R (R Z5871 u53 53) u63 63),Z268,Z268⟩,Z1217,(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z4666 u112 112)⟩,⟨⟨(R u106 Z482 106),Z6831,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1485,(R u121 Z2962 121),(R Z4899 u53 53)⟩,⟨⟨(R u71 Z740 71),Z7075,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1761 u102 102),Z3519,(R (R Z5264 u53 53) u102 102)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z7479,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2038,(R Z3947 u112 112),(R (R Z5581 u29 29) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5594 u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z7591 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2048,Z4002⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R u61 Z6031 61),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1223,Z2632,(R Z4690 u63 63)⟩,⟨⟨(R Z518 u43 43),(R Z6841 u28 28),(R Z518 u43 43),(R Z518 u43 43)⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z3055 121),(R (R Z4936 u63 63) u78 78)⟩,⟨⟨(R u71 Z749 71),Z7123,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1792,Z3533,(R (R Z5289 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5656 u102 102) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,Z7719,Z1073,Z1073⟩,(R u107 Z2222 107),(R (R Z4223 u45 45) u109 109)⟩,⟨⟨(R u71 Z331 71),(R u61 Z6675 61),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u116 (R u84 Z2707 84) 116),Z4781⟩,⟨⟨Z557,Z6874,Z557,Z557⟩,Z1589,(R (R Z3259 u125 125) u128 128),(R (R Z4987 u53 53) u78 78)⟩,⟨⟨(R u1 Z814 1),Z7195,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1833,Z3619,(R (R Z5355 u45 45) u109 109)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5730 u45 45) u102 102) u109 109),Z88,Z88⟩,⟨(R (R Z1126 u94 94) u118 118),Z7798,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u107 (R u106 Z2272 106) 107),(R Z4399 u29 29)⟩,⟨⟨(R u71 Z364 71),Z6744,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1381,Z2852,(R (R Z4830 u45 45) u109 109)⟩,⟨⟨(R Z621 u45 45),Z6927,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1640,Z3353,(R (R (R (R Z5035 u45 45) u63 63) u78 78) u109 109)⟩,⟨⟨(R Z887 u20 20),Z7278,(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z1922 u102 102) u109 109),Z3780,Z5405⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1172 71),(R u121 Z2541 121),Z4506⟩,⟨⟨(R u65 Z430 65),Z6785,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1430,Z2876,(R (R Z4877 u45 45) u109 109)⟩,⟨⟨(R u7 Z710 7),Z7046,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1706 u105 105),Z3441,(R Z5232 u29 29)⟩,⟨⟨(R Z940 u20 20),Z7443,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2012 71),Z3860,(R (R (R Z5541 u29 29) u63 63) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5625 u45 45) u109 109) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z7613,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2077 u102 102) u112 112),Z4027⟩,⟨⟨(R u71 Z318 71),(R u61 Z6087 61),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1228,(R u116 Z2645 116),Z4722⟩,⟨⟨(R u107 Z529 107),(R Z6847 u28 28),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1558,(R u121 Z3059 121),(R Z4953 u78 78)⟩,⟨⟨Z771,Z7140,Z771,Z771⟩,(R u107 Z1802 107),Z3550,(R (R Z5297 u63 63) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5681 u45 45) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z7742 u28 28),Z1077,Z1077⟩,(R u107 (R Z2236 u105 105) 107),(R Z4259 u29 29)⟩,⟨⟨(R u7 Z335 7),(R Z6721 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1336 u94 94) u122 122),(R u116 (R u84 Z2712 84) 116),(R (R Z4791 u45 45) u109 109)⟩,⟨⟨Z573,Z6894,Z573,Z573⟩,Z1597,Z3319,(R (R Z4998 u53 53) u78 78)⟩,⟨⟨(R u65 Z847 65),Z7240,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1851,Z3649,(R (R Z5366 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5817 u45 45) u109 109) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z7823,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u106 Z2284 106),Z4422⟩,⟨⟨(R u71 Z368 71),Z6756,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1389,Z2856,(R Z4837 u63 63)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z6939,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R (R Z1655 u94 94) u128 128),Z3382,(R (R (R Z5041 u63 63) u78 78) u112 112)⟩,⟨⟨(R u84 Z901 84),Z7302,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1931,Z3789,(R (R (R Z5513 u29 29) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5839 u53 53) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1205 u20 20),(R u121 Z2548 121),(R (R Z4625 u45 45) u109 109)⟩,⟨⟨Z452,Z6792,Z452,Z452⟩,(R u84 Z1435 84),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4883 u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z7058 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1731,Z3454,(R (R Z5239 u45 45) u109 109)⟩,⟨⟨(R u84 Z952 84),(R Z7449 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2019 71),Z3864,(R (R (R Z5563 u29 29) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5630 u45 45) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,(R Z7689 u28 28),Z1051,Z1051⟩,(R Z2081 u112 112),(R Z4046 u63 63)⟩,⟨⟨(R u71 Z322 71),(R u61 Z6323 61),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1271 121),Z2659,(R (R Z4747 u53 53) u78 78)⟩,⟨⟨Z540,Z6857,Z540,Z540⟩,Z1580,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R Z4968 u29 29) u78 78) u102 102)⟩,⟨⟨Z790,Z7153,Z790,Z790⟩,Z1819,Z3570,(R (R Z5319 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5686 u45 45) u63 63) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7749 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u107 (R Z2241 u105 105) 107),Z4303⟩,⟨⟨(R u7 Z340 7),Z6726,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1341,Z2764,Z4800⟩,⟨⟨Z588,Z6909,Z588,Z588⟩,Z1604,Z3325,(R (R (R Z5008 u53 53) u78 78) u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z7250 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u116 Z1860 116),Z3689,(R (R (R Z5390 u45 45) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z5822 u45 45) u63 63) u109 109) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),(R (R Z2451 u109 109) u112 112),(R Z4472 u102 102)⟩,⟨⟨(R u1 Z389 1),Z6764,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1393,Z2865,(R Z4845 u53 53)⟩,⟨⟨Z654,(R Z6993 u28 28),Z654,Z654⟩,(R u1 Z1663 1),Z3388,(R Z5197 u102 102)⟩,⟨⟨(R u84 Z905 84),Z7404,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1981 7),Z3828,(R Z5526 u29 29)⟩⟩,⟨⟨⟨Z247,(R (R Z5859 u53 53) u63 63),Z247,Z247⟩,Z1210,Z2560,(R (R Z4643 u45 45) u109 109)⟩,⟨⟨(R u106 Z476 106),Z6813,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u84 Z1440 84),(R (R Z2928 u118 118) u128 128),(R Z4890 u53 53)⟩,⟨⟨(R u71 Z733 71),Z7064,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u106 Z1752 106),Z3498,(R (R (R Z5260 u45 45) u102 102) u109 109)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z7467,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2030,Z3881,(R (R Z5573 u29 29) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5637 u63 63) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,Z7708,Z1058,Z1058⟩,(R u106 Z2177 106),(R Z4074 u78 78)⟩,⟨⟨(R u71 Z327 71),(R u61 (R Z6455 u28 28) 61),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1279 121),(R u116 (R u84 Z2701 84) 116),(R Z4770 u29 29)⟩,⟨⟨Z550,Z6862,Z550,Z550⟩,Z1584,(R (R Z3120 u122 122) u128 128),(R (R Z4977 u29 29) u78 78)⟩,⟨⟨(R (R Z807 u78 78) u112 112),Z7164,(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,Z1825,Z3613,(R Z5334 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5725 u45 45) u102 102) u109 109) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z7754 u28 28),Z1105,Z1105⟩,Z2261,(R Z4374 u29 29)⟩,⟨⟨(R u7 Z344 7),(R Z6738 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1368,(R (R Z2770 u118 118) u125 125),(R (R (R Z4818 u29 29) u45 45) u109 109)⟩,⟨⟨Z595,(R Z6922 u28 28),Z595,Z595⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3335,(R (R (R Z5030 u45 45) u78 78) u109 109)⟩,⟨⟨Z869,Z7266,Z869,Z869⟩,Z1871,Z3762,(R (R Z5395 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5827 u45 45) u63 63) u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u71 Z1165 71),(R (R Z2478 u46 46) u64 64),(R (R Z4484 u45 45) u109 109)⟩,⟨⟨(R u65 Z418 65),Z6779,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1426,Z2872,(R Z4853 u102 102)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7017,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u65 Z1695 65),Z3424,(R (R (R Z5227 u29 29) u45 45) u109 109)⟩,⟨⟨Z909,Z7417,Z909,Z909⟩,(R u7 Z1996 7),Z3832,(R (R (R Z5535 u29 29) u102 102) u112 112)⟩⟩,⟨⟨⟨Z269,(R u61 Z5959 61),Z269,Z269⟩,(R u84 Z1219 84),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4670 u63 63) u112 112)⟩,⟨⟨(R u106 Z486 106),Z6832,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1487,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4903 u63 63)⟩,⟨⟨(R u71 Z742 71),Z7077,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1765,Z3524,(R (R Z5267 u63 63) u102 102)⟩,⟨⟨(R u84 Z1007 84),Z7547,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2041,(R Z3974 u78 78),(R (R (R Z5583 u29 29) u53 53) u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16390 ok16390)
