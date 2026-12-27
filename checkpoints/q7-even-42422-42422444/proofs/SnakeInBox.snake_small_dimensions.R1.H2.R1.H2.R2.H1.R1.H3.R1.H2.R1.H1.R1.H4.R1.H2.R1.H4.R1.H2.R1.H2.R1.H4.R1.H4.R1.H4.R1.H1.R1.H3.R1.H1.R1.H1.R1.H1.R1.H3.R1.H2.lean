import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 104458302767136) (lf 90117)) (node (lf 7046750217) (lf 8043618180232095678508) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874309) (lf 119860995244116) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 6789140484234552836104) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552966797) (lf 963872580610506763) (lf 7674674288259443916838) (lf 112711552966797)) (node (lf 1958059) (lf 9150566944242804670516) (lf 1958059) (lf 1958059)) (node (lf 5436465223) (lf 1130484879457419272) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 7231790286609372577804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279781031942) (lf 12482723864) (lf 972885277557702724) (lf 84023517546408279781031942)) (node (lf 855785096552530086) (lf 981886979388473402) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232641372183) (lf 1130534358689366042) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204511707358) (lf 7969903243938975268876) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 2214846491) (lf 819740898383806492) (lf 2214846491) (lf 2214846491)) (node (lf 139650796044470) (lf 1144034160575987776) (lf 139650796044470) (lf 139650796044470)) (node (lf 52232909938719) (lf 138001863196740) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162411) (lf 747680006213517334) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3539301) (lf 130849266532384) (lf 1089541)) (node (lf 58827831877675) (lf 112161729380396) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013001) (lf 125358687682646) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630363545429098538) (lf 7453250292487068925960) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473609) (lf 1144031961552699403) (lf 999890383721447462) (lf 3288473609)) (node (lf 12282405043) (lf 8486340043499488362550) (lf 12282405043) (lf 12282405043)) (node (lf 131955422757064) (lf 137997836943368) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007251) (lf 6125012663782550487052) (lf 2007251) (lf 2007251))) (node (node (lf 18143619751945) (lf 1117002666804314136) (lf 130849266532422) (lf 18143619751945)) (node (lf 4362543157) (lf 8634058113476532584506) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882133) (lf 1103489671851704356) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 7969687075554907602964) (lf 3514795) (lf 3514795))) (node (node (lf 10625612834976808763408) (lf 954848888547180572) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 46734412161093) (lf 1117021358502264896) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 138004682096744) (lf 6913024035) (lf 6913024035)) (node (lf 3522871) (lf 936831192845123606) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 7453277329477995986980) (lf 13221666949)) (node (lf 26941055131661) (lf 9150611975841031946284) (lf 26941055131661) (lf 26941055131661)) (node (lf 128656552321218) (lf 9150612001129799385178) (lf 128656552321218) (lf 128656552321218)) (node (lf 15906676941) (lf 8191210127429340741640) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 837755296490422296) (lf 855780693203468336) (lf 12013723795)) (node (lf 1387139475112755220) (lf 9371846809433940754486) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698602707) (lf 1130488178797658132) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 855760899175350284) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 1080983764853276696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 954873077803057216) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006221012) (lf 1130525563401519142) (lf 136354006221012) (lf 136354006221012)) (node (lf 3260687) (lf 6494001592850987663380) (lf 3260687) (lf 3260687))) (node (node (lf 3557138469) (lf 8486457122796149047324) (lf 3557138469) (lf 3557138469)) (node (lf 117111747322053) (lf 131954818023496) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603336999258325028) (lf 6493920521460625080328) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 7453232287984164061210) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1638537) (lf 3383707) (lf 936838889426518052) (lf 1638537)) (node (lf 130304007577765) (lf 1080962874132135988) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 139653681234026) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 909801898499457032) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136283283) (lf 98960341893144) (lf 909828286778523704) (lf 117110136283283)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 137998776188950) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 747674510937079820) (lf 2056379) (lf 2056379))) (node (node (lf 18143888187405) (lf 1144042956669141016) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 1144026463994478656) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 1130514568956166192) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 81370840350740) (lf 3244315) (lf 3244315))) (node (node (lf 1026919682631049348) (lf 8634112140179386712092) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98530627489893313900199942) (lf 117661435084876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 7674539163777948139528) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 792723697592205344) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 104460584468512) (lf 155659)) (node (lf 3825508361) (lf 918828887084367916) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 128657088397396) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161893) (lf 738665112659066888) (lf 7584161893) (lf 7584161893))) (node (node (lf 112161730035853) (lf 524295) (lf 8781478932684030279718) (lf 112161730035853)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1130493675550572552) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 7969660049559096819724) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117659959222418) (lf 116553870213144) (lf 8191291225207982391364) (lf 117659959222418)) (node (lf 855784546461073558) (lf 1053944574500143162) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511405016791359471638) (lf 138000520839200) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040505) (lf 936825695286984716) (lf 1040505) (lf 1040505))) (node (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 16107044928) (lf 1597507) (lf 1597507)) (node (lf 12913288357382309134366) (lf 138002265882694) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3457325) (lf 7453250300183650320406) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 747687702794911780) (lf 4630585349)) (node (lf 10994736881380184383498) (lf 117659287601196) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 118761216090248) (lf 136353804124246) (lf 118761216090248) (lf 118761216090248)) (node (lf 129207851638955) (lf 792708305905909768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 15435874315) (lf 792726999885283370) (lf 5436219409)) (node (lf 12550856883) (lf 900819985864589366) (lf 12550856883) (lf 12550856883)) (node (lf 16107839688) (lf 137998104789004) (lf 16107839688) (lf 16107839688)) (node (lf 2056371) (lf 7231817308207136849932) (lf 2056371) (lf 2056371))) (node (node (lf 31338296188937) (lf 1117004865827602456) (lf 1071971067906293840) (lf 31338296188937)) (node (lf 66524279119897) (lf 126456320278586) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426882073) (lf 1103500666968145956) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 792714901499150356) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1035913683047809052) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692805) (lf 1144050653250650176) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369789603) (lf 6124949611188743929864) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 765696601867157530) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3473779) (lf 7010591500505180471332) (lf 319495)) (node (lf 1351106279510458404) (lf 8855491092258906521644) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679437) (lf 8855491117547673960538) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 963856087935844376) (lf 909823888732012592) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 9150503894947532996662) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 1130496974890811412) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 936825693675978764) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 15435874328) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916399648939) (lf 1026930672914726976) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909840411) (lf 1130504672948715562) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 6789167512429386874900) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 9371900838335818137628) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571875973) (lf 8855464086054305038408) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260036) (lf 675614713043927048) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 765696603746287642) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 196619) (lf 6789167522324991524902) (lf 614411)) (node (lf 6936768500368374268044) (lf 9150485879449511854132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 8855473108646722584676) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 972852293282758664) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 1080962874132037656) (lf 8781623057767711047736) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 139650191573046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 137999044313114) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007277) (lf 8191120057635816423436) (lf 2007277) (lf 2007277))) (node (node (lf 86322065875085) (lf 7527046286976412385308) (lf 86322065875085) (lf 86322065875085)) (node (lf 851282596235411612) (lf 1035944469373550656) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 9224362949183415074970) (lf 1130534360165761072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 792716001010778134) (lf 3490077) (lf 3490077))) (node (node (lf 127005875298467) (lf 9372026939125384740892) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 125358016593996) (lf 1646665) (lf 1646665)) (node (lf 130857387704486) (lf 792708304429383688) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391829) (lf 828753594659684384) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 107759119400992) (lf 77978150488493595035746308)) (node (lf 7046897713) (lf 11543248940) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745161) (lf 8634103163766457532500) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 7010510420318724866056) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 253963) (lf 139646432968711) (lf 8781505954281794551846) (lf 253963)) (node (lf 7583834161) (lf 8634112153373526245428) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 1103483072902791176) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 675616912067182604) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 126450682822680) (lf 1071964470836527172) (lf 13745439023113)) (node (lf 31339772813337) (lf 109963645616186) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976631447) (lf 138002265882656) (lf 122609976631447) (lf 122609976631447)) (node (lf 991297) (lf 7674521155976508391444) (lf 991297) (lf 991297))) (node (node (lf 6375596055) (lf 837755296893321244) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1080989262411497536) (lf 13624713411) (lf 13624713411)) (node (lf 139652943790294) (lf 138004682096710) (lf 139652943790294) (lf 139652943790294)) (node (lf 3391797) (lf 7969822184643240591382) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 747687705076613156) (lf 9463472261)) (node (lf 102815948431523) (lf 8486484153190006341676) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 9371981935014948159574) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 8781442887394336833544) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3422724115) (lf 17046683655) (lf 7453340383171314171946) (lf 3422724115)) (node (lf 12550824083) (lf 981884780365217846) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1130496974353940492) (lf 6107619411) (lf 6107619411)) (node (lf 1126034062429536434) (lf 7969687071156861091852) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 84628054252200188107210772) (lf 1053958868151468056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136901614297269) (lf 139650460008506) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426767385) (lf 1130500274633703462) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 936830091722489876) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 109961632350236) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 8855392028460266979400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442819) (lf 630578719320277000) (lf 15772442819) (lf 15772442819)) (node (lf 3309887) (lf 84667093221402) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 8781478931584518651940) (lf 1677860873)) (node (lf 97318390292645) (lf 819754092523339828) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 131956697071716) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 8781532959386884407304) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801155093) (lf 1080949679992307736) (lf 7969849224932702535736) (lf 46732801155093)) (node (lf 103916265447573) (lf 117659958689846) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1130534358286712852) (lf 48933972254741) (lf 48933972254741)) (node (lf 8120901689) (lf 6272631652368769122316) (lf 8120901689) (lf 8120901689))) (node (node (lf 119857237680274) (lf 17046683672) (lf 119857237680274) (lf 119857237680274)) (node (lf 105015911211163) (lf 1117002666804314176) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 1130514568553513002) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 828743702276407316) (lf 3211543) (lf 3211543))) (node (node (lf 125906229502117) (lf 9371927859933582409756) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 9150620998433449492552) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820014244) (lf 6789077433839769534472) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 8781415875692177211418) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 94562295316491) (lf 7453277330577507614758) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 116560312827956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 8855491124144743727206) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 5682263784414951669772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087049461892) (lf 100059853537304) (lf 882809987549134910) (lf 954862087049461892)) (node (lf 101717107957927) (lf 9150639002936354357302) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1130500273828397082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941693) (lf 7453277316283856453644) (lf 1941693) (lf 1941693))) (node (node (lf 103914386137229) (lf 9371720694350722990108) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956087) (lf 14362001472) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 138001058168888) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 82470351667222) (lf 3244321) (lf 3244321))) (node (node (lf 3825524773) (lf 8633886968994110799916) (lf 3825524773) (lf 3825524773)) (node (lf 40136939708425) (lf 139651667968076) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 74771488571400) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539285) (lf 1071947978161569824) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 111057654333472) (lf 1335443)) (node (lf 10920940896786177097736) (lf 1116987273641459756) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99135754527527676485861384) (lf 119861129461846) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820872) (lf 7674593206973476683784) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2214731789) (lf 14227767307) (lf 1071947978161831974) (lf 2214731789)) (node (lf 3691421747) (lf 7896044233139708969014) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 137997836664840) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 7231799293808627335180) (lf 679987) (lf 679987))) (node (node (lf 48930482233367) (lf 139646432968728) (lf 114356189265990) (lf 48930482233367)) (node (lf 66524816023607) (lf 117660227125306) (lf 66524816023607) (lf 66524816023607)) (node (lf 122060287959190) (lf 1130494776941264932) (lf 122060287959190) (lf 122060287959190)) (node (lf 3195139) (lf 6789095454835348815892) (lf 3195139) (lf 3195139))) (node (node (lf 35736342700049) (lf 8633913981795782049820) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 1080990361923141696) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1130525566220091472) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7674728322658879438870) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 765702103586127908) (lf 10000375941)) (node (lf 129205167022243) (lf 131952938975276) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 128657491050586) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 828737105206640648) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 1080992560946429963) (lf 936842187961401386) (lf 10403094675)) (node (lf 1387139475112869924) (lf 1053942375476887606) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430150867) (lf 1130514566540247052) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 738667307118886924) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 981902372551442456) (lf 1269787) (lf 1269787)) (node (lf 16644513974) (lf 9371999934020294885434) (lf 16644513974) (lf 16644513974)) (node (lf 136903762043081) (lf 1130511269750145062) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326221) (lf 6493992585651732906004) (lf 3326221) (lf 3326221))) (node (node (lf 15235113123) (lf 9150503880653881835548) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 8855419050058031251528) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 5682263782215928414216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 7453223280784909303834) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122436) (lf 3539321) (lf 882795693897973796) (lf 1122436)) (node (lf 103915460059277) (lf 900818886352961588) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 136354877866086) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 999873890375745544) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 83418980840616371656237074) (lf 819749693805658136) (lf 972878680487936056) (lf 83418980840616371656237074)) (node (lf 9002857885867424759956) (lf 119858981978166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531272257522401300) (lf 1130496975025029142) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905573990584) (lf 6272640659568023879692) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1286173) (lf 1080990361923141656) (lf 1286173) (lf 1286173)) (node (lf 9224218816401005428890) (lf 1026932871938015296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439179) (lf 1103483075587145776) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 855765300040679444) (lf 3490073) (lf 3490073))) (node (node (lf 1026919682631049378) (lf 131951865233436) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 9150666034429723279432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273252903) (lf 7969669054559328321544) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 8191210137324945391642) (lf 3490125) (lf 3490125)))) (node (node (node (lf 81000834017453136398098442) (lf 1053936877918584843) (lf 7010591501604692099110) (lf 81000834017453136398098442)) (node (lf 1564849) (lf 117659824472116) (lf 1564849) (lf 1564849)) (node (lf 8707854109071898132620) (lf 9150666053121420951658) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 6272559594774731063308) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447000599) (lf 1080963973643681816) (lf 8191291221909447508030) (lf 47832447000599)) (node (lf 101717107859607) (lf 900822184887844922) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 137999044624410) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735103) (lf 7453340366678639755276) (lf 8523735103) (lf 8523735103))) (node (node (lf 990895282651873428) (lf 8855247889082935050268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819325111) (lf 1144031961552699456) (lf 12819325111) (lf 12819325111)) (node (lf 995415378645057692) (lf 1130517868430622782) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3260711) (lf 6789140491931134230550) (lf 3260711) (lf 3260711))) (node (node (lf 3288653833) (lf 100067101294636) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745223) (lf 9150666036628746534988) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642343) (lf 74773770272776) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490135) (lf 101159767834656) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 909831583300042784) (lf 155653)) (node (lf 3825606693) (lf 102266124582956) (lf 3825606693) (lf 3825606693)) (node (lf 44535120437257) (lf 9150566961834990714964) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274569) (lf 7010501413119470108680) (lf 7047274569) (lf 7047274569))) (node (node (lf 94568470126724) (lf 1080966172666970123) (lf 7969822193439333613606) (lf 94568470126724)) (node (lf 1564839) (lf 125356405981236) (lf 1564839) (lf 1564839)) (node (lf 6376005711) (lf 1130485978969063432) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 666609715362562060) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145171) (lf 1053944574500093976) (lf 999906875724578884) (lf 118209782145171)) (node (lf 855785096552530070) (lf 12482773050) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 65426780905495) (lf 137999715434528) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204511707326) (lf 8191264172823892541452) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 2214846487) (lf 7379517370382741323804) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 15301640256) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913288357382577635406) (lf 1130525565414785092) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3195179) (lf 747680008495218710) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3359079) (lf 6494001601647080685604) (lf 872488965)) (node (lf 58827831861283) (lf 116559775957036) (lf 58827831861283) (lf 58827831861283)) (node (lf 972891882211803272) (lf 126458199326806) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1630363545428901930) (lf 6789194527430081380360) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957257) (lf 14630469643) (lf 8781650069469870669862) (lf 5435957257)) (node (lf 12550840499) (lf 8633913996089433210934) (lf 12550840499) (lf 12550840499)) (node (lf 14027423944) (lf 1130534357481406472) (lf 14027423944) (lf 14027423944)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233365) (lf 1144024264971190296) (lf 936859780147445834) (lf 48930482233365)) (node (lf 35737953542169) (lf 8855419042361449857082) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 1130511269615927332) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 693635713455046676) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 981870486714056732) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1144042956669141056) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 972859989864153110) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 7674638258362913259556) (lf 13221798021)) (node (lf 24741897609229) (lf 8634112148975479734316) (lf 24741897609229) (lf 24741897609229)) (node (lf 128657491853515) (lf 8634112174264247173210) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906676909) (lf 855758702970912776) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 85766202163224) (lf 882802290967740464) (lf 14161207443)) (node (lf 103916265447603) (lf 7822338321638029361206) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 137998641659924) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 882782497342226444) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897477251082) (lf 1117012562409111576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 963880277192015936) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136354006221000) (lf 137999850209318) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293455) (lf 6789149498030877360148) (lf 3293455) (lf 3293455))) (node (node (lf 6778363941) (lf 8634031075386093895708) (lf 6778363941) (lf 6778363941)) (node (lf 125907840344261) (lf 136352864600136) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603338648727093284) (lf 666607516339306504) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 747682207518474266) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 112155286503435) (lf 972867686445547556) (lf 106507)) (node (lf 130304007577741) (lf 8043681235024925491252) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 136355548954736) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 7969930263337716285448) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339626117) (lf 981883680853491736) (lf 936849884542795832) (lf 99516339626117)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 1130514567211335702) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056429) (lf 6789167508031340363788) (lf 2056429) (lf 2056429))) (node (node (lf 1279039888305635348) (lf 1144046255204073496) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 981901273039798336) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1130517867491098672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 7674755343157132083220) (lf 3293467) (lf 3293467))) (node (node (lf 1368103) (lf 9371981903129110954012) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8855401037858544992332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 693629116385280008) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260753) (lf 828752495148040224) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 1071961172301299744) (lf 548875)) (node (lf 7046897701) (lf 954857684640202796) (lf 7046897701) (lf 7046897701)) (node (lf 57730333810761) (lf 131955623329876) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 8781388844198808289288) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828892453707908) (lf 524299) (lf 855775193363628070) (lf 918828892453707908)) (node (lf 4362477613) (lf 139650057355316) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 1130494775062216712) (lf 6375989319) (lf 6375989319)) (node (lf 132507124760752) (lf 8191020978444014092300) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14362787991) (lf 119852807749656) (lf 936856481612562500) (lf 14362787991)) (node (lf 1515577) (lf 1080966172667019322) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 134702522892320) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040497) (lf 999876090070286348) (lf 1040497) (lf 1040497))) (node (node (lf 4228112411) (lf 8633895967397272535068) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 16643981376) (lf 4765294659) (lf 4765294659)) (node (lf 105785658223678075989245982) (lf 138002668585030) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506477) (lf 792716004769005590) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3539303) (lf 7453232293481722200100) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 8855401020266358947884) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 972891882211803272) (lf 139652339056726) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9224444023324234498250) (lf 7453277314084833198088) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1204243) (lf 15704342539) (lf 7453313361573549899818) (lf 1204243)) (node (lf 12282388643) (lf 918834384642506806) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1103472078054785036) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 693631313126834188) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233353) (lf 981901273039798296) (lf 1071978764487688286) (lf 48930482233353)) (node (lf 4362543129) (lf 128655343566906) (lf 4362543129) (lf 4362543129)) (node (lf 66526426865737) (lf 134701181108260) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 828743699054985236) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1053928081825726492) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 112163608428616) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 6272523563778688778248) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 828746997589868570) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3506547) (lf 7453313358275015016484) (lf 581639)) (node (lf 1351106279510458380) (lf 9371999926323713490988) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 9372026973210245202010) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 7969876220142187741192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220629) (lf 10469212184) (lf 936845486496284720) (lf 1220629)) (node (lf 103915996995733) (lf 116560447045686) (lf 103915996995733) (lf 103915996995733)) (node (lf 8043744303020015894674) (lf 1130500273425743892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 972854491231813644) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073885339) (lf 15704342552) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399648923) (lf 1035937872303685696) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558297154224275530) (lf 1130507971483648042) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 7453250299084138692628) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565667) (lf 117658213859356) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 9150611991234194735176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 6051207670890045292552) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408201) (lf 7453250302382673575962) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1155085) (lf 128649974185995) (lf 6789194543922755797030) (lf 1155085)) (node (lf 8707709976289488486564) (lf 112162266251316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 9150621013826612281444) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374758) (lf 999873891047030792) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 810733704834072708) (lf 1116991671687872536) (lf 999900279326097464) (lf 810733704834072708)) (node (lf 93696104703966975552176150) (lf 9371972910223507357750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 1130493676758532122) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 765688909446594572) (lf 2007261) (lf 2007261))) (node (node (lf 121506572230805) (lf 7822194192156302082076) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 1053958868151468096) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 1103486374658949176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 828744798566613014) (lf 3522845) (lf 3522845))) (node (node (lf 15503646887) (lf 7822230229749414133804) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 128656551526476) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503999142) (lf 828737101985218568) (lf 15503999142) (lf 15503999142)) (node (lf 3424597) (lf 91264163037216) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 111055641034784) (lf 1204357)) (node (lf 7046832137) (lf 1026915279751872556) (lf 7046832137) (lf 7046832137)) (node (lf 99135754527527676485877828) (lf 8855473099850629562452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121098345) (lf 7231871349203642138632) (lf 8121098345) (lf 8121098345))) (node (node (lf 647199) (lf 13422362635) (lf 882796793409601574) (lf 647199)) (node (lf 16174686381) (lf 9150639001836842729524) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 1130504670667014152) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 6051207673089068548108) (lf 974899) (lf 974899))) (node (node (lf 48929945346069) (lf 128649974513688) (lf 111057654333510) (lf 48929945346069)) (node (lf 66524279136309) (lf 9371846811632964010042) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060287959250) (lf 138002668584992) (lf 122060287959250) (lf 122060287959250)) (node (lf 925761) (lf 675621314945531924) (lf 925761) (lf 925761))) (node (node (lf 6375858207) (lf 7527109337371195686940) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1117018059967332416) (lf 14161584323) (lf 14161584323)) (node (lf 17047478490) (lf 1130525565817438282) (lf 17047478490) (lf 17047478490)) (node (lf 3424565) (lf 828744801788035094) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 8781397866791225835556) (lf 10000343173)) (node (lf 129204227498147) (lf 8634058105779951190060) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 9150639020528540401750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 828737102924939272) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570207763) (lf 17046683659) (lf 8781505956480817807402) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 12214337590) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839151123) (lf 1130500272888872972) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 8191048000041778364428) (lf 2040053) (lf 2040053))) (node (node (lf 84628054252196339615170568) (lf 1080980466318344216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416630964) (lf 9371972912422530613306) (lf 12416630964) (lf 12416630964)) (node (lf 12691760790363645214744) (lf 1103483074916057126) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 972858889278324756) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 9150485866255372320796) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 117661166649416) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442787) (lf 7453115184498247565320) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 936833390257373210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899086345) (lf 3408249) (lf 855774096133701668) (lf 4899086345)) (node (lf 97318390292621) (lf 837768491032854580) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 136354743648356) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143666995278) (lf 909801896486158344) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46732801187861) (lf 1116978477548142616) (lf 7969876246530466807864) (lf 46732801187861)) (node (lf 101716973625493) (lf 8486466144289054965814) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522516036) (lf 1130488178931875862) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 13872496543862660726840) (lf 6493992581253686394892) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 119859250954395) (lf 1035953265466703896) (lf 119859250954395) (lf 119859250954395)) (node (lf 9224227824150620029098) (lf 1144024264971190336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350227) (lf 1130517867088445482) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227927) (lf 7231979442191768993812) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565637) (lf 125354795368476) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 9371981927318366765128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 7231799291609604079624) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7453277323980437848090) (lf 3375437) (lf 3375437)))) (node (node (node (lf 80999653353768227677749252) (lf 918828887084204043) (lf 7674638259462424887334) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 8855392017465150701620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 9150639029324633423974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211025) (lf 666609712812425228) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957683957892) (lf 900819985864507416) (lf 999903577189695550) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 9371999931821271629878) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 1130504671874973722) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1810621) (lf 792710507210866700) (lf 1810621) (lf 1810621))) (node (node (lf 121506572181645) (lf 7822230220953321111580) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216705591) (lf 1035945568885194816) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 1130511271360757822) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 6125057705276382412822) (lf 3277089) (lf 3277089))) (node (node (lf 2617548809) (lf 8855247897879028072492) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852103) (lf 8486529206778466173004) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 936823494652723208) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 909820588183601184) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 114356189265952) (lf 1597587)) (node (lf 10920940896786848202760) (lf 1144008871808335916) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 119311039013061) (lf 8855419057754612645974) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 8191102041038283653128) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 1080980466318344203) (lf 909818391173873702) (lf 3288473613)) (node (lf 3959857203) (lf 8043618185729653817398) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226540220432) (lf 1130514566271811592) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1666396739890462770) (lf 7453160222693544607756) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 31337759301641) (lf 981894675969933336) (lf 118754235842630) (lf 31337759301641)) (node (lf 3825655833) (lf 9371909862027747311674) (lf 3825655833) (lf 3825655833)) (node (lf 122060220809366) (lf 1130496975964553252) (lf 122060220809366) (lf 122060220809366)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619))) (node (node (lf 87045020344130017658339344) (lf 9371783744745506291740) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1017928978064244931) (lf 1117019159478976576) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6913040483) (lf 1130534362313244752) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 8781532967083465801750) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 6789194542823244169252) (lf 11074117765)) (node (lf 1053944578930204834) (lf 136350985551916) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129207314784459) (lf 131956025983066) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177957) (lf 7231979435594699227144) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 1144046255204073483) (lf 7969822198936891752496) (lf 12013707411)) (node (lf 1387139475112869908) (lf 1116992771199598646) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 747674506507845644) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 14362001432) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644513972) (lf 9372026955618059157562) (lf 16644513972) (lf 16644513972)) (node (lf 136903762026697) (lf 137999849930790) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 7010501419716539875348) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 8043735265026314502172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 125357748158536) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 666607513789169672) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227973) (lf 738675008263716890) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13422895236) (lf 3187075) (lf 90166933372964) (lf 13422895236)) (node (lf 130303739125901) (lf 981883680853590068) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301387) (lf 139653412798566) (lf 121510062301387) (lf 121510062301387)) (node (lf 140203907735787) (lf 74773770584072) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840614172431630340) (lf 954857684640038936) (lf 101162049650744) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 9150566945342316298294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237843) (lf 1130500273559961622) (lf 121510599237843) (lf 121510599237843)) (node (lf 2089211) (lf 6494001588452941152268) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236565) (lf 1117019159478976536) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 1035940071326974016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 1130507971886301232) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522841) (lf 7453367392674450538516) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 136349911810076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 9372026963314640552008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365639) (lf 675614717875765256) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539277) (lf 84669375234074) (lf 3539277) (lf 3539277)))) (node (node (node (lf 95118293049477) (lf 1080958476085461003) (lf 7231952430489609371686) (lf 95118293049477)) (node (lf 1958065) (lf 8634040095779488186420) (lf 1958065) (lf 1958065)) (node (lf 8707854107422429315212) (lf 9372063010803357253738) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7583965233) (lf 6493920523659648335884) (lf 7583965233) (lf 7583965233))) (node (node (lf 84022336846697872777953286) (lf 1116992771199516696) (lf 999903577860980798) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 918836583665762362) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775720983) (lf 1130514567479771162) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523604031) (lf 855760901994168332) (lf 8523604031) (lf 8523604031))) (node (node (lf 990895282651873420) (lf 9150395794262824747036) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140200551866551) (lf 14630469696) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826911) (lf 1130525565012131902) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 738672809240461334) (lf 3408169) (lf 3408169))) (node (node (lf 7046832167) (lf 8412535047308448284716) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964745) (lf 9372062994310682837068) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243913) (lf 6125057697579801018376) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178841) (lf 972878680487821344) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 972881979022753824) (lf 548869)) (node (lf 3288637449) (lf 9371783753541599313964) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745221) (lf 125358553464916) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642341) (lf 7453223270889304653832) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112160656171140) (lf 112155286831115) (lf 8191183122324250886182) (lf 112160656171140)) (node (lf 1958055) (lf 128654940913716) (lf 1958055) (lf 1958055)) (node (lf 5302214727) (lf 1130488177992351752) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990160) (lf 7453151215494289850380) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12215050386) (lf 1144016568389681176) (lf 107759119417412) (lf 12215050386)) (node (lf 828762948696850582) (lf 1026922976333267002) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 103367511432038939215151174) (lf 137999849668640) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204511576254) (lf 909804097522712588) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 4228128799) (lf 7527091322972686172188) (lf 4228128799) (lf 4228128799)) (node (lf 4362592305) (lf 15435874368) (lf 4362592305) (lf 4362592305)) (node (lf 12913148743045081579550) (lf 138001863475268) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375405) (lf 8781397859094644441110) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 6789149506826970382372) (lf 1409359877)) (node (lf 10994520700901422022666) (lf 8634031084182186917932) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114362699776136) (lf 128657222615126) (lf 114362699776136) (lf 114362699776136)) (node (lf 1630361895557480490) (lf 7010555456314998652936) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 1080983764853276683) (lf 1071947978162110502) (lf 3288604689)) (node (lf 12148170915) (lf 9150422830154240180278) (lf 12148170915) (lf 12148170915)) (node (lf 131955422757064) (lf 1130484879725854732) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056419) (lf 6789095450437302304780) (lf 2056419) (lf 2056419))) (node (node (lf 48929945329673) (lf 963882476215304216) (lf 972891875701358672) (lf 48929945329673)) (node (lf 3825639449) (lf 9371927876426256826426) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882121) (lf 1130514568150859812) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 738671705165398036) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 10469507100) (lf 2885984291) (lf 2885984291)) (node (lf 42336097181701) (lf 1117024657037197376) (lf 42336097181701) (lf 42336097181701)) (node (lf 15772459235) (lf 5682227753418909384712) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 738675003700281370) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3391859) (lf 792723701350400036) (lf 73735)) (node (lf 26941055082509) (lf 8855473077860397006892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173263995074) (lf 8855473103149164445786) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906480301) (lf 882780298453483528) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 900805692213133336) (lf 936845484885590064) (lf 12013756563)) (node (lf 101716973740197) (lf 112162400469046) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1103472078591655956) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 76970511826956) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957989897410068490) (lf 1144034160575987736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 981894675969933376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354006204616) (lf 1130534359494672422) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326223) (lf 747678908983590932) (lf 3326223) (lf 3326223))) (node (node (lf 6778429477) (lf 8855392004271011168284) (lf 6778429477) (lf 6778429477)) (node (lf 125908377215173) (lf 139651399532616) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 7674512142180183867400) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 6494019610548032061466) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 119852807421963) (lf 999889284209819684) (lf 221195)) (node (lf 103915460010125) (lf 109963242962996) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 139654083887216) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485287) (lf 8191291192222633558024) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525670533) (lf 12080021528) (lf 8191327247407931654200) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 131953610063926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510599237781) (lf 1130525562327777302) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 7010528436916257636364) (lf 2056413) (lf 2056413))) (node (node (lf 1279039888305635340) (lf 6641602571436743295004) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058205) (lf 14227767360) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 1130522265537675312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 936830093333495828) (lf 3440925) (lf 3440925))) (node (node (lf 6912663591) (lf 9150638988642703196188) (lf 6912663591) (lf 6912663591)) (node (lf 98531217821735768226848774) (lf 9150548943038434689100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 738665108095631368) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 90166933094432) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 107756837699616) (lf 286739)) (node (lf 7046733833) (lf 963864884029161516) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852041) (lf 136353669906516) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032805) (lf 6494001586253917896712) (lf 8121032805) (lf 8121032805))) (node (node (lf 139275) (lf 128649974513675) (lf 8191210143922015158310) (lf 139275)) (node (lf 7583703085) (lf 8634103146174271488052) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 1130496974085505032) (lf 7449731143) (lf 7449731143)) (node (lf 132506990543024) (lf 666609717644263436) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 117659959222418) (lf 524312) (lf 972885278631592004) (lf 117659959222418)) (node (lf 35737953558581) (lf 1116994970222854202) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 138001460477984) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040449) (lf 1071933684510949388) (lf 1040449) (lf 1040449))) (node (node (lf 6375596059) (lf 9150404801462079504412) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 17046683712) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 138003608223814) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522861) (lf 8781442895090918227990) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 12550774955) (lf 9371909854331165917228) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8855473100950141190230) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 8191147077034557440008) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1543675923) (lf 16107044875) (lf 8191183124523274141738) (lf 1543675923)) (node (lf 12282388627) (lf 954863182198341686) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1130493675819008012) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 7453178237092054122508) (lf 1859763) (lf 1859763))) (node (node (lf 48932092911641) (lf 14227767320) (lf 48932092911641) (lf 48932092911641)) (node (lf 8120705081) (lf 131953878499386) (lf 8120705081) (lf 8120705081)) (node (lf 48933972287513) (lf 1130534359360454692) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 882786895388737556) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1116978477548437532) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 8855355999663247949896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 855768595756744730) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3539315) (lf 7969822192339821985828) (lf 1122313)) (node (lf 1351104630041640972) (lf 9150666019036560490540) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 126459138850916) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574827) (lf 8191237149027105013768) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004497941) (lf 1035913683047514136) (lf 999895881279586352) (lf 29139004497941)) (node (lf 99517816152213) (lf 8634031089679745056822) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1130507970007253012) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 76972793528332) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 16107044888) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 1053952271081603136) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275482) (lf 1130511270018580522) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326229) (lf 792714905257377812) (lf 3326229) (lf 3326229))) (node (node (lf 125906229436579) (lf 119857237147676) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 8634112164368642523208) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 6124994647185017716744) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424585) (lf 7674611231267590848538) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42333143965709) (lf 10469212171) (lf 7010555472807673069606) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 8633995059783214399540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 9150639028225121796196) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 1071931485487693832) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 1144013269854748696) (lf 1071957873766760504) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 9150620988537844842550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 1130494776270176282) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007229) (lf 8781415867995595816972) (lf 2007229) (lf 2007229))) (node (node (lf 103914386186381) (lf 94568469331996) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244535) (lf 1117009263874179136) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 1130507972423172152) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 936831191234117654) (lf 3178785) (lf 3178785))) (node (node (lf 126456052375714) (lf 8043591158634331406380) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166964805) (lf 131955086458956) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973802150) (lf 855758700152094728) (lf 15973802150) (lf 15973802150)) (node (lf 3473749) (lf 999890383049900064) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 114354578571296) (lf 1335429)) (node (lf 7046897673) (lf 1035922479140831276) (lf 7046897673) (lf 7046897673)) (node (lf 99135754527523827993837576) (lf 9150621005030519259220) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7584161865) (lf 747672309632122888) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961593097067841011718) (lf 1053954470104891403) (lf 999890383050162214) (lf 9961593097067841011718)) (node (lf 16107577516) (lf 9371999930721760002100) (lf 16107577516) (lf 16107577516)) (node (lf 44535388905489) (lf 1130507969201946632) (lf 44535388905489) (lf 44535388905489)) (node (lf 811091) (lf 6272568601973985820684) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 131948912050200) (lf 972891874627551302) (lf 18143619768329)) (node (lf 4362543159) (lf 112162668904506) (lf 4362543159) (lf 4362543159)) (node (lf 999917878962176150) (lf 138003608223776) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162371) (lf 6051225691885624573972) (lf 3162371) (lf 3162371))) (node (node (lf 35736342749213) (lf 8043618171436002656284) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235326147) (lf 1144039658134208576) (lf 15235326147) (lf 15235326147)) (node (lf 17047478486) (lf 138002266128458) (lf 17047478486) (lf 17047478486)) (node (lf 3473717) (lf 8191210135125922136086) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 6789167521225479897124) (lf 11074084997)) (node (lf 129205167038635) (lf 125355869110316) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 125358956118106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 7674674271766769500168) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 1080989262411497483) (lf 7969903260431649685546) (lf 1812127763)) (node (lf 1482805) (lf 1026920777310011446) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1130507969470382092) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 693631315408535564) (lf 2007269) (lf 2007269))) (node (node (lf 84628054252200188107210760) (lf 1117009263874179096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136351858475188) (lf 8634112156672061128762) (lf 136351858475188) (lf 136351858475188)) (node (lf 119311441764553) (lf 1130504672680280102) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244301) (lf 81370840039444) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342723) (lf 119860189937736) (lf 112713432342723) (lf 112713432342723)) (node (lf 8634112179769926238370) (lf 7674476113383164837896) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 972862187813208090) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899151881) (lf 3449251) (lf 7453367401470543560740) (lf 4899151881)) (node (lf 95119232770189) (lf 102266661453876) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104460) (lf 139653278580836) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503584177088541573198) (lf 936823494653034504) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 83417800140907063963435012) (lf 1144000075715018776) (lf 882806689014251576) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 9150548930943806783542) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531272257522515988) (lf 137998775877654) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712106200) (lf 7453223273088327909388) (lf 16712106200) (lf 16712106200))) (node (node (lf 981886983818403986) (lf 1080989262411497496) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224227824150620029082) (lf 954875276826345536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350219) (lf 1130525563669954602) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 7969849205141493235732) (lf 3277079) (lf 3277079))) (node (node (lf 125906229436549) (lf 126454307012636) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 8855491107652069310536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616135) (lf 675614715594063880) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440973) (lf 792718203792261146) (lf 3440973) (lf 3440973)))) (node (node (node (lf 81000833945388945089052676) (lf 11543085067) (lf 8191147093527231856678) (lf 81000833945388945089052676)) (node (lf 1450155) (lf 9150539922645040398388) (lf 1450155) (lf 1450155)) (node (lf 8117504253868195217548) (lf 9150666050922397696102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210993) (lf 6051198665889813790732) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087519248516) (lf 918834384642424856) (lf 104460584534078) (lf 954862087519248516)) (node (lf 105015777091751) (lf 9372026953419035902006) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1130507970409906202) (lf 1761367) (lf 1761367)) (node (lf 1126034063100707004) (lf 7969822179145682452492) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 846763051944411276) (lf 8043591149838238384156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732696719620923932702) (lf 1080981565829988416) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 14832803997) (lf 138001460543550) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 6272631657866327261206) (lf 3326241) (lf 3326241))) (node (node (lf 7046750245) (lf 9150395803058917769260) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874311) (lf 9150611993433217990732) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 972852292208558088) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 96764002959392) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 118754235842592) (lf 1597603)) (node (lf 10920940896786848186376) (lf 109962706092076) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 114912455598217) (lf 9150566962934502342742) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 747672311913824264) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957261) (lf 14362001419) (lf 936839988938145830) (lf 5435957261)) (node (lf 3557187619) (lf 102266795671606) (lf 3557187619) (lf 3557187619)) (node (lf 12396716465226540187664) (lf 1130517864806744072) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056437) (lf 7674521151578461880332) (lf 2056437) (lf 2056437))) (node (node (lf 48929945346057) (lf 13422362648) (lf 122052770775110) (lf 48929945346057)) (node (lf 8120639543) (lf 119859250413626) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1103483074781839396) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 693635711173345300) (lf 3350935) (lf 3350935))) (node (node (lf 10625473221738958618640) (lf 900805692213428252) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613893) (lf 1144040757645852736) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 138003608305758) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 82470351978518) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 7010555471708161441828) (lf 13221601413)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 136354072559706) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177933) (lf 855758700689211400) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 774704900767711256) (lf 828759095439196208) (lf 14161191059)) (node (lf 11363446580124630417428) (lf 1144014369366474806) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 765688905285763084) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 1053959967663112216) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 9372062984415078187066) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117012018962530504) (lf 1130514568285077542) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211535) (lf 8191093040436098662420) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 116558702215196) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 126457259802696) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 6051198663690790535176) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342661) (lf 6272640667264605274138) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13422895236) (lf 3219847) (lf 8191264186018032074788) (lf 13422895236)) (node (lf 103915728511141) (lf 12080119860) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 131957099724906) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194347) (lf 1071931485487415304) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 11543085080) (lf 1071957873766481976) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 9371927874227233570870) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530437) (lf 1130507970141470742) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 6789149493632830849036) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236557) (lf 1144040757645852696) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 1053954470104891456) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 1130511270421233712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 7674728321559367811092) (lf 3162395) (lf 3162395))) (node (node (lf 1026919682161262724) (lf 139648446742556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167501956) (lf 116561923440716) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 693629111553441800) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 936833391868379162) (lf 3178833) (lf 3178833)))) (node (node (node (lf 112710479093893) (lf 12080021515) (lf 828753595599355942) (lf 112710479093893)) (node (lf 1400999) (lf 119858847760436) (lf 1400999) (lf 1400999)) (node (lf 8707854109071898083468) (lf 9372063014101892137072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107217) (lf 6789068428839538032652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517438318590189256710) (lf 1144014369366392856) (lf 1071961172301643838) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 954865381221597242) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 909804095509413900) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8117414155484147122316) (lf 9371756723147742019612) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325179) (lf 1035947767908483136) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 138001460822078) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 6494001593950499291158) (lf 3457321) (lf 3457321))) (node (node (lf 3825524745) (lf 9371765739143089799212) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 117661971955796) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161895) (lf 6272631650169745866760) (lf 7584161895) (lf 7584161895)) (node (lf 3227993) (lf 101162049536032) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 999903577189629984) (lf 155655)) (node (lf 7046832165) (lf 900814488306450476) (lf 7046832165) (lf 7046832165)) (node (lf 48933166948361) (lf 126458065109076) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454227529) (lf 8191093033839028895752) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112161729912964) (lf 117653516058635) (lf 828753597881057318) (lf 112161729912964)) (node (lf 1958079) (lf 131953475846196) (lf 1958079) (lf 1958079)) (node (lf 6375989323) (lf 137997836353544) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990128) (lf 7674512144379207122956) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14362534034) (lf 109955995140120) (lf 7969930296323065118788) (lf 14362534034)) (node (lf 855785096552431766) (lf 1035930175722225722) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103367511432038939215151126) (lf 138000118136864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1148555359906676926) (lf 8781559983183671934988) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 4362592289) (lf 15704342592) (lf 4362592289) (lf 4362592289)) (node (lf 12913288357382577569822) (lf 1130534361507938372) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440941) (lf 6494019608349008805910) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 7231871364596804927524) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 8043744281021662281772) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 118760746287240) (lf 131955757547606) (lf 118760746287240) (lf 118760746287240)) (node (lf 131407411962059) (lf 7231916385199915925512) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 15301640203) (lf 7453277332776530870314) (lf 5436088337)) (node (lf 12148170899) (lf 9371783759039157452854) (lf 12148170899) (lf 12148170899)) (node (lf 16107839692) (lf 1130488178260787212) (lf 16107839692) (lf 16107839692)) (node (lf 2056403) (lf 7010456379322219577356) (lf 2056403) (lf 2056403))) (node (node (lf 48932092846101) (lf 13690830872) (lf 999913473465630800) (lf 48932092846101)) (node (lf 8120639541) (lf 125356808634426) (lf 8120639541) (lf 8120639541)) (node (lf 48934106505241) (lf 1103496268921569316) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 747678904554356756) (lf 3178761) (lf 3178761))) (node (node (lf 2886000675) (lf 1026906483658850332) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1144046255204073536) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 630578716770140168) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 747682203089240090) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3424627) (lf 8781442902787499622436) (lf 188423)) (node (lf 11068262641749675245580) (lf 9371981911925203976236) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128657491845314) (lf 9371981937213971415130) (lf 128657491845314) (lf 128657491845314)) (node (lf 8855504637150434525356) (lf 7453367386077380771848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161240211) (lf 918820090991050776) (lf 96764003139632) (lf 14161240211)) (node (lf 101716973740181) (lf 8412634131997808754742) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 1130494775867523092) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 909804095509102604) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 15301640216) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559963) (lf 13422362688) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 1130500274902138922) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 6494019607249497178132) (lf 3178773) (lf 3178773))) (node (node (lf 55528894341157) (lf 9150539909450900865052) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 8486529204579442917448) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307497435301) (lf 666607518621007880) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 7010528444612839030810) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 196615) (lf 1071946878650482724) (lf 352267)) (node (lf 130303739076749) (lf 8633977045384704884788) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 139654620758136) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718443) (lf 936823496263729160) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136348821) (lf 1053941275965161496) (lf 972878681561825336) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 136351656640566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 1130534358420930582) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056381) (lf 7453250294686092181516) (lf 2056381) (lf 2056381))) (node (node (lf 1279038238836817932) (lf 774704902110019612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684992669) (lf 1026937269984591936) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1130525564072607792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473693) (lf 999880488116797460) (lf 3473693) (lf 3473693))) (node (node (lf 10847144912192639614982) (lf 9371999917527620468764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 119860458373196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973802210) (lf 747672307484590088) (lf 15973802210) (lf 15973802210)) (node (lf 3375445) (lf 792724797103849504) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 909834881834975264) (lf 548883)) (node (lf 3825606665) (lf 981879282807078956) (lf 3825606665) (lf 3825606665)) (node (lf 57729796874249) (lf 139652204838996) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258185) (lf 6789149491433807593480) (lf 7047258185) (lf 7047258185))) (node (node (lf 647185) (lf 131948912050187) (lf 855775195645329446) (lf 647185)) (node (lf 62126769446957) (lf 9150611980239078457396) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 1130500272620437512) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 8781316788803793485836) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 125351036977176) (lf 999906876395864132) (lf 18143619768341)) (node (lf 3825655861) (lf 1144016568389730362) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 16844898336) (lf 122610110881943) (lf 122610110881943)) (node (lf 991345) (lf 6493929535256949604372) (lf 991345) (lf 991345))) (node (node (lf 4228112407) (lf 9371765730346996776988) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1053967664244621376) (lf 5033746499) (lf 5033746499)) (node (lf 14967062742) (lf 16845176902) (lf 14967062742) (lf 14967062742)) (node (lf 3375413) (lf 7453313350578433622038) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 8191102056431446442020) (lf 4630683653)) (node (lf 15772000427) (lf 119858310889516) (lf 15772000427) (lf 15772000427)) (node (lf 58829979623499) (lf 9150621006130030886998) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234301610) (lf 792708308187611144) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812111379) (lf 16643981323) (lf 828755796904312874) (lf 1812111379)) (node (lf 12550824099) (lf 963870381587300406) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1130494775330652172) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 7674539165976971395084) (lf 1728691) (lf 1728691))) (node (node (lf 48932092846089) (lf 1026937269984591896) (lf 48932092846089) (lf 48932092846089)) (node (lf 8120639513) (lf 136351925076026) (lf 8120639513) (lf 8120639513)) (node (lf 66526426865689) (lf 1130496976098770982) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 81368558338068) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 1144000075715313692) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 7231754255613330292744) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 882790193923620890) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4899020805) (lf 3252619) (lf 828752498369429540) (lf 4899020805)) (node (lf 1351106279510409228) (lf 9372026947921477763116) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 128658162139236) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 882780300735184904) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190542357) (lf 1053928081825431576) (lf 1071953475720249392) (lf 46731190542357)) (node (lf 103916265447589) (lf 9150539923744552026166) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1130514567077117972) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032793) (lf 6125057699778824273932) (lf 8121032793) (lf 8121032793))) (node (node (lf 102265051635858) (lf 16643981336) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015911276699) (lf 1080973869248479296) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 138000118366250) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 7969822183543728963604) (lf 3162391) (lf 3162391))) (node (node (lf 99517413499013) (lf 9150566931048665137180) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 8855473093253559795784) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 6493929528659879837704) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 7969759136447480545306) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42333143932933) (lf 1080949679992307723) (lf 792724798580326438) (lf 42333143932933)) (node (lf 8707709976289488486540) (lf 8043735278220454035508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 9150666049822886068324) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 5534689831825006821388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087519248530) (lf 837769590141796376) (lf 882809985267433534) (lf 954862087519248530)) (node (lf 105015777091763) (lf 9371981917422762115126) (lf 105015777091763) (lf 105015777091763)) (node (lf 9002984002601856041108) (lf 1130496975293464602) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941725) (lf 6789194529629104635916) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230797) (lf 8633850931400998748188) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956091) (lf 1144030862041055296) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 134702523285560) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 972859988789952534) (lf 3211553) (lf 3211553))) (node (node (lf 3288653861) (lf 98967589650476) (lf 3288653861) (lf 3288653861)) (node (lf 57729259987013) (lf 136353133035596) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857387704486) (lf 882780298318970888) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490133) (lf 91266444738592) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 6979895328) (lf 1597573)) (node (lf 10920940896786848202788) (lf 1053936877918748716) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 99135754527527676485877768) (lf 9372062998708729348180) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032777) (lf 7453232278088559411208) (lf 8121032777) (lf 8121032777))) (node (node (lf 1140957193) (lf 1080976068271767563) (lf 91266445000742) (lf 1140957193)) (node (lf 1466419) (lf 7379535399074901999670) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 1130511267736879112) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 6493929530858903093260) (lf 811059) (lf 811059))) (node (node (lf 31338296188951) (lf 136347495432216) (lf 999913472794427462) (lf 31338296188951)) (node (lf 35737953558553) (lf 116560715481146) (lf 35737953558553) (lf 35737953558553)) (node (lf 118761685926038) (lf 138004682096672) (lf 118761685926038) (lf 118761685926038)) (node (lf 3187075) (lf 6125012668180596998164) (lf 3187075) (lf 3187075))) (node (node (lf 35736342732825) (lf 102265050841116) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 1053968763756265536) (lf 14161633475) (lf 14161633475)) (node (lf 139652943790294) (lf 1130534361910591562) (lf 139652943790294) (lf 139652943790294)) (node (lf 3506485) (lf 7453367393773962166294) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3506539) (lf 7453250307880231714852) (lf 13221568645)) (node (lf 15772115115) (lf 128654404042796) (lf 15772115115) (lf 15772115115)) (node (lf 120410282221763) (lf 126458467762266) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 7969822176946659196936) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 1144040757645852683) (lf 909820590197129258) (lf 10134659219)) (node (lf 31339638464533) (lf 1035927976698970166) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 137998105100300) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 8781343810401557757964) (lf 2007253) (lf 2007253))) (node (node (lf 84628054252200188107194376) (lf 1144030862041055256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136351858475188) (lf 9371981919621785370682) (lf 136351858475188) (lf 136351858475188)) (node (lf 136903762043093) (lf 1130507971215212582) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260685) (lf 6272631656766815633428) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 8633995046589074866204) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 8486484168583169130568) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 630578721601978376) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 84669374922778) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 8191237164420267802660) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 8633913994989921583156) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495237412451287052) (lf 131956831289446) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503584177088541540430) (lf 972852292208869384) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 83418980732527781374738436) (lf 810742494416699416) (lf 936849882932101176) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 9371909859828724056118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531270608053633044) (lf 1130494776001740822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712106168) (lf 738667311682322444) (lf 16712106168) (lf 16712106168))) (node (node (lf 119859250946194) (lf 1117018059967332376) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150619963546) (lf 13690830912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350171) (lf 1130534359763107882) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408153) (lf 8191210134026410508308) (lf 3408153) (lf 3408153))) (node (node (lf 810742502000967812) (lf 128653330300956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 9371999941716876279880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 7674521149379438624776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 828747000811290650) (lf 3457357) (lf 3457357)))) (node (node (node (lf 81000834017446539126980612) (lf 1026915279751708683) (lf 792724800862027814) (lf 81000834017446539126980612)) (node (lf 1450151) (lf 9371900851529957670964) (lf 1450151) (lf 1450151)) (node (lf 8707800064226900869260) (lf 9372063008604333998182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 6124985642184786214924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830433718291) (lf 12214255640) (lf 1071961172301365310) (lf 47830433718291)) (node (lf 105015777091735) (lf 9372062982216054931510) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587207) (lf 1130511268944838682) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089087) (lf 828739304229896204) (lf 2089087) (lf 2089087))) (node (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732696719070832541726) (lf 1117010363385823296) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 14832738461) (lf 1130514569895690302) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 6493992586751244533782) (lf 3227943) (lf 3227943))) (node (node (lf 3825606695) (lf 7896026213243641315372) (lf 3825606695) (lf 3825606695)) (node (lf 44535120453641) (lf 8855473095452583051340) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274597) (lf 999873890375434248) (lf 7047274597) (lf 7047274597)) (node (lf 3424599) (lf 882806686598234144) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 106663500726404) (lf 3506533) (lf 122052770775072) (lf 106663500726404)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9371927891819419615318) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098570) (lf 8781397851398063046664) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731785) (lf 1035945568885194763) (lf 972868785957175334) (lf 2214731785)) (node (lf 3959873587) (lf 8412553067204515938358) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 1130525561388253192) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 6051225687487578062860) (lf 2007267) (lf 2007267))) (node (node (lf 48932092846103) (lf 1080973869248479256) (lf 1071978764487606342) (lf 48932092846103)) (node (lf 66524279136281) (lf 8486484160886587736122) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106603593) (lf 1130507971080994852) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 7674539170375017906196) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808796176) (lf 918820090991345692) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 42336097181763) (lf 1080992560946430016) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181492323) (lf 1130534363252768862) (lf 7181492323) (lf 7181492323)) (node (lf 3473719) (lf 7674755344256643710998) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 7231916400593078714404) (lf 11074183301)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860459299010) (lf 139652607492186) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175177901) (lf 7969849198544423469064) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 819740897712504856) (lf 8781478938181588418608) (lf 10403111059)) (node (lf 1387137825643986964) (lf 109963377180726) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 1130485979774369812) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 828739301008474124) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 14630469656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 918844280247222336) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 119311374647496) (lf 1130517866820010022) (lf 119311374647496) (lf 119311374647496)) (node (lf 3244303) (lf 738671709728833556) (lf 3244303) (lf 3244303))) (node (node (lf 55528894275619) (lf 8412670146501176623132) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 128656283091016) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 6124985639985762959368) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162439) (lf 6789149501329412243482) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13422895236) (lf 3416479) (lf 909817291662245924) (lf 13422895236)) (node (lf 97318390243469) (lf 1053941275965259828) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 136355146301546) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735783) (lf 7674755336560062316552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 1144008871808172056) (lf 7969903268128231079992) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 125356540198966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 1130511268676403222) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 7453232280287582666764) (lf 2056411) (lf 2056411))) (node (node (lf 15944730714125) (lf 1117021358502264856) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 1117004865827602496) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 138000521019440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 8191237155624174780436) (lf 3195163) (lf 3195163))) (node (node (lf 8412526040113556504708) (lf 8634103132980131954716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 8634031101774372962380) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 693629114103578632) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 747687700647411744) (lf 3211601) (lf 3211601)))) (node (node (node (lf 112711552835717) (lf 12214255627) (lf 7453313359374526644262) (lf 112711552835717)) (node (lf 1564843) (lf 8486484157588052852788) (lf 1564843) (lf 1564843)) (node (lf 5436465227) (lf 1130480481410842632) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107185) (lf 7010429357724455305228) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546404981246148614) (lf 102258876825624) (lf 936856480001867844) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 963872580610555962) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 137999044902938) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773386943) (lf 76972793839628) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990895282651824268) (lf 6863008536317934354460) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325175) (lf 1117012562409111616) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 1130534361105285182) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 6789149499130388987926) (lf 3522857) (lf 3522857))) (node (node (lf 7046897703) (lf 837764092986343468) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852101) (lf 9150548947436481200212) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 6493992579054663139336) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342681) (lf 882809985133166624) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p32954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df2666c83b0e812a8e36e86e11a3e2a8c6669237235e0ccc6b64ccd8dba1b8468f8aa3199a48d418a8b08999b1b8436d8ccd05a60e0491c4ccd8dba1b8468f91af19ba333491789029a3f1b749198ab924661b6c36e86e1053e347c0de838124760c2c91e922314bd48f691d8cdd0dba0b4c666922f122548ee36e8d6d0636244a38dc71b1a61347e373869d0d52347c91d82dca4731aa4373869d24720b7291dc6db0dc20e0491cd1db19e9347e919869d0d4a1b6c37186dd0dc20e0452f8d1f038a172c5c752378dba0c6c18788e69007217c40152358dce1a743548cf323b60b62919c6db0dba48c63868c60a45f043c686522d8e86025266eccf5237633723f4c85f0fd1489e14d82baa2a30a6c1a04af38dba1b84579922722a148ae36e86e116122bce36d86dd15e60db41b98ba295e71b6c36e8af306de2ae2913c3711545488614d82b8a43f1b74370823b003246aa90ec41b0d19485e3888c7a9ae31b7c37080b902d205523a4c74910ba1ca267dccef0c3a33ea521c283148607dc1088d4294870a0c5218d3503f635c28a6d14d1909290e52182870e3548561028d18a3b702e48d54ca5a3b64854652815b194d48560b0815d1981476e6618ce902be32a2692c2d303ad290e1438717243a290c691d1ab1a07004c02c4a4380b2004c8de8a42995b0a6c9114a43a42e334c0c08cd48e2f0a2438b478190b61e0238bd1c70e36012468180a5243e489c5218069012a1cec38b87311a4a00840188035006e09fc68d81ef195a348c22780769a37346c90a8cb09a4b016490f4a43a43e1c6c14186a50bde471c37186df0dba016400b8031006a476c34392211486111c69252278dbe1b6c247848d0b26363290fc71b243b07e40fd8ca09a071c6c68181f9190d478636f86dd088632dc224802300e946e608880fa9a4b487c6924d1b848a090468d4d0380b200d40f78d029a0b1dc4395c84f0e551c6e8dc828323c2489c66b871b030634128f0c06704fe34ba38dc28319ae011c8e39229012a1cfc38d87531a0a478408a810f1916474c66351e1a43a011c37086db23c203ea914c48d1a750406023809523d60402913c0a10136322c8df8caea43b02ac05a921ca44b1b7c36d84f50a02165c6a052238572465c1a047a390c21e8a910c5d70bba363a90fc23f04fe354290ed1ab19d932de36f86dd088632dc22e8d8a98e31754638521b814a0284643521997421c245d15217830606246745215847e32b2909cd3d242317746c4473390ba1cca907cd3f23e232ba906cced0bba33e2905c5bd23871a6c8e18816a41300ec0414a4990ba1e0a523c64d188d290e36e86db1486291c3268a48a40f06040ae9205812a01d4901c73b10b61cc2900c031010547fe37386e5006200cc0be51fd891212346c451fb8f921c7604a871d0e8947e638d91f78e7e02528fac84f0f8547ce6af85dd071e0f9a8f8c6df0dba4702527c48d1abd292636e86db148a29243288a4ea3df213c3a951ed8dba1b6c5d38b9f0ca22e628f5c753109e1cfa8f4c06500ce33ba3a7c85b0e9d46d604a91b50e4d479e0e28c20a3cb1b8436d82f50701478e13f826aa3c30b841c051df83f235a28eec85d0ebd476e37386e304fe09ba3dfc85b0f7d4766240804b031a025439d87170fba125a8ebc85d0e7947563b6819ca3a700cc02c51d185060c128e7c6e10dbe054a8e6c0b70209472e0cd80d50ede472642e8748a38f0a0c13c8d451ad207e40f78ca31a5a471601a8058a387218442151c188ba110a8dfc03100b120c642f8830a37b0bdc08251bb8dc21b7c8db41e18dbe1b6c2c941d983b200540f051b98dc21b6c17b8380a36f02fc0ab51b590b61cea8d9c039010546c62458d90a35f1b8436d8380a35b005c00e81d6a29700dc8a551ab8dc21b7c0ab47038cbe1c0a3d0c6b7078215cc27547238e461e828cbd1970f451b6635b85370db146a60d981b50d61469e359853b0da9469609d8162a347214c3c8c85f0f21467e35c919ea3431b1c1ef8504a33f0a8416c519da2ba007a8cdc03b03b5466635984b90a6e039c276479b90c21e6a8cbc8610f1d465625784d4a32703e41744847908e1a6a8c8c7650fd721543f548018db61c0a3acc6b30dad1c8639087588e4b1c94400854aa31f15341a0918d901220543d5518b8fce46264308800a30f1acc36a471f8fee152c38f8804a30b15348c1c69b100a215442347f390c21fca8c0d17d0d6145fe3b2879390aa1e4a8bec019003616d28bdc0f90a0d45e631b856f087611ca8bbc6c506e20b9a8bac4ad09a545ce009801b07a945c60d681ab22cd45be1aa827f22cd45b616680bb01d545ae8b58e6307ea395a8b5d1651cce0fe472a516981d600640ee43598dc20d7c1ac51678dc20d628b2c40b07e6396a8b1c7c522c320ec3aa515f86ba0a8c16b515d835a06bc358515b8dba111a8acc68522af09ec346405b883e016a406c85b1019455605b80eca2a71acc36c51518db61b743708b38a29f125c3df885b0fb9453664d8549193d45261c89148a297107402d514988b210fa8a3c1d5039a007a8a2c57706ce1bd28a1c5770de9450621786229033217c40c513f885e154289ec0c702a144ee35591398bd60a142f35137981614846135135897a12fc00f5133853e0db419f51318962152a897c1e5062a085a896c49317dd) (ReplayFast.packedGroup 6 0x34dc42f8d729aff1b7c36e844707220e2435285ef15ba063403280450db61b8419e8d7f012a025c0518cb71b361bf459b85dd241d35fe35285ef031a1b6c370874110761ebc6bf86fd06ee2cdc0f28d3b1b0f17546a14d7f8e8220ec3d7873f109e1f0c35285ef15ba01146a28d911b0e35fc1f8857f07c1354e02283f71aa535fe36d86e1166e07941bb4d538dbe1b742bf83e113d3125c1c48449088901e603c89e904fa0a0c6a549e980f227a413f82751a6e35360fc8d5a9a37471c6bf49e980f2352c13c924e80f30e146748add031a019402286e70dbe1b8c36e8443088e112400e801707120e4403c827d04ee353c6a68d47248a00a41f880a11aa60254035873b04de216c39887b700ee0ebc68d85b703b501e61c286df0dba111c00e86e113d209d411d80791b1f028405189e3a4a247c46b14079847a33a436e86df070a1a942f784470722110c56e818d0db61b846c786fd13c612448f8807916613616082851a80f3019402280950e76216c39886dd0dbe110c224813b00f247846578cb30bba36124f1c6e50db61b8c36e86e108fa1a2404089e302762ce459b864b1675278e36d86dd13c5363e8ef8d4493d30e1436f86dd088611246748d4f1aae49146c780971aa5279e011807693c727a44f3864b13c5363e37e8ce915ba01940c68045012a1d0c409883d0e76216c39886dd0dbe0e1435285ef0db61b846a78d2f0bba2cdc32b813b0ce6354c011923900e90e162a483851aee0a0c13c9246870b15246c78d5119d2365c56e818d00ca011419e86fd1b2a09dc6b080a1012a1d0441d87af070a0dd26cacce90a92365c37e8d8f1aa20cf46c04d8f99d22b74032818d008a152413a8d61014209f469e8d9704fe35dc37e92111b0b02543a18813107a19d432b4d819b2e1a9436d86e10bde484c59b4ce999d209ec1428d6703f2350269fc04507ee0f8a674cd3f050a09ec2a4818d19d2019436f86dd1b2a110c8f88459088e0e2492891f9093e481c6c28d810812363a6c2c3fd07e236128fcc6db0dba19ac2e992491a73011424591f91a7149460508097196534e602287c307c60fc469c81f91ab9493e6a3924d83f234ba6cac27b1ac2084c6ca4d3f850a09ec2a486df0dba491c22184491a7d492e3ee84989a7f492c69f81f91ac5492e92292499a7607e46af52479ac2490e0fc8d3ca40f1b8458851e5848247928ecc3e1234713d40834ce999d20a1c9218d7a99d304ec09e8065008a481c8ec849104f60a1c14092031a96468c6ad8097004609046748072a3b3481c03286e50dbe1b8c36e92470886111c224839108fa01ac143920323b235d2923d2070a920a1c6bb5243867a0a046aa5207867a481c1408d4ea40f0cf4245854900ca011436f86dd248612441408d511a0e354c221809f0046112490352438a921b9436f86e30dba490c221844708920e4423e806b248a0a046a9524580ca476605183f723b1490e1408d50a483367c2808ce6983f1a9c28d86df0db6352c66c8d551aae140437e8c1ea47f32ec8f88d989b3732f48f88d9aa40735ec6bc8cb50a92480a6a9cd551962354c2a491f11aa11d163a28094a4570cf436d86dd0dc248aa91ec4e70a7d48ee2738544a47311242215237822203f291ac045022a03f2919c8cf19f733ec68044358c3a10d24e8c6df0db61bf42a489d0a45f1cac3f0522b8c3a1be459c51fda3fa36442428d96a4471cec04a5203a3e235da8f2c383067a27fa8d1c48b1ae9217e2ee91a2908b217c422869a95371b7c36d86e115360db41b88b2495631b7c36d86e115622e041b98b00a3af11ac2514d71804600946578d71198d46c602280290812015a8d1c3f107c52b7624791b095371b7c36d86e115ba0dbc54d4d6d9ab60b8c66d4d1f802202548eb871899e7143c08347bb909e1eea3e4c2751a5d1ec63d987c88ec71ec4409876299d7468c9104ce9a406025266ac1ab03ad330e39e809499830094022809f02b6015c3a480d4997f351c19e8d5a95e70ee48a34a5f808a025c039805714971cac39a4961a35602e40bf490394961c3450b47a590be1e92473d1d10605233e15b86db0dba239c8dd86df0dc2240c0908115119e32fa481d1bb0dbe1b8466a81111986233e05c8156856f2a8c4818cf119d20adc642820f03f233cc67682f505f233d46698115119d0ade15b91d31981240e15b8cc123a632144b0890315460be452f496184f22584669811519d12a563f287b30e71297e679821519fd258667a88cf8db61b743708a5e8daf097c90442b781961b9c34e86a9119e0adc16c86d6856f0adc6758961238a32124b0caa30db61b7454a88e792c21c34489471d8e3a1f92467c6dd056a2bcc679833b11ce233c6424af386420c9448948e7856e2a8c18588e7152b044466982f9120733b41008cfe91cf1b6c36e86e112c2240c489836f19590ade0658aa30dce1a7435486db0dba1b840de82dd11ce0adc679833b119e32140f98ced23ca0be467a8cd30222297e4b0890306de244a467c0cb0dca1a7436e86a71262233c27684f10a76295e01b805e926347fc02c48e78d3a1b9c06586a9037a0b7455186db0dba1b8452b8a9514be1b5c1b78cf505ea33b40fa8cfe919f233c06680d11385233e49880d3119d1b5e679869d0dba239c19786d715252a8e5518af3245533763ca877d9082)) (q (ReplayFast.packedGroup 6 0x21743e887830ebe01e436f86db0dba1b8419e8b21164a05140a1800f001a02bc0ac8225047a090411f8a9b1b1e19441ba87769537334465e8d2d007e020a147ca47164609f454d828f1a9d2a6e1078d48851f2c8c13e8d4b197e312c03c828f15362ac2147c27d00ca1b7c36d82e105f2307c66c8597016a0a3a65fc28516472c8c65f8d3a9647291c8fc807916461a942f786df0db632fc6a281e11afe350265fc1f9148d2c8e5918c4b831606046864b239646291c03c8065008a025439e885d0ebe1e0c0fc8d37067a05140a1800d02b2089411e8241047e32bc9048d1896474784523ca05045601e46b18a471646357c1418d311ad21b9c36f86a50dc61b7437085dd0bde310c58f8c4b043e18741108d61146247c41374c4b84fe351a591c287148f08ac6af822b1ab6062c0328045148e025439e885d0fa201e436f86db164609f46a38d9b0b261dda591c1e123d5291e1158d5b0316019402280950e7a21743af8d5f0456356c0c5807900ca0a046a38cbf234605140a183fb07e202ac05781591aca3574665804109ce03b2502ca050902078469c471b841e07e438d8d34940b28141158a4705064922523cd87140a291c6ba827d092208ac3718c4b0d12281403c86df0dc236446a78677067a2c8a6c3c22b140a357a625c285148d31164228824948f28141159248940b124411580790dbe1a9436d86e30dba477c3448a050506471c2f79207188a34c42ee8a471885281636f86db1b0e477c502827d00f208ac24886e30d1236741fb8065008a1b7c36e80950e761cf442d885d0fba1f446258d1b1a9619dc21a8499247235da625d1df140a09f40328045012a1cf442e87830ebe01e411584910dc61a246ce8c4b067a456a625c6df0db6355c33b8c4b0dfa164c6aa4a05892208ac37191df0d1201e403280450d4a17bc50280950316346c9038d5a940b1a942f784910dc61a2436f86db0e7e213c3e18a0509ea165c8f59203240f19dc622520383f235128f5c6a50bde1b7c36d8d5b1a6235a46b386fd0bba311a8efc287050a1b7c36d91df1b0f164c6c351df87ee1244032804523be025439e885d0ebe1e0c8d191eb067a47e60fc8d36a3d708ac371868d22b5468e03280450456025439f884f0f861cf442e875f043e01e465f81450156003c05a83e12346336a8efd1df23c30a0492651df84560a046a3515b80f2019436f86e1028a2c8c006828d0449367636f86db0dba1b8465f8d6916422c943268b229893359c2808cda988b1b7c36d86dd189631243288c449b37356c6c78d68845709dc1154d9983c236326cac6df0db6164c6cc4d8f8dbe1b6c370833d0dfa2c926bdc5931af51dde03c80651b3e35543bb8d93086b0e3c21a4d87831606346bd422b84f208ac03c827b1aea1f2668d8d370dbe1a9436d86dd0dc217742f78c43163e311c3268275188a352c1498221146108ae0f080790dbe1b6c370827b045635046a286fd164a0cf43e4422b84f608aa674c15d13a108ae03c86df0d4a1b6c37085ef19d208ac2ee8b1f188e0cf46c1c6fd04ea35526bfc6fd1b0e311a115c0790dbe1b6c3708d9f04560cf437d8b249ae71f046a9c85d0fa1281602283f7140934e62418d8c99d31b7c36d86e11b1a364437e8b25067a09d46a7458b8dfa162a59dcd450bb23682502c3e107ca0e241c7885f2426365a4f4c2751a95279e04a91eb01f9217e36f915a80f3078403c47af8806125a32ac38316110dd61f384f50b2d0a3e27a8100845709d46ab407999d201e411583750eee35ec14786548eef1ebc032818b0eed1ebe04b80a3247d1dde3bb8d67042636723bbc7af1b3e36342468045012a1cfc42787c30eee09dc6cf8d8d091a01146a081a70bba079c1f282e105c613d40858ce486eb01e46aa827d06e91ebe36f8d8d07e20fdc6c191491b3108ae03c822b013e34523a1cd411b3e1a9436e86e11b1a17bc1c2c5dd166908ae03c8d93045635ec1c28655850635021c2c079051f09e4147422b99d201e46cf822b04fa48ac6aa422b99d201e46cf848900ca062c02280950e7a21743c18d41070a355430e833d034e08aa1c2c07906eb350413a828f83f2359a03ccce9070a01e442f828f06ea025c051828324050dd603c8ce9070a217c1478d1b15ba063403280450dbe1b7404a873b0e7e1d0c42d884f10261cc43ee87c3107a1ebc1418d5b1aea0dd44f1920286eb354c33b83750ca91ebe13b885e86eb0fdc1ba864b09390dd61fb86df0dba27a2147c18d00ca0cf413b8d8f0dbe1b7422383910712007413b821f15ba011437386db0dc61b8404a89e70e761cfc3a087430dfa216c427883b10261f743e187af107a2cec1bb83751a7247c41378a051afe195c6b9828f1abd35fe17085d303d935ce022865707c60a3c1f88d5c9a731b6c37186e10d1234e46b14b3b8db61b743708b390dbe2b7437184910d122cec32586771abe0fdc4f4c9e91a7d279e56e8045012a1d0441d87af0e7e213c3e1873b10b61f7439886db0dc61b846c88d6913ce12446a9868906ea34e61488b3a93cf1b7c36e8d9b13c7090491c89e690bf01e41c28ce91afe217c05080970146480c13c89e290bf33a41c280791afe346c36f86dd088e0e441c48add031a019402280950e7e213c3e1885f04f2492469c85dd1a621c6c1078d3490bf33a468d80451aea) (ReplayFast.packedGroup 6 0x9ec0f386a50bde040436e86e1028635dc69b8d751a361f242ee861d166a04ec49889e082871b7c36d833d0286365c6c086fd0b26364a0a1c6df0db6164c19e86db0dba1b840a1861d16721bf43a141438d4a17bc6c88d9f0a92050a0f3ccfb056d050e36f86e1067a363c59d8b1e820301e435286dd0dc2322c64a8c9b19460cf430e85ef070a326207fcd5104f6355c2448d2f009201e46468cef23d2341c07f8095013246fc65840ff9aae122469780490dbe1b6c39f884f0f8603fc2cb8d4f09ea0e3c3e883e681ff355c6978d4b1aaa15240a18d4e80f303fc14180790dbe1b74370875502022a9a03cc0ff050601e4467810101fe09fc1438783238e493c30e9242820309e407fc0790dbe1b74370810119ea055c00d875f00f2040446780ff1a6e09f46a5861d050a346a07fc0ff1a9a040607f80790dbe1b6c080837504fa0a1411586dd0dbe01e437081e70dba1b7c37087770eaa01e402286df0db633c466991e91a02028424680950e7e213c3e1885f07120e4467b83f107c213d4280859719f91dde03c8045237633c48f48d010142123404a873f109e1f0c42f801b07120e4467b83f123b10dd607f837502011d560ab873d8036111a1bac07910be006c8d58754820304046c4873d06ea09f407f8079119e1e0c0808079119e09f43bb861d1a9d1dde1098da086eb040452791bb06ea063c670437581fe04041ba92431abd0dd639e80ff0202293c3bb821f0ef20a3c24483748ef3487c11e80690dbe1b840ab80b90156473c0ac87792376011404a873b0e7e216c42787310ea622dc0fc8d7100e632bc12a9214916f011466d8ccb13c634c23bbc8b71535040639e80ff00f2233c080827d164246ec3bc8a470dbe1b6c2c98776913f0e0c0cd477796421b7c3708157017202ac8dd91fd00f2233c022889f00d2025439f884f0ea627a43bb861d248248dc6684777808a33243bb8d5493d32814673489f808a35446718ccf1b26019c088850113cd1e0e6b08d470c3a35a2080c9e90dbe1b6c2c9873d01fe2a9c8dd87790dbe1b840ab80ab017247f4022889f012a1cfc42787530f061cf407f8aa723761b7c370815701561de48fe81f90201227e353851b0d4a17bc0348d9719c6364c9098501113d04066b08d6d19b631240348100954f01e43aacced00f207e4678473d850a03fc39e8d310426350a39ec73d03f203fc6af473d850a1d544f480ff0ef20a0439e924693d301e436f86db0457164c1154779813e0284684473d871e121403486df0dc2055c05c80ab2376011404a873d0e7e217442787190ea6493c3bc878399ae331c91292368ef31b7c3708157017202ac02281a7002200940fc8cca8eab03fc03c8cf100f2084c67f40ff80f2233c36f86dd0dc209ec07f8cf51a36055c00d87550c3a1d7e2238d768eab27a407fc27700f21b7c36e86e10ebe03fc0f3c44719f2006c0ab40ff8ebe09ec03c88cf008a1b7c35486db0dc2293c8dd8157061202ac05c82750f06165c27a8a9b154e187469e8ce3199e069c171811101fe1d5441d87792422079a553d1bb1aa233640c788b6953735141008da08f0709d436f86e102ae02e405591bb00f2233c02286db04561e0c45b8d4f1b1a34f46718ccf034e1bf41718111154e03ec110875513fa20ec149877915ea192c0f348b78dbe1b840ab80b9015646ec03c88cf008a01a4244861d1a5e332466c811105c603ec3aa883b0e82025404f8d068f0701e411586df0dc2055c05c80ab237601146ab8d9f1536019c56e875510761d0459280948ebf1b7c36d859304f61a942f78079008a1b7c36d86dd04561e0c223801b07120e448d58cf71a0233f490683f1091a1bf41f188b70f86213c39f8095012e1d7c8f88ca68f0709ec35285ef00f2233c35486db0d4e47f459191bb0612146c13a878300ce307c30e92131b26338c37e8ab0983f1b7c3708157015646ec03c822b19ce49046a282e302022c9604f8d16964709d4590c07924652ac62808c308f071a942f78d550fa21e0a54dc04519ce33444f18d44949f01e467c4a47831e339c6718a058c3a33624f1c2e323711f466ab85dd1a5d1e0e36d8d571a5e336437e82e315dd1dde28092368ebf027c0518d128e371efc393422b831e064c67291bb19f901e603c809f014208ac68444359a6e346c36f86a50dba17bc6ba85dd1885050e36f86a50db617742f78d83188d01e6115814300f210d48e38283051e07e49144435850e01e2112c383160101e638d8d750e3610d411280790dbe1b8419e8b010706343a38dc71b086a08940a186df0db6122c6bd8143091612141158079067a078410f86e70dbe1b8c3708d9323e209bc65d824114011c6e5028d8b028628142458d94886b08ac6af81430456122c0f08d66844b050c115822515ba0a3c1ba848d1b310dd66ab827d24050a3e5278d68844b050c1408d4f091605160f08d54828708ac5238143028a0a0c38d4145850e050e5238a0500f201940228c4b012a1cf442e875f0f0632fc14783751aea312c03286df0dba1b8419e8b21028a050c00680af02b2089411e8241047e32dc54d861d1b110dd61478cbf140a312c0328045148e025439e885d0fa21cec42d873100f21b7c36e83751af2346c21a8d7723e2278c65a4375851e32fc6258065008a291c591827d012a1cfc42787c30e7a))) (q (q (ReplayFast.packedGroup 6 0xc40a1825f010e127c14a4c7185420b5a625c4830f9d3126011840308a2015c525ca4b00e9311e31b863098631bfc2ca4c1f8b4a17225c0c6330cb618ba59dc6830de904fe19e818b027d2ce607680f501760b5a59ac53509721e82592c38b07c12c8e31e86f4964302dc0864b1f8e661dba57ac39507b12b762d2863095631d2c39a4aa7883a128a551cd05033926664cc80d495370a6c19f4a5f88a201d2527c57309d9291e00e81dc82e305c437a4a0582e611b40424a01803a0f5a4f4d15d03b5278e35986f493a332b406a49998e9e1d1a4cac7cf23a9264e3e7924a92ff1eb434d493189a2035a467d17103ad22de287810a912315cc37a48618032075a42ec7190f1d216e1c583e284db11bc043426984da1bc41344855893e1a32427c7f90f852136391869a909711ac04343e78c7209ba1cac39507261ac2133c26707cd1ebe05187ae9093120c24e458b891e162a423c0af1981210e0318a5e908300fc8b4483f8dc245ba07dc18301f520f60c192349077120469f483580f24532417c03f1a4920a6206916480af011402b413f80ca04fa03bc06300ed089e0338226828301940a043e380960f8a039c06300e510ce034843287c3012c1f043e580960f9207ec04701f910c6034843080eb018c03a422980ce08a20f0c6b303c1209e42a88469037215441347f790aa1fda3e6c8550f99205642a881a8ffb213c3fe474b909e1d2a3e7c85b24451c5642d87148f6b216c3e747ad8f6a1eb23ccc7b50f311e363da878c8eff1ed43bf476b8f6a1daa3adc7b50eb5202640a88088ff320543fc47ef902a1fba3ecc8150fb11da640a87689047210441a481d908220a23ebc8410fad204e420881c8e33218438c481190c220ba3ffc86110451ece3d9883e8fcb1ecc3ff47d18f661f923dec7b30f791f26409883c8ee720ec3b9401190ba00423dcc85d0f711a6e426869a8f87212c34d478990921a6a38cc8430d35004638c80108e2b1c54008437583020dd23c1c57523311c0e36d87028ef300fc8b645cb8d6a172a16dc6b905b50b7635c82dc8c5b1b7431647078db61c1a1aac6e106a91c0636d87008e0b1b6c38244ed8d6e13b22b2c6df0ac918c636e86308acf1b7c2b345698dbe15a22b1c6df0ac5172635a85c88ba31ad42e845cd8d6a17322e7c6b50b9d13ce35b84f289df1adc27744eb8d6e13aa278c6b709e118be36e862e8c571b7431542d98d720b6216fc6b905bd0b5e35c82d686b71b841ad43578dc20d5a1a9c6e106a515ae36f856a831f10b40c747778d72457a3afc07919391d7603c8c9a8ea701e464c474380f2325a3a0c07919251cfe03c8c8e8e7701e464446f980f2321a36ac0791905195603c8c848b0f01e464a443580f232821f3c2650de90e16095819c86eb0194057815b027d0ade2d8801e851f18dc37a422b8f2a0896420878882ef190437a417582ee1bcc0ba41e18a721b520cdc5930b2a13042b4418f84f2012207fc49f08e5025642d875c8093012403c81e1009201e411280ff0092348c8dd8079191e486c6418c87031e0e0c8ed8c81015a043c03c91bb1906011c03486df0db6473c0ac819b0ee21dcc427883b0ea61d0407e809509ea121c2cb8c9e844b348c64d40fb815a043c07d41e780360f6a07fc27701fd07866918c94827b1c4c0d040ff809246ec35483091a4604e45518079193609ec651861d04ea3232024c04904fa03fc14281e681ff012413e80ff027a35dc6a582851a36187468d8d5b0d4a1b8c36e86871afa179c6ba867118e1051661f870d16f504f607f804904fa1b6c37186dd0dc204f46b08d111aa20e0c19e8b0f16120a146cb864d0d0e2c2a09ec04901fe04f411281e1028906660d481da828b09f46ab827d1a8e341c1c181450dbe1b6c2a4819883c30cf40f08058844b0a1402441e18dca1b7c37186dd0dc200cc01891ff006e329423d8995133210bc4c9413d84fa01e46478285045503fe13b8049809233b407f8cf103f633fa024c04901fe04f469b4143806a017209ecd5b03f635f2024c0ff028604f469e8d611a2201241c180a5044a07846c942259a22365c0c580650dbe1b6c3708add0dfa02545c08b0f0e7604ec42d876d033d04f607f8143044a07840a1813d237e01e436f86db1946321c8a68c9f0706066637e8b80827b1b9c37286db02f604f41c18199051e012444886fd1a8104f637386e502f604f468b8d1513a2474c65241998db60e0c1478489033232ec0ae86f9135d0a3e36f8d9f197a15240ae89a2827b01e46518c87027a327a112cd311a120a3c6b480490332359c11280490316019436f86db1966026404a873f109e1f0c2cb84f523e506660c580650dbe1b6c2a486fd170225140cc8587012a3334408422b80f21b743708ca3191a321c30e833d0ca9050e14080ff0286354419e8d611a220e0c3708b0282871b7c36d85930285089603c91bf191d050e07f8143237e1b9c37286e30dc209bc0bd8225067a08ac15b85491a2a479465d42b78dbe1b845808a0107060904654422b8dbe1b846848cb31ace05742a48994844b1b7c6a38cb11a0e35540ae83830a92268a0a1c0790dbe1b846468c8f190e453419e8224827b33a463f40ff84ea1a9436e86e101fe09ec0f3818b1aee34dc6a58d1b0c3a17bc6ba84350bba04f459a410192fe0dc44c840ff81fe) (ReplayFast.packedGroup 6 0x49f635584f0a4f715cc25c84f0a4d30fd49345271a4e243fa38ec63b23c9126e38e849aa2670884899526d8d56146a892c7f10f320b0288dd12524d90fe61fc84051c89441688d91010822441288dc407223544361f883fd07f6443293cc1c7058249de8a685c2a24b0fec1fe83f7224949d672d83ed1c9d49be9378e56a4e7217c0c7c18f0eb936d672f844f1b6949c62079104a4df392c1f78e68a237102488d526da4da1034207911aa4db44542089118a4d71f148fa916123ee002407e526987de3922933c5a30b9549963558516a4b3496470e51438d72450a931c79105813ec62b98d06956305845584ec5a4c63ec40af8ec4a4c705840ad8eaa9bbb35cc2184db9871e10c26d3c1c5244136966d28dbb1b4605746dc4da59b4a369c0af8ddc9b4b05840ad8da4956301d455880d6a4c3015430183df1cb5497e3c982b8a4af0d8492b525d8c76172292dc59b0b7532d665a8074a2570fdc1fa8e6aa23f190c37a4dd781a21362653c38b194d37266918d40823f372408f8dea9b8b375c0878dc4a147139437a50a1a23e428484a85d52145447e895911d0bae447a895c5d90bba44aa92cc1ef1c5d350e1b38d42a4af15c40a58178a4ab1e4415d42e385c64022788c11502423c426ffc1fb1bfd494e1ae86f4a2870d948a152519bce07ec6f44fed8402084c7f34df79fda37dc100901ea49f15c437a524d81a2489c3cb87ef1b2d3d367a68dc104023d02925cd91244d49260fc81f32075346e32181d11a360b5a923c6430ba149162d185eaa4871cb43e283f707c2001402b524187160fb41f0523f81e203ac91cc57509d548de018805c80b700dc02d52359fea07e47f752338b56179a916c46124570e4421f522986c2450a912c4c324470e64358521f82d203d290dc6b10c4f189c90ac3990881484e411861ea423208c403520f90221e3a906c1070611482e38787111711236646c8071117d461614f813b23092fce2ce859f17e5481e32f8700a40712e435851ff8066017a8fec3a709b21fb43f888130f32170434b82bca3f30e9c8f9c59d0b7547c6260851aa3d71bc4377817b02f200e404351e9887611ea8f2c5a30b9147863ec881e9a4b172c2e480431a49477e2d2822f0c5934563c988151a2a0aea698c59d1a62187a8edc2a701c20b728ecc64b0b3e187a8eac3670c8a020413751c787720f2400f41e78026079a8dcc03d0115468e7079199a0f6464e1f8907ca2e341a483f861d211145be18e81e5210d45b62ce85bd1a47348c41051698c8607441384f99819e365a74ec53922a53a667cc8e9d08963a627ccc44d089e3e628b2c7c322bf1fbc269515b8c761bd278cc6590d0d39f67958f1902ba39f26c0cd810f2d45364098794a01f0a6406682ba9f9f0a6415d46578cae1f249164ecb9e4a057473a4eaf8b3a16f26d0c64303b9367e30485bc9b3b10bc2a54d9b8a6e461a6ccc6cb2325365e256852309a936562ce8221085e18926c9c2bb1b231e643f84d8f90461ea26c6c8130b75362e0e18d409b1308847e74d87889e135a6c1c7a50f3936063f784d49aff13042b44d7d82c2056c7574d7b82be3b2a6bcc03d010d06de0db81b90d6135de0438367010935d603484870f9d35c61298086841f083c71781fd20ed083e10881f7041e38726b6c60b0c0a2f3a6b4c5f90bfe17cc5e44d679ace35a4385870d174935a663e87131751359e38787090e222e9a6b2c4c119d1358e2ce85c0994b010c57a4693889a112c74042ed994a0f82172c2e50d260bb26b0c023089a01d26afc5490861357601f80f0926300bc4984749880e134402b874901ad11be23780870c7e129a6adc0c502ad279e02389e69aaf010c00f4d558b5a1ac26a7c1a5047e089a6a6c48d0baa0f8a6a5c0bf02193526150836505b1351e19891529a8b098c0434d438aee02040bf4d418b3616f23ffc7ff102d34fe2cd920a9a7b13042b240f58172053a077c0f5002603ba69dc4bb0f4134e625d84ea9a6f18cc37a4d318b7634be40a88329a5b18ec34643dd8b52072c2e543d387a6005c1ee4d2587220f52691c7990571346e35685ce9a33201c3eb84569a2f15b425d84ec9a2b1a5c2dd4d138fd220642dd869509a5344625d84f086870dbc1a14d0f83a20b72686c4b909dd342635585cb0b92010c1c983d49a0f12e42764d0585420b6a67fc8110f0933f61e585ce99f7465c9134cf7846a0d6267ac5a50c5533c62b88ce982961592673c5a9003d339607284f099c716a42d3801e99c312ec2b14cdb86be1bd266cc0e705b9335e069816699a71e341264cd1846a18b2667c5a50b95333611a835299970a6c1a2480980d2019c66447ab8f5620246634cc98b3a1892663c4af0aa1330603484890f9d32fe00981d6997b15bc2b44c45988a178265dc03d01090dde19e8376996f0b4c01f81dc996b1ccc3e04caf8056011c04c8caf01f632ce3a78730995f05840394ca98b5618aa653c02907e20f8c652c71b00ad328e7638451201d32860188084993f02fc0a74c9d8c8a11ea64dc66f0baa194a58fc073163e067264cc50d0ac5325e0ec836503b2076c15282d895bb18d456e4c95829e054c0638562992710840304c8f8d0212a215bc5b3056d32362da86b099171bc43424c898aea1bd2643c36505ad32161ca83d484db098c1364c83904e3206402854a98ff)) (q (ReplayFast.packedGroup 6 0x462e2578cc72316134a611c57f184547a626281030a35477e06980d11185465e02c8424a2df441413f870519dd443659687a91651441613a8c9aa16f2e0c3868c54a0e3332c8cb92209a5f34bc3125041852609ca81bcb6520571c3460745df87be177a677d02b0e2633ba815cb8d0e162e227f6ca8b0e1a2972778ca5d17ab1c4c5434bcd979a2f5276fd231170d31765c3871318b93b562b286a10dbe336a768c30d1f9d3aae1898fce9c570f3c70bc1d30b9d381624f83c3084935b60e28f3e9acb209c4194d01966233fe3868b0299f330343888b6499eb1c445c34cef98ca1c345c44ced81a2034c4654ce981a613648c8816299a7449426c4ccf8e122db264dc2810d0d312626a830b0d320aea58fc099163d036e01780da94bf028c9594a058146490a45dcfed246922e6300916e870b027c1c248b5891a326a455c6ad258d229e24892b6913707f4924489587fa49a2441d10d220921f62b791e890f71adc90148738be635b2437c09d14bd215631e8854909302746244847814e21222c5c1930b15210e09088469073008c42146238ada188a0d9c1b3258920de23f92a6834f00ac0d348098c72477a3d4c5f11a811e162b88d648ecf02fc082467b8c76333a07dc04701f519d60328cf900ce33bc13e8ced05023404352867a86530a8c96742578c6a33d2126c0391409092e125887d0c360ca2125c24b10fa0194034806300ce1e1419488950cea3c0c7738ead1072095c43d824d0f521e1c44183511df21bec38288ba84af018c03380691dce21cc3218257116a3b5440488370fb2115c2dc8f048ceb21f4125878510e611243778675107221ec12687670f521e1c441889b10de225c43c844291370194031816701a6032c44d88a58886110425d8899872213c244bc443088200741cb8ce9047520e644b889500c6019c43e824b0cea18ec0ec88391da1225e43e832910e601a4031806704fa2264248867d08aa225c3e94899850209d434548978bda2044454859f0c49225643e824b0f0a2254194889710e61124377806500d235e404480870072229c43d824d0f52201c3c38883113222942a88cc7095613c444d48a790e618ec2248087007601a403388a7107240da453c449010e00ec018827d04ea20e403490411c0a07e481548998296159a44bc8730dde1ba4371806900c6019c321863f04ce096c45a9037101220dc3ec84570b7242da44ac87d049621cc22486751127021c446c017088121e637886ef10ef052c2b286af22cd20e60e281c110ed1e1e032806719951e1643e824b0cea22b431d87850f0e0764034806700c63b9c4398449206e20e46a290b700620834710483980ce01a481b88730cea1124853806300ce01a4773808700620814710478790fa092c33a827d0f0a22b431d878704ea076403180691daa3b7c0f78ef08f0f09f44398449010e00c401d827500d21e1c41c8e0503f2410241cc1ef03e638aa3c3d02b20e2081470b478590fa092c43986750892019403180670882110c00b83990abe1e140438ea28f0b0194031827d0502021c75b8eab1d4219ee2ee85ef115109360318067044a070412646758c7e22b2125c87d04960ca2339c1c704990ca643986ef00d2018c03388ab0c7218d443a88a7038e09343c387850f161e4c8c487d908ae0e741d183ab113219cc27584f10cea032c457886906520b02339c06500d212ac25d85511145188e0a592ac849701a4033824b0c4647643128649115216642f3424b90e6092c3398833102a229c2ce8d9e8ceb229c44983ab0a762262339c64310e9092e034806300ce19cc3118839106e1e343ec867b049519ce03180670ce619d4125467380d2018c3c587d90ce61152439c8730c76190444b8713110921ce453806300ce21e444688730c7a18dc45c887b1012071c669883890e722340318067112e21cc31981c7112a093467f8808911b18fc322889690f3223443c86390c8a4b4c44a488d80ce018c0e3824d0f0a20444048713111921e6439863710f24b4e404859d106620546cf4d9781a2365a6cfc1c51b3d22364468637110919ee33d8454a5a314d427552cf86ba0d4a6c5c5f71b154b3640c877a81b7134406d52cb8032004c0ee52c980321b841ad835323520d842608150a58f0a041ad52c585e207b2961c1a903d94b0635685eaa57f169431a85caa57b0a8c1ae8354a5771bfc2c952b9898216342894fb58b1a34f2758c3ab1ac535ee7588d7b1f69184630385fb0c2231aa95bc3f724e12f4e5e68bd30c962f5a5e6c64f0c9a2f328b5c5a30bcd446e88d916a9053446c73388291cd14ad630a8613179518162f886070c0a2f426b4cbcb1ad22f1a959c40d09394ac62109236a55f06ac0ed52ad89761592955c6b1072a4aa62d7801ea54f0e3422584308ac3031c2b08156a54b157c2c94d1b86c6346a951c6370b6210e431552a1807a020a94fc5230a52303294ec57702fd4a6e2b984f0a53312bc26952978a8e163a94ac6590bd94a4e2af8150a523075c2e740118022330a76fc06300d23b7a885c3f122153ac60b0815b1d614a3e3578308a51b064428080fca51711648a48d1707a949c6938840308124462944c4cd01ad4a1e2b78478a50b1ccc03941a782c24a12008c067034e0042942c09900e94a0e2ba8d06a503113c03a4ab180560264558527f8b92) (q (ReplayFast.packedGroup 6 0x1e5411287d7049e4c6422a4969a60610b44b48b6714162d5455681c700e20a644c28795133f0c3c15c4969a60610b460289691446071c03889850f2a2b2c4c5c299061a0ae24c2c59d0fae208c509845492df0a6418681c7057125a62ce8a1f147e2b0a4b3cc49261a29c4079cc490ab21f4c981920701e627c44b389b712de27844c589df13560eac0e3859b05320c3469185c092cf1f4c2168969134e259c4cf859d14cd25a621693030fa627ec4c2859d12d227dc06888bd14cf071c7588f3b102d26163e989d292d316744b48985147f071c50bc299061a4c7415c49fb8e22269c4b3899f17c226024f8c9770fa715c444b887681e715649038c49085a1f4c07989f116ba285c5c78b970756071c038859b08ae47842e049f1885a4c0c0698c4f17d60eac51b807108ae1f5457187931da11dae1d580710ed503ce62485590fa6034c981842d13e203cc4fb89fb075628fc3ca87ed09b2135c28e8699095a4ae415f81c7141927ee2ce8aab14120a640e38701057e1924909879493ef4c0c21689fb075628fc3ca87ed09b2135c28e8699095a4ae415d82bf061a071c4fb4a3f8b3a1f5c4118bfa94274c3c30f49fb8b3a1b842168a21038e2fbc35984410e020e5c1cc86490d62187c14b88330f260afa079c42d0ab2481c9818c490fa6034c50989fb00e20564220801d0036005c0ef808b01e6070473a49fb947e4c7c4fd4a1397e64c7453349fb93f63b445094a67958e3b445ac49f1a40e3aaa3e9d207085a1f4c53689f1151a2a441d580710b36115c3ea88150fd616ec2f985f51526299c8c381e10a3a45d453d47d3885a2a0c2ce8a6b075627bc03884570fa63cee408931a9a2b0c2c3ac47d98076022a2acd037220a21dc2ac89d718924c34624910510ee15644bb842d12da26d44e9859d038e0eac7588817103e20443ec8bfb8c3e4c3c2294be1838e0a641898d231d6127e614c8313057121de2b8836110ed15662ac8ede8fb70e5c911455998924c347f680d3220a312421693250fb63d4c4fc86f30ab2156c1ab916706d60a5c35682a917c201c468a8adf0d8a0c3c15d87950f1e208c3cd929105ce31340f185ea97c32fbc5f48ac525ea16740e386c50f2a1e3c38c8813095a358c5f083a724d22eaa4fccc491fda3d4c3ed842d264a034c0ac89f90e1a2d640e3930718921b845fd89e30882007400b839701e6077c2b28f3d068e1bec79d4f538fb610b47f68bf113f301c468a90b68fb731248828fed01a628843ed86f30ab6459c14b82a9146a27e418782bb0f2a204c0e28eb08fb731247f6842d264a288406981590fb61c3450983ab0e1a4c1c62486e11432278c2208017072e0e4407985651ebe0d1c37d8f528fb7312451e476b81a6115c3ea87db0fd61dac26b8cd7095604e42b253258e221c249928b6100e2315468ac1c707563452992c7090e22286a986c4411dab007400b8ed4a523167c328861e911b4c34446889325214c8e2b286a18d421bd298cc28909221a3297acac51442071c14c82bea5230d840a580f102f93b561cc8391252131261af92f51daa312498c53218e222692755c0d30e222acc5c28eab263f167c98ec79510464c6e30f86490e014c5698a82bea6330a4c220826f002e021298bc03b01094c5634c84d6a61f19242488684a4371fbc26c4d159d62478422b4c49a5ea0d7c6248cf9243640da624d2f51daa0d7c68a921b261e3b7c7f68c492623277438689a4989310b410f90b7199220cc3f5879301a6461c3ac851d189149261549248a6170e642da4d15a626345497a930b1daa10b410f92e525c24c0c98a89db01a64c5c62c8ae70b3e0a6418693110c494c5e5cd8abb0b3e18944198793061e3f3a98ac711170a2694559859f01a63aac90786249a2b087c97a8ed5085a4b9490393031a2a4c4e67a8c5e9a2b4b8468a931301a6276a989cb8b15ce314c14c830d19924c4690782ba9a2b1c449708b83134a2acc5c28b5719920eac06983130be634544194bfb96be1c345fd530f9936094490a85caa61b006c220530b8b461724984c39108814c1e264814d0ac94c160e28d40a4371b84359870513c61c041a6855924354c0e1bd8704a6030eac8ba52ff8dc20aa46aa4ed58ae2052c76a52f586be15bc8b7887725db45bc1af92ed08c60a4c13752eda2de4bfc97a837d06be4bb297ac35f06a61a8c3568cdb08c6117c13885c925e94bfe1af86e10ade278c972916f0ade336c1af86a306fa0d4a97ac35306ae0abc97a81dc99b71b8466d52fd8db61ac297dc197128d4be62bf854aa5ef20546b14899803e03ac44c52f580260542979c01707224bc2672c573079a3392978c4f125df02e407552ed8dc21bd435992e4a5d746341a24ccf98161c3c6064c17982e1c346674c1796de1c4460b5219a4321c4c3888c62a4332e2c3878b88a42f48643869216a5cb4b94974c71125cf1c245c652e597161c3463352e38a3a461a970ca8925bf1c4452e52dd8036005c07852db802e077296cc711173d4b5e261801ea5ab0e6422352d386f61c1a967c7ef103d4b1e9088550a58b0e6495bc3910b9106e60dc81ab0b954ace05f8150a54f489422352698a72144a924c6b30dc21ac2921c793058148d63268651179d108e02c842291ab034c06888d4a407007c158911b898a1ac2697c59d1a5e47e2414d11b1051) (ReplayFast.packedGroup 6 0x4be661e84af18194bd645c8b84a5a7488c1a945258a4a4bd4969452597fa30342928baea5eb14842958bb2a5a72f0c28f8c28860f041c1834f8f8aea4bd41e58f8f01ce4b4a97ac57506c24bd47c7c5750dc20d848ad8f8f1de14bd615180e709e20b74979c4bd25e312fc8a34a7991ca14a453c51e186c205e27c7cf8f079615d48f0918709ce4b4a748c3612446007c0a3883e97c30d84748814717c14bb697685290a622eca976c91d0a4a24ea5f0c361020e2f82969c361248735e40bf5223855e0ac400f493d86c2224c0bd4925927a10bc49251e186c21b842ba915b24314766223847a9f1f1b841b0857523c2456c7c784bb0c46052c2c684f10ad23a44065842d1e7a11041cc883f052e490c15d87950f1e3174411879b24464a441b5828725da179c38991d91709490e18788f706462aca909cae7061a2e2a7c7cf8f0aea484c27583610dc2456c90c85370b1d484e9218f8f8dc20d842ba91e122b63e3c27584f12426032c06f8f3d25220c3c62e921925221c1429b91a705320dac08484a105761e3c3cd92ed08864b4a976cc271b3225327c7c6e106c215d48f0915b056a12f425f84b92606317490c8f3d234e111408484a125224b4c5c4830d1f1d4b4e389890d16f62d5c5a38b71085e124c07c8f9e9f1f12fc25c810917da30ec613894d085e03e41998f8ea5232b943898ab2a4d30ccc8a952438972163a914c59f1ac9488e1ab921b850220025f0c2a906f62f84184521385524b4c1bd828106a5456e35a915aa4031ad437082af0b521ac28f0c57506c21ad437086f50c7633ba8b7c63b13c5457e26e9186a2af070415c4f5f934e17227a9c4b90a6e13aa79ec6b50c8228fa79dd15d03ad3b5625892f89d570aa41b0835306aa09f40a3920c9d230aa41bd83549b270aa41bd83529a4748042124d138f221fd2674c7f71009339e31f8cda97f74b142204bdfa29a350244cc6e117bd03ce0798bfb08861adc31e8573147e111c00e801b002e0e5c44c4bfb81e615b431184bb0aca4bcc5fd8440989303e47484bfb8c7a307431e80f30ada188c25d856517f61adc37086f506961ac431e930b002a4bc422c8c4899171c349488b849893455c6454c1d8cc217b4608c2770d0d2fee31e856d09760f2c2e8890325e12fce00d801701d52f8613e835297bf0aa443d4b698d5a0d4a5b3c04107ad2b1e0e08a3c95572ef49038bc4930b26146b14a2585520de41a9498798ce4a4462c49698196345a481c56d09761dae021803f09e103ce4818c0901e61dac31e8969130e2892549d2cd042d28964b48903144a481c81b4a25885a28943248c070b3e187c419881515252896380903692d31dac31e89690d66289466d4a93980a362c51149f18c761a124b4c90301e62aac5638b6716da2a4c4819303240e03cc221896913e12d9e4818acd8e223032563c903182d2b0e32482890d112ab6154835a9557240c5384a9394da25a42214a8d951a47ca548c3a723f22a368af881e94f712b460e4a6d8c76261a4f0cd150571240e4f0890292d318f4149896894d71c442908b708f931c445c147c78f921f1a481c0f3120618f42214a6781a21352481d2e50d66240c3b59311147f1b849144a258aee4bb2509c139043e459a4fdc3ab1a2525a6976916f23a9240e76f890301e625a44c3ced5088d25a63b589031fda034c21689690e1a261c85b49698ed6240c7f6842d01a642dc51e89691719240e0ac80f325da110a476c0cf11d91dae22180f381e61ba4377863d12061daa4f8c71114162d9c5b48aad038e17cc14c83131b911dae3b59036912f033449648798dde225c43c476b8ed603cc37786e90c7a240e37087050e02110431383970aca0d3c358488d843e33223b5c0f30c7a18fc216888d13e2275c31e86ef150a240c4fd876b17d527ee31d8c4e920718fc48149f181e618fc31e888d1fda27c44fd8a13038e0eac758881f10421fbc3cc8ced2629287e6c984d8942703cc31d90b693f703cc50989fa942f12b438c4a138e1a18f45ab49fb8c7a2fc24fbd21b103d27c607989f10e1a18fc50849f181e618fc51e488d8dde2232079c0f313c3198c38049df8b3e1b2438c48e1863e23824e1c5d10b960f3c67340f381e640da4e0c299057126168a682c081e703cc4c2931106c215bc0a588770aca1abc13f8354934f1ab441f49858dc23124079856f260e26140ac89a70d6a10dc2168fed25ca3b7c37a80d31382277c4e184c11a7a1d641a5830b0d6216a42d1801f170a0f3c94885d1106606f492149df93822e324e1c9b725c927069728fed01a605643868bc5136e34f48c381390a3a03bc4a8819719d23cd41f78f2e936f14fc8c349a78786127c23e92011c092616079856f130a269c98849ab8e1a27724d3c6e106c2052c99149859dbe31240798fed216e034c2168985130f28440e392e5130e16743ca88230c3e19244098d63074e093c5a349879a2a0b024c2c42d0e1a28f44b4c1c70b3a0c8416087951026208c6b1861f074e19244b449739b26365a4b4c685093e2f124b3c7f10eb604da3e9c0f90fe21d6c09845598c1647e222ac19711c9093e24f868481e731242168559240e4c0c3e9930d01e6093c4b589c31382261c4d089bf12e6071c2cf8a16849f31242ac930d01e64c0c216896712d228945ef8acd18222dac0e380711316))))) (q (q (q (ReplayFast.packedGroup 6 0x3b5661f8bf1111a303a545c42f1da9217661f8a3d0b3a2ba4615885d15152fb65f68b64a6eb032c09c91e097db2dc45f6852312192f9e5f383a317694dce5728c3b150e309c42ec1c7053212c4365885d13154dc62ce8ab316f62dc45c48a5d168e12c436581c70532181c38c88171d5d283e29d92688a5713345bd8b57141e469c29553538b1e1c1298dc29910b92fb65bd888d16ad01f603e929c8f0b15d407391e083371e141b084c1029620fc15882a905464c342b886e1033647840828bed26a64c6a9b7c0d10575209e14c86cb104d4db62ba84b90a6e13b406f936b820a145a9b4c5371a0d4c6e2208517002e14dc98d5367856220fa9b2c57726b94d8e1988758a6c3039c16c4f53819606f416e49858a6e3d4c683839d019626129a9c57706c23d4c0729353107d4d7e1ce85c0a6bb18f44f1535b8b3a18829acd2130b2a33c29abc14b1d394d5621b9222a6a70eec911535193164534757534f838e45b2966d2cd04394d363078a8ca6971e443ab534983ca17829a3c015003203c2996c7db088d485e908861e9f1f0df4400828106513a761b0883e982f17d46a04a6d838e2702509ca130fd514ae2ce82a306c229b42ba80e705ba47840de852b02720ca43f58283102e17041ce83a309e21aac2fb85eb169529b63078b40941f167415183610aea039c16e91e1037a04e42de87eb102d223621783ab2532462c3f68139104622348b349df80860e541eb49a786663a72467c1c3141d20468e284248fd7462440889de8d9f0eac94c92cf0b8514ae1a8921a82fb0d843708f8f1e7a1fac467817d242e0a8c99a9329107e04e40a38d670d9e269c60b8a6d0e122fbc2958bc294db2fc42958bc4934f30fc3848c3c919f1fac79e8f8f06c21b8476f8cef206e45bc2b88145095e4d142178a6d119e04e489f88071046269c971918a934f33bc1ce930f0e3a322a467d32d0fd633bc31d8361134e233a996ca6d1e7a3e3c99689b694db1fac6778a6d0d9e4cfa9a2cb570e1a2fc2536c6e106c21fac677916f0ae229b23f5c3610fd605f415186e12432456c41f816b26324d0e19c82d8a64b1c445ab47eb8fd63e3c5b2871318163cf498c9325267d4d065b88713184d1fae98c87590fd60cca991c90d1d571c4c4a64bed82f205ec43cc03901e11fae7c78879230e3cf49928361054620fc09c93290a3a3cf462e8f5f17da10bc3f5918b0dde0e747554bed97da1c4c5ab47eb895e31741b082a3107e04e4994851d1e7a4c8c40287eb09aa032c7c6c08702fd3d7e5bd8713187521e698c8f8f029615c47da88791ebe3e325e0cb470e262f027c6c53f24d13d7e43c857124263d7a43ccf3d0dc21ad41b085710dea21e498c915b252231740a58fb505464af48b3810b052a1bfc13e916b1f1a1c4c6138a39129a315c07c828b03ca3df299fc3330eb1287e0688a1ea67b172402181d6a6771b1c99cc4ad22c94cde3ac93190665147e28f8bb30a4624727c6c29517122844559890d16e22e1414680f90c963e3299ac3610546052c41f48798ae2052c43c8566a64b0d84151883f028e1b843679324a66719242bd8700a65f130c8a34e9181860422579c4c325f91b3e1b082a326523a4431d86cf24ba172c0a38af2930f130c358452b885e0e84991918b100e14ac2928823265e261a998d1c90f814cbe2d186b50d62130c997451f8a3e14b449d532d86c20a8c9948f8f107e051c748932d265f0f548a385cca65b130c35a86e11d221ac2994c0e303aa0b72992c6b522de18ec0b58d0905ba1ac42d39146a63b424c02d8e1ca63703c40bc499f853207044cf521382960d8490952f98af60dac38249df885e44fc2a7869513bd4aee8e385c89d573a442e44a6d8dc20d848b785771f1e29b495d81e106f23aaa95dc759055218ec68489b705020d4c95d82f70a3525ce0688972a4271abc41f4f5f86c2052c4d38f8f0d6a1b8435892010562471c0bc8d5d0b99233e7af88cf0b9529b6154863b0d0e0de413a835282fb05f490c857106c21b848ad417d82fa4b824efc57b263505f60be86d1987a0c4e3888b7a82fb3cf4189817d25ca4c64573829914763e3c1b0921924261b3c09c89df26491b3e31d883f1ebe0abc15891c682fb05f436886cf25ca4c4c98c8f3d0e2248645ab8a6d085e0cd4870417da5ca4c4c98c8f3d263a12bc388836124322acc1938b570c760a6435f842f25f20e740be531986c24c6298ec7111f1e2d9297ccf5f0b9204e42cc9183227d497e2d185cca45318ec93347d78c761742189d2e126523cf498e8f8f06262b9c5f78bc325f230f462f8299074248a43eb93072531277e40281c124bd1f5e5f7842f0fda1f9c3eb918908a6152c896857b18c6481c4ef8c58a4532fbc2178c670d8a1c2c631863b24521c7493380431a1248040eb522998b248a44c348cf8086233a189c71116f61c445ab8ab305320c4c5288711262610bc0be932b87422d1a0bec3612532462c3f687f102721f5c3cc89a708ae0aec15c806b019606f40be86ef0b954ca67c78cf8a64f114c3eb87eca64b2fbc97c8c3d227e317a991c4af227d4c7e00a801d07a94c761b092e52633364c1bd921aa62b1ad42d186b0a61f2fc41d08bc4a61b16343c25307a60e253a528c52b11c314bc48e431994a20c644704a51865a2942983c52d17853a462d485a71d21) (ReplayFast.packedGroup 6 0x1ac2711d3371c454dc6156801ea6db128c3465361a182390c0fc908ea0eb376c2808e5a9c5b38b483a82131c3538b60fd82011c594d7e143804891c323845d7535981ce4d029aacb0d06e62aea9a6c2df05ba0a8419c5307a60e30329a0d1db05ba0a9400f51fd97e210bc61f4327864e47f299bc20503de383a98dc0e705bd4c6620d9186a5b338e485e81f9210d4b3626282ad0d61433686690fb0706407a95bc6af06012a661b78371153124161b68904a55324fc948c57f1275388e835889b1c4549de93b88fb862a0cac47d527795760c6c48b523186e20dbc552420f841e085410881ff1c1902ee05d80bd0d61486e31c86dd0de945ee8bd906b0402388a909c5771939484614d8299153945de0f29176864f0c841938b8aa3fb2a241968a5ca33713242b2430786760c1a8bdc1fb0426383a79ec3670b4a18e411a862d1e7a052c14383569e7b3cf42d28639046a18c495b843ea26f1e043b64319864e0c62491c70f226d247e48f870b12453b5693b82b88e3f1b2c258842f0afe1c7c76a4b4396862aa407c8906a0a31c3c96c504b829615a2619caf1186603e44af496f8b3625ba81ad03520a21874825505d8b3a187a82ac5f518e93b562bf8ed49ea7214c3694c1b895e12b460d4ef185324d3a76ac4b122f53ac606891fc9d3b3a7494c47a9a3861ea2697c37d131525be365931b12dd344e25784b117fd33961be921b06a532062ba84ec98bb251c2948c20989f484489f4bed8356466a446c88d05712fae30f92110a9d2fa63588be78b5a4aa207fc63d078203fa5eec7e709a92b1e294895095570eec2784a8d803a076a51bc8150f260b0415c80cb0d2e4d7c2784a1781f23daa509c5351a0d283e381865f050617b24d3ca17102d05f60be89a725c927861d589f71d61269e1be817d2432262e3318800930b197c49ec2790d0d21763da8730900720643f48eaf1ea613523f5c63d147d1e1619c87768d8b1b143658c2a8a57364426b42e9895a16748b242bb85320c444b9419ba59e3ac20bec17d0a5642dc98c82bb26da14ac0be86e106c22e0c3898c5126ca2fa462782bb033630d421781e11776110c51a8c0507a60e8442e8a8303b2070482a42bb8a5605f4370836117061c4c628936517d242dc98c8adf18421fac2ba885d15061e1461a935306d612c414c817d17060c343658c4f128e03e4174879d0f22200c15d9375227d1e16295817d17061fac2ba86e106c21c4c62893650f092176295817d1f1e42da3f5c17d0a5642dc3f5837d26a51fae295817d1842301485b931915be15c499a8d128f0b052c25d893d0ad114ae0be898b0a561fac0cd87851dbe05147f681e1038a21742ba898490bb4d146778edf206e0f4c25783ab085e358c40b91890a9615ec07983ab085e076482a47eb8a56262c359817d06c21b843f585750dea191c3c293591dbe4d140a285911fda10bc07991a703b2269c3868ac710ba2f124d3cb71171a07142bf905c911b45346b1485d8c1e417a3f5c52b13160d843c293591dbe40dc9a28145095e10bc3f582a9134d1fae2ce8fed028a1fac3868b71156615fc64047eb90ba2e323c2d3370a57262c1b082a30a561c343c2819b0f061fac6308951206e3b540f0852d17891fae3c28783033614ac4c5817d06c24c643f58a3718122fac4a58c3903c2070c5df852d0c1e1b3a3f5c2a303c20f4c3f58a2f1442288c46e888d14391fae22187eb13c22b623f5c7eb125a249c48e842f0c1e47e46978a13102d1fae3f58a0e911b14b444647eb885e070c5468baf1d62205c41f81390fd52a361d1805520aa47147234a0f97ba2eac25783a70a5a4d324f0c93f17ce2ed418b81c30516358c307805525991e16151836113c21e1407391e11a960b745468c2512962b8c07c91a7177e183c5074a8d86c20a8c4f080e705ba06f44c5817d0dc21acc2ba86f50c8e1e140a581390a561c347c78bf1185630fc51e8591085e12c42a88805102a358c6c583a3234e2aaa507c055238a376a4f0c52b131627849188a3718122fac612894b26324b8c1d584ad15c6134c18b86cb01f2070c3f687e7266a204c3cd93530b820dac34b82e893c314ac38682a313160d8499a8f8f12a230ac81b85231da914ae151898b06c22e1c5ab852b03361e0c5bd8b65134f4b8c446452b921a262c5ab8b8705460d845b889a70f0a478409c814b15662dec36580f9096244fc2958805171a1fdc2bf92e30a0d269e4c58b8705460d8499a8bec93170d84370857726ba33bc62e93192522484c77889a70e2628e40e3898b230e1e544098d6313c2366c29c8c0b074e2f024f0c6e106c215dc9ae92131de2269c3898a39038e33bc98c929118ba16749a0937313c2339460549a78dc20d842bb935d19de4c649098c5d14222e24507930d1b364ddc7af84af134d283e37083610aee4d749098ef11422071c6779319252231745b889e116ca33945079370934f24344d38a8d168d278614c859d095a1b2c34d879913c13a769678d62930b1b64185898499cb15d40a584bb1d3a15a467293548e4b1c9440b52138dc20d842bb935d1f1e33ba8f0c33126c1344e0be8b8315060c3414c84ad0d96052c90991e1128e33c4065852301f215ec15d8d130a0d4d660cd9358a6ef2d945388acb038e4d4430381e1175d2a3630383a70a5a2a32640c8271901)) (q (ReplayFast.packedGroup 6 0x25ee4e380d112f54b1e33085e8a55300bc9f25141a55225425f5cbeb085e450434a92c697d710bc5f54345853608841a254498c7216ac31653498d924d22a23c6330cb6510aa22c63b2887508c3434c11850a3042a20c5ab0cca18b2a1fc6b706ce3222a1ec1c5061e0a648b6543b8176007aa1cca0f264550de33285e69403005450054358072022aa19c711121950c615282d6a85f190c0e89266a85b190c2e553bba776007aa15c6650bd12e5e0f2829f05cd2c1e50a8b9704422c1a92cd42b24b23822a15d42b03f207cc822542ba062081483b5429a69a0ceaa13c1a9196d509635b86df0ada1bd2a11c279100138161e18e05238a1742a10c6ef0de609baa0fc031010d4f56874839100911c96257859d075616ec2178724a73301042754fab86e60a7c19f4d9d89623672752c5ab27313a867508ea502be3eaa968c6410ba142f605c80bd0ac940ee2ba84f09f5f12e49684ca98cb232a2750c1611d4930560b0815b1d41256e617895b0a4630525cec43707352ade5ce8b0706e62ada108c185014e1d12101c6c903ca4f520fbc203042207dc85e81ef210d0846108820703ea41aa108d03b03f64092101c2030422082c0ff9022840707dc0f8820320ed226e107889a83ef411481881f7209d13ce2b984f29d870e8c2dd4ea99d52057c0ad8ec29d533aa40b08fae9e3b3c747414f179e2e39da790ce891e4205747994f239e3605747964f1d9e5e057478e4f179e2e05747934ea59d7e056c7524dd99e6a3a340ae8f228c27184c6ec541d82c2057c7db4a8f8382070c54746138c0218343098c689c6f00d479d4dd99bb231bc2fe8c6a9bb317dc3048c749ba3183c637484183f23b82013c02700ad04b6169884081fb03f40968119022e38da096c0fd1ba204b46ec40fd825604a408a8f90816b02d407e541b8abe48aaa0ccf6507ee3d82789c1151e25505e2a381509e1f008c02b4ea38026505a6e7c29f068137067878dcf1b812f9603380651d45077e2e281de959324a45f280f91591505e00d83d6a82b007400d82b30729504e3de8738a823190c2e4540f814e0672a06c0bf020d502e01980f0a8132e344ee819712a11f1e1f984968ca71f1c32953e18c6a4f82a03c6f10d19501621d8cbca4ab034492a41df8086077aa01c1e903ad50061ae82dca7ff16b42f54d4981ce352290ac6ab242a15a24b3c6df0ae2278a407c96709b116162c2814123ba203a8f0c2a123c14ff62628516a7f7010c9ca53f988ba129a9fbd18d0a994fd62ee85d721b54fce11b822d02f94fc631e864505294fbe0b48150a76f46a40f6538f804a02bc0ad809f02824edc02b4191832213ec9c75241891649029f6c48109fa49029f5c485071e0f829f4c0af030205021c2c18707094f9e05f92928e9300943a453e587160fb426883ac81f7069c65980faa7c711740428017087d3c3e09081151e1d4f862d2862ca7bf196c31652ad8ada4ab29eed17f02c512ce05684b30a0d0d561b08354a7b70f1492e53d98222043c6fc43058d5a0c129ebc29b0e314f5614f836d05cd4d6e40c88311a824d6c0de821f04d54f4e07c8f82a7a31adc35884df05b933361af8ccca79f08d41944b6999a208d45b44cd18c7233429d1c63b078a4792502c481140920f6087883ca73318cc9d152138102484a825c571209503fe2b980fea6530d9499452c98db6456a715c6451c5533f63208cfc90fb18dc43e41498ae205221eec64307b949ae1ae93989a7315b469c4477855e4b22023c04724d511d623b86ef08e920f60c1938e85db100c01480568007045450283f722c220f4007800305d94f3638082870e094f2e40c85c2a79319a440053c78c7626164c28702a78b034c91353c386c61bd29e0d1a522fe489a8c8c4af019e13548c891a4a77f00f40208174a4df220c93753bd8206145a9ddd37122354ee62d383bf0b914e2e9c585d09b9f04840878dcea76f477439448ef86de23ba9acc3d126b14ed625d84bf02ad4ece02f8740a76305fc0bd80b91ab94ebe02080f097530ab40ab4af795ee2ea29d6c4c30735427e8318e6903e6427a1bbc1d506ed4eae19789188493088412453a9885e4382521ca430e7d4e9e19d903a90b31e6442c86d2a74b0efc25e84f0a7471964316519b9afe16542b341498292466a4b0c9610de94e8613a827b0c594e7e2d2863b0cb209d4316539d84420cfa78cc63b1e314e6e31d85ca90df00b4437533d835608ea0d6c6ad035a4cf29ccc2a305b132fe00c8cbea72f010c2e4496192c205ea9cac391003d4e4e35685caa7230794603538f815a03f29c6cd790ba14e2e1ea85a70b954cbe30e8226a1d3217c0244397872e10fa872c10706092cf635a8d130d6a446c99747639c6e42ec0fc908286ef0d949c5413f815e04fc3b1837695ef2cf41b68af6a1a3147428c85249a270a843584c03a1a2439437e90e894f7344c53d8c02a717451c9ba9388a6ab4dc43585231a4624d529c4c0dd05b12a5e1b78a969c47009402b4b0f961e08845d142578cba095a44dce231c02226c8125387838248829c2c3052707030c3585381a23a44ac8934e3387ea103c719537f8b961ab416b537d8b961ab42d385a905ba4dee06e801ea6f305b437a537786720b5a9bac2a5054e007a9acc365077e4d629b8c2ab26e1212e01e884aa6e70bcc35853378a1a) (q (ReplayFast.packedGroup 6 0xd8c6874a6f839e1d124e2c0cf01a225da4bcc9c5019e03444bc49c5938a0334539497592ea26ec0668a6e92eb033c068897490e74a7c73c852f17f908fe4398ef31dae08fc7754e79a53e30a2535ca6b129d2ea61548ba894d729ac4964e778d6a447a72bca510806395a08fc63f0c8a129207ec0fd023d0d1614d81c7068a0884339815f057d39d60698e73a4961362738c6df0ade398e35c93c289e70f042794da3878a13bc355925c9ad3190c2e74cd986ca3362655c2211f55322629093009897150c2764b958c7208d43184b378876311a47fc3610dc21adc64448ed81724fba449c0a523ed04be09788ed06e20dcc47f487390e642a4121904490e7091412090388f67117444947b1814e312a302cd6910e618145ec4745854650022f3c1a91a4d155e2ab815085ff368c17f8f6a893b116425242ff9d1a0bfc59b8e7687cb00dc02c42ff9d1e3a3473182ff172a39da17fc5e711523a0c2468e8d07ca3a1c8a58e8107de0e2c1f187b1009639cc24e82ff19561d1224ece8d04ee4b0c24e45e78c9239d42f687b3006a06a400f85ad0bcd1ece32485ed1d1a09dc24e43e580c20f947448e831d1a1ecc73d841f1cf10f969b988a91d063a341fa866f1cfa123402590310fc21f448fa83e307ca0e3c27a8e851ce21d129b9ce831d1a1ecc73d864904ee17b2745c2c50d6139c6739818703023a2c8f58e7090b712041f5885aa60f16942e752d9820e04142869372a4a3106c251523187fa35326bac1871ae947ae2af858e8c5318a435851078cce164a655ccab04ee39ea747c2851d1d3dbe009805e9ceb3dbc6d1ce7b04ee39dc5ca8e751b453dbe6818f6b9b46084c7464e7f888e11042b785649cf33a04741838b0902012c1f48e7d04f63a3c739827704ea09e473b8e791cfe17740c2946f1aad3a8615693829d2f027c0958056808f011c1f04e938e26211a73ec0a71ce539d61008e8c9cdf0fac5924e638baa3a0a17fc183030a39bc17f8e7e9c9703049c14df5830a1f3a6abc06723ed349e1ca8d56893b39d41038e7a815302a433c849c9a4311649844cab814a39ca4c9c63d0d0d22d61b0929c8f6719dc054848100960fd40fd8e77050639cc73f8185195635341c4800b071e1d144c98e850f66112445a861b088132ae73981fb1cee0a0c73f81850152120402591f523ee019c13e8e78972b3a3459bc1f5238a39d2599ccfb22a12c1612f884a95ef18f48f54a5194a2392c1fb910694a30fac1f88e6291c34c1c4708a510a6224b2577c03f01d92bae3e48c52956f3a8473e4aa1956e2cdc1b68aee953f2bac5ca836d166527ae4f58ab506e62c124f5c37106de2a7a482cab706e20dbc55048ed825e241448c412f91da23f208fc11f1bea3fec08d8f6e823f047c08e812f1ed525ae9188af692cb2acc1b98b02926f349c69084511955236e46d8243047e3a5a46dce9304823dda46bc8d5126d0c0e9b88302917b22f446b896b01a2259246bc0cd019e27aa45ec8db117a034c46b52178962485a7aec57708e51a4e3498f5c9ec749447b1844f1d0d4946228844b1d0945ee1c58d4ca06312041f9849c9db71ae4359833a9bf71acc35c83269b5b010c1ed4da98d661ae419d83271a392a56051840d093a48bc02b49e7952a12624bec9e7008e085600783e08417082c827908703e638e2105c20b040207d4700420ba04a08347074209841240c410a8dfa841308241058e1c908321044be8dad03f636a24bec20104263b6a420cef3108236da107c20f22f64b62477c55702a523b647788f0917722ec9288df891ab2354476897ca8fb06b40ec547799262de292cc1f50402382a171c2e31bcf379c7ef82011bc90b8e7b882e31fdd379e10681f51bcd408e1b7837115393d36a3b94470c66383434084a30b2609d421d862e9e8309e41844dbf9e9a36fc6e381f91e893836319947c9bff03140a74dbf9e8207ec6df4b79a4b238348118dfe952f0dc454b4b1b96362b5c1b68b789c1b4964103820d03ea38325adc4b10a0926a65ad8071135151fe31993a128fb1974343518f8276463aa3dcbc50e1a2d1aa3cc3f707d6393aa3bc63322b1155622f855524553c8673283fd222d35ee6bd8f20a8eb0f147d75217885e485c2a5424f8c7a093a7a0c20104263d02938c24304823ce28a2c64522893e9635685e69e2b0ff49384ecb9d963c5275cceb91f4a057c79250238402084c106902284574e1c11582489e3b176472e4ebb82be3aea762cec51e3951ce70881f51c0537fe6ff8dfa9bbb0e3c24283ef089e37741f1547182ba0672a37d1f507c550de2d59436938719044e1546d893e1bcc37883c308fa174436b88549c0b190470242b3803a006c159527d8c821722419c63f13c5209e258842f104e20cc30f4cfd8ae60f2c93e8cfca8d7006c263814f197951a600d823505622b741ac814d087d385e32183d11c2d519e11a835f28cb021413854638b52072c67e54618b1a1c02a2fc70f15c9517622880faa8b7010c0ee49ef9506070c4f74a478086291c1ec4a35838a070451a54598d2e0ae2a2bc7231055342e3df87fa824f515c09181270d661ae419d8d0aa8af50cc359894ea8ab0cec6b754538ca60f92a28d43912911c6e38d93eaa89f166c8e1d1c30b75513639981a6a8971efc3db514f8902453c9f553e588d632ea176c0a305d9) (ReplayFast.packedGroup 6 0x2f9a2fccb2d0bf22ca203bc09900ed35fe1b68dce99170dbc1b6898e84b30d9c1af8fb506be0d8c1b382591b3640dc7f693111a02034c0f08c8b0eb20c2c91387970fde2a7c9718c7c99170784386930f19163276191895099174b8c73a4a9fa6562d5a12cc36706c60d7c37881e11b361d648c3830b0a3a096481b8fed28f62a7c9888e751a0131e63868b30953f0e741d391e5216d09661b183671b3603bc1af81e1230e0964379875906161bc454f8d7f085a33bc8ac82930d0e116422e828104d2050c81b8fed1dbe51ec63c870d160624344e28c8b241e489a63cd40911aa3cd479684091b752a7e379835f06ce461c54f81e123e2096426086ed0dce21f46ff86b1193a0994968846b18f233ba809cf351b76084c7944c9d8abe1bcc3788c9d250e171425486f1202545e679a93d91ee121f66ff9181029d096629b84c106ce0d7c37686e70de2501421d8dff029e1ac400985a515ea21f48bc82590c5e197425454018536343a9f7c2f30a2d3ed626086f30b1a3ed464f851aa7d3065c4cb4515898216347da8c9f0a29404e1499012a7bf01fc0754d918b1a4f3226ccb8713ae065c4a542bf89b2364415f5013a0261a1a69ed1f1153f143c64f8d3c93d727ac54f53c386de4542086c0c102194c1e0a785688a0b12c42bf8504831306040c44ed59daa4c1a008c575002131be0c08c6ea063029c818538f87ea51e29c2c43728d5080e18a82029b7312146dc4e6f890239ba738c6451ce12fb612a8bec955715cc5554f0f8b5650aa0efc1af03bd064604b8f0e8227044c0c8524189f249029c1c15b27d14df631993de99c315b46705373884247fa60fc635183d32a63198ca897cb018c5f2519d8db64aaa8bdc36526f94106156938488ef18fc82041b1836211da09fc18b027d344e35c8d12a20300fc8ce4189813251c205ac189016943fe01e839108c20f5a2abc0b902d6155a72bc55f088d39261f7917a8caf064c37e865694a3395c52883fb07e60fb47244e579cae43fc20383ff1ca943fe87f840d1c89395e72b91009b1b039406f8be68a43166c2f985211b194d2e31f943ea63f0c5c1b691fca60f4c1c0be4f33819e3cca983c645147d36661b58d98972f1b245cb52d78aea3eba951d16b050a49126c6cd8d22e94a7e30081e5043549661b38832a3fb0a7c6cc51e186fa0d5a289c4b90a25336e3228cdaa343166c9a4519f87563634980517387961c726c6cd8d0fd9445630181e5212d395e72b9114a23f1b7c25d890313d142a616a80ee98fb034c26c4c7b81a6058a63cc6f122b131d62de914d057d19363268c750ca231e2326c64d0c9e31ca63bcc7718fa192c63d505586020412809c28104d13f3e1b181d126993e5e1e1925c8a3f147c5d7892d0a4e2ff246dc57309d51fde27387f68fab1f5446d8e94837708e40dd4f878082139c8b980f0857f0a6c15f4f759fd23dfc08a8e0e867b41a419e907898e30cc46384ef386ca478259ec2a116793b5631b8a3e9d1718d49834e7d8d920b9a723c36b1cf9372614f88448933120424c4d9d805a0eb4a0980749b1f071c40c879128b216f207dcf3f1fca3b5c7bd905f20c2113407d41ff83e6083484941f183fe07c26afc50f2819000e24080029a17060c0ce4ce98246503a651c123126131be090938e96a71ab415682ab1343471c92e4945819a03444d048f38b361b1c34d48b185363b5240dc5a5166e1904983887d00760954041481587864b42403c5f31b911ff6724844d1c8d1fe674c8f968fef010496e83d88fab01ac46d8f75048a3e1a3e6c7cd11e60c5448347cd86560c6c55447c3802a006407647498032007498f89c307b118460208af48c170b4c6ae447581a6334a049c47d0ade111c23a408f8a661fec3fe87bf0ee20f84049808f0339181624584f907c2342c299458186da0dcc5a9457d815e1d22284c4871abd125605e92d688af2e5ca2b9348867f18846c7833e88a70a041438352882f0d8c0e89340882b02e40a843a59d9a113c808439f80720212008d2e918ce004429b8c2a802315cc5f8801125ca14eca3d401198c213d44ee856d09b615cc379851d07d2114c22b8543002230fa10fc0cd062204c49a58fce81ef0cc48cf4011885e12c430285810afa316c2cf83df0d8e00442a8813902762cc407b8ae901f214243fa87f91062189410f9167052e1f0a07bd24928123bcc80940118d8e0f7c2cf88b31162201440387cd0fee206c41185090c4a03dc02a8603082a105c2f1839f074a125400846058962367440287f72342316a22bc51d09ea25148a0895d0962367467491a088a7318427185730ada1bbc8f291fd18aa0e8c302845308ae01ac2219409194518162ce87d5102a183c761420b8d723a2c3ac420995322aba0ffc20b03fe08222ffc6050c2231bc30585ff18d131be308905518dd07c6105820903fa07c470450558b6e184482a5039803a08ec14092a29cf3071473c82c0a06710ec5c04af78c7e2bda817c0190026076a7d5cce30b993dae31c823506be09c2779c39908893bae2b9935c9d1f3a3c852906703e639b2747d2591c3e08348194e8da05e08047034a6f81c629ba744c65b100134de36e8d369d0f0d8c9ba82dc9d0b17342e886ad0de20b72741c3ab0b753a061e6929a9cfb087c19f4e7b86ce05e273cd14d0b7d343e0e2916c94e7)))) (q (q (ReplayFast.packedGroup 6 0x483e0e8864326fd480e0e88272a40318f444851f1895a37228a8d15105b947460738cd90d5e40ea8e3c0e719b21abc27651a59a6e05f28c8c5f724b534462b68d10a31f379c7f28df903e63fba8c5c8bb02c221028bfc48107c145de2a38140a2a31abc278512f8c8650fa6cfc8190f2251646cf510b830e0672635c0e706ca40ec35782d88f1b18fc73145bb8b3617c42dd4345902e20843d1878d0f320d125e8c4b1231d0046384801097972f2c635860f17a12f2e30185f71795229e4538e6722164462854c6ad0bd60a147d248a7914e4e3c72d50758cca45aa810c641079615cc93f4fb5878649f27d8c1e51c393d960f286031c393b2e2fb912e9d931ad43709201240506a62d481a90b953ae61bd8e88946b4a742bb86f108f927be51a89ee9ba337447654e9f9d3e057c0ae8f309d3f0bfc0ad8ec8939b27344e5857f13b9374675c816102b63a7a657d01b1e1232bc7b24d078f1a09225eccbd90c1a4ad430b8bc897b3341c6e88bd89a0f182495a4b4f82ea05f40ab497d92fa341c7d886ef24ce0f5a4bec3d907aa19049334047808e2d3c3878b50808f1c443898bd8801725f400580469d5b018c0348eac9f3f1d642a04ecd86be0d4a1d2c3a520312fe65fc860917e92936145829114993b0e033806300d23b9a741d13509e129ae1b98b0a930f261c9dd487390e629aa557caaf062a0c745bb4aaf95aa0cb45574dbb850636e614288008763134401783b09b4f1b7c358898d8992131c00f4981931a260418e89ac931b0c54196898c9b0f1aac6dd47f99d321fe474d84511f3d2e465c8860d174935ce94287c099d702dc0834cdda042405c2ee8fee99af0c548bb4ca989ce03ba63bd0751cd5300631c85b3046618b24cdc35f046a0f9a495c4c901910406080892b133509662cd81c504b12f7e67586d291231adc4484bd581e63382541c033287523a601b83da91a325e446880d311d125ee93882fe92ef13f483e48eba5da2f0a326c64d18ed235e6dc8d7327d5225e66e821c90b3190c46b83dd238d16261d589f71d0515368d5801b10bd11ce23c92a108e50e1e0e281e3068317dc5ef42bf8bea166c76142598bee16fa0f1c3211b4d06561b389da80ef0d9c1a0807713b60d0412c807715060afc1b1835f165e0c9c42c8c3d0276489c3c787970f461da48a88387234901de12c836706be0d8c0f18d9b15060afc11e8077186e273460080d301de24fc0cb897703c22ed203bcd9b00ee2ca44cb8b1701a603bc480819703c225dc588407780ee26f467688cb064625ec29681e1136101de09d8077112e24b419188ea80ef04ec27a84af01a60c8463d93c5032a1e3c3cb91890f461da43f78cc70a9a4f0c66b84d7090e113c01680770b1220343984a83857e0d0412c836706be1bcc3788b0316f626945c5813b1b362d940f08a83278a2a7e192890c9507034c257878f0f2e46243b487ef198e335c26b842d00d60e7423d8a9e94fb166c0e28a758bee31d24bbc6031e690afe1b38363057e115652e845512ed27166bf8d8304050afe7da825906c60d9c1af91871b36147452a897714fa29c48c888e483c70d8c15f92e106820afc5c58341057e0d7c59781e306ce09641a082bf138a30f44a78a830646489a4e2c341057e078c42cc0cd129d17ce3898c0a857f4b8c42c85f303c60afc37989c514ea032c06980cd26d2242253acd9b0eb229d45b249c5857e078c42c85f306ce27145418321244d2a0e09d878f0f2e1e8c3b493c3234a50240cb943893931c4c57249c583c617cc37980cb01a603349b4892c90b30d7c3788b030e262cb44c28d008d231c4c59645f386c60d7c52a81e106c629941b18a5d06c60d9c0f182bf0be607843788a8324ce366c12e90a9028623947668197202517ce9718a5d1b36183c09d8a71095e0e9c548918b150a10b46548bd4857f09645bd81e103c609641b1835f1a2a29f415f80cd032e2c745da922700aa1e5c39092e3026d0afe12c893e83c70d041b3836306be1bc44d2899712ee276c0f089b111960c8c02a81e313a6499c8f28d9b230e06f41ce89bd0a3a271415f41e385360714307922122da1e544eb877d043a086414881e3252a27621a0c36726421c442f991d122fe272412c836316f604ec30b8b7b25ce0d04298890c86831b34193829b244e21643c7869123121e8c2a692f90681216642c92268be717cc3888b4704b22dec379947516ca12bc8e88367134a04ec8bf89c90d9a4864a368b5723e2489c3c7879723121da43f78cc71b0e059a8f8c6cd06c60c9a2f9c7c90de247c437889c922fe47442f98711170a166c0e28c748be717cc8f88711170947c636692e5130a48628e8c35f23031c445814b13952e2c4a8bfc6cd1f6b0d8c9704ecd94e227144724eb5a83a3b340ad8eb49ceb267406689069c8f19944008e47289129de2cc884493930d9c38883630d9a4b8499080cd121909a613e827704d1235e73a85c891ab235446b89c9019a29da76fc103019131ee09d93c522fe31ea73acce303a617426e7c3dd2575322e09d84af27ee373a4bac3970a2d0c0e9b8830282030404495cc8b125626ba181d1d1060524ae1b9898091c725d449580d311c529d6185897ba4964652475d227032e4f72469c8d312f6033c0668a7491a724d446980d311d509661af83671f6a09649724dbb8192) (ReplayFast.packedGroup 6 0x2bec6558b5c95df0b5c16c902f15dd4bc658c8529120140ce152903295a71c4455946bd8d7a1afc56951c7a7ca09ca86bd2c925c93c562ba80e7274a471c97884ec912319144484e558b465012722c3bf054a2b0271ac6b725ed225678a88951c8a100472a4e339c6638d41fe90d6a0831c245744f8d9e563e320f4c5a30b9217ac0f49040a7771ad42e293baa8570d9c73b4b738d7a1aec3888b7296171c44585527d877a49f29eec27d27b93cae01d803f02fd180690592e91e564f1c300541d85ee1c12300c7110c022e12a0ac28506114ef626293bca8270dfc4c55041877e4102a02c3cb24f902f605e93aea7ef02e441f52038c86480a6e7c6431b9d4f7613b826aa083168c1e89040882f2b0420b4a43948601229e2c6b50dba169496653c393aa065c4a453bb89ba1ac28a6c4b922994e661e88ce2835b1ab40d6538f8d6a338c693925ca6f7050c52b85d0967b451c2d38b3c835b06b42e55333803a005c0ed532b8972146a5e3c4ed083613c230bc60d0c2e2f1a2b4c4bb0ada4c1c05c8568a57b00f40bf514d8d6e1ac437284eca1cb1adc36f84bb0d61290e0c78a42a0831adc89a93549e571b343068aea9ceb1bc43434d47807211da63ac37906012efe8df8bb780ee09c25dad20725c92e46a0692bc958303a45604b69819a065c795468984d61a241374b4da4e205fa5a5d39909d92b1e5638c2a96871c445c84b138e22298257ccc270a522532560c0e1003d2aa60f485ea952f1c3c6284a7da0824392532c35f16d1298e2618be894b302e40764a1d83f2376a50bc8f3178514ae257852b244d281e09c813b255a2ed221ec43d0c55246e5da857f176523ce3848047178921f61b380810aee05ea3e6c63d228516063e68aa90f9a160457c47cd96260db454b8ac08aa30a7c11085508d1300ec0ee4317836e08ea023cbc11a5e011a10fc197043d011e5e085bb008e23cc9b18bbb288e0c5a192cea31d050c5e344831715f229645a5914d169a241c14d85f7064a45b2344c65f0e061d6417a85ec862f1a2458840478b764cfc5dd88f31782011c35b86db123612ec6c8911f0216283c9db831716962aa45a18a0703ca070c7b943179782246c50788f317762c4418b8bcf0d1328745de8b37177d0c5e5e0804712361a246c886b7021615b425d86db062e26c443e8569242a1f3445286b1058e285a344c65b0c663a2413c84a30d110c5e2b6836501ce05e409c831692374be42dd8d9b008d0cfe1b6833e91e71b6c0238bc10b7618fc9a58bbb130a23cc2b6878d162226c45de891d18ea2992479c63f0db64d2c6a38985162226c453e88f3176e298c48d8c75838a166c2fb8c7491e7366c4794a7d94b22d2c73a8a7c91e72ecc53284b111e54be62c793cc9a8f1b6c9a5863f0f1a0d8c58892f901ee13946a352f9930a2ed44d8813b177a2afc4e28b46a5d74be47444c4f827612c46274bc78c022f1a2a8c42f096204ec9758550a34b4d2c35b857523494c3e2c792069b2b15b43c64c4f989e36528d2c36123494be613f898c98eb033463a52f789722fa250bc91d17662afc0cb8a16a5cf2294983515186c613c48a884bf097a073c0e4801ea5773a8c6934db585364d3a46bc54911ad36ce8ae81dc825304a46da844b08a236ca95ac0e724d54a56a0a83d6862f2c4448e8abf17660c5c1b68d7f1b0647f2942d2f70f4d2cfe1b38b3ea4ff50340bc512586ca039c892514d838a2962892c6af26851ea625687a8a0671f0c16e4f5382a21054817874484b3453412c4ecb8386362c14588210efe3b2a023c0471a5e2f0269ec63f130934c64129348968b0eac5a293008647365c19191249a0f16c45794c7b8c8a398a5eec2b719a1011e2dd80471b2226da28ac58d0a292f3e819827f1d112f2632d87008a2b34f428a4b418d720d9469b47a98b361b1c3d4433f84420cfa53ac2f70215267664a85669307120c24b497f93f63d4a023cbaf14ea011c5888bb5168e26c45328b411239011e53a85bb008e2f0431e8b1126c626145da84af177625fc5a58aa9133a166c14f86c903ca17dc8c29333188925fe5de84af0b36260c09d8abf053e1b244bf8d7e9307260c14f86c9109a080a5dcc13b138929d62dd86b3008e2f0431e86db228645145888bbb14ca28740e3898514e923ce14d8bbd11e62eca53acbbd123a166c0688a7491e7078c3cc88f297631ab4744827f26f92e061408b4984fe20025a0c323032e31ea59fc645010209c2023c04717552cde6c581c30516341c4104047975e16ec0238bbb288e2ed42a58bbe931b2e044c6937c903710bc69845bb968e1c445e14047808e2cfa147c0cb17b9011e5a0828f008e16ec40d854b885e0eac25791870a3a4a643f687e71046462482e93330a9516ee5df9437167e206c023828f075616ec5a48bb88b772cdc023828f075616ea5d6c28310012d265e791870a3a4a645a2c7ed102646422ddd1870a3a4a643f688130b761c4c5a54b3f975a1c4c59f4b4197722cde3898b4490372ec43898b40851f2f243898b4884731ad431a83490b4a0a3c11c881a86930d849274239966e0f3c11c83491b4d33c615b86b0851f15bc147498d8b6210fa43bc87719e208c44c6527181c64dea725c639133608d413d862e8ffb392c08341298ffa36ba08dcddb02523dc208bc11b022e37e2925c38b0759)) (q (ReplayFast.packedGroup 6 0x438c1fb90da87371ab41cd4bdb8d5a16b42d78ac105b12b3e5ff80f9159d2f5e217932693ef0e9c4fb91f8979b48d45ed4b6381f22b9a5b0cc2718ca15fc61d4b55a1ba42242ec90ec967309eca114afb8ef60872515cd1b03a251c416f4a1b979a2f5a298c6df0a612836671937110f5282e67e83cb0ae619049d291d900763a0ca318082941335545f393549383345ca248d1093532d5c1d58b64928b51444a849338d2a135a479ccfd0796518c0e98e828f4301dca1245318c861ad4927452f8dbe493a18fc3cb1a210c5e20a916682e71c445c38ad30e2224343888317141205ca18bd4330e220c5c0b985310a5214bc3008a11168e2dc44a28b350aea15b45ab89a516f601c4217920b27b6022496a8f04862f1c440b9853111e614a418f86b70a5e147430086cd14224b943e48b710db612e459a8b5725722dec221842f0f423bc452e831706ba24ca18bca1116060c5c1108339215524ce95c82a31ea620fa3d0ca1102fa4a0c4d4934f14b914bea1981730a5e1b3467c871102e614c4294831f0f421ae428e86cd16e22d1c25c8b3516ae4b9490c86db257218fc4c28b7b170a110c2178339276e23d23d0d43302e614bc3668cf902e614c429486cd066e0c64499851d0e2218043668b71168e1e845ab92e525722dec22193a892671c4448686cd02e6147449989c1141314bc5b249c18aea039c89284ec92671c44a1981730a5e2d940b985310a5215d44a2893293530a6457d494596e251d45a349338c022974a1e8b8282e705cc67a43b586ee0ed2467c1c5138105ce0b98ad29173065c4ec4857851628aa3e1c54526d51df61468a0c86ef31ac1df837682e7482c38881728d7f0d743be41738f8605cc30086be8efb0a8c3bb926b135220fa35fc31d28661afc369863b10ae20743be86cd168e015497293c7170a167c9a4929f0c920a2434347c38e2205cc366833912662514467831d0c0222e44d29433063a1b3419c8b65019e3d4497287c3278e07b497a49a983aa296245cd20f2746348c0ea92c3011622e477b89a91429233e1b181d11f9e346c16b8e45119d27e61df9374928b24cc30089f89213477c4a2890893f31b3418e92e10d7e1b4c429879126423ab4a194933863a1b3419c817312663e9c0be89f9267a180485792a32586421c38881e5160d27e631d86cd06ca0ce49bf49338e2224ca4bfc0e501be338a499c93302fa180435f83190da6214c3c886cd25c228449c38b0292671c44366817312fe180418c833913f215c42bb89330a8a439a499c6010d7e0c6436988530f2205cc366833910b2006c22290e116c224ca4fcc36721ad25fe1b3857521ad23d60f2907e919f0d8c9a68d4716711566141827d06510ed698d80e718d6010c64b41738f921c440b986bf0c020c74369885310323abc0e18a1082e727e41b181730d7e1b3419c8601063a1b4c42988191d5e06f49a682d70d5211dc01c8b3918f602120b9c71113f20d9435f86cd0672180418e86d302e6214c40c87a50fd220c475781bd26364d3406583b50386282c4bf8a08876b180475781bd263647cc1ce817d0d9a11243e688f525ee15648ca8a17119e0ed450d41738c021b3435f83650da6214c40c8eaf037a4d3423b817324fa4b924fcc6010d7e0c6436988530f221b3497087c9038a27e24bcd17d25f924ce5aa842f16c52346468897912652d86970917b12192bee14f8a5294372bec31e849f1eba10b482e8cc9143619445834afb95f62d823e6c6db0f9949f636d878ca23f190c2e586ad223d45ee14c936ea23f4ca48bd500f8db64d2a20bc64327720f742e883d1082d2f2e4e992fb17050a9635782a486931b841a446178c2e2f2a282c6c30a091f1e05387c6833f029c0cf4003813e000a4e1caab138513869ac88f8817b138405e4ead8622403a555c5a724f916160328eac821b0bec08644bd897a2aaa138c27304ea09c222bc6c908ad06360c685848e931adc88f457d802a1d22092c1250af937d60528df48f63061c3d854678c72519a3e3c4810f8d067e0c3819e86ef0ddc97b547180822ce2941c0e7250551be00b807f00824762888d11122420fc4736546ba21e44741f88e6aa8b343d472183f121e134ee35782c71a7515a62208568a33b01041ed4c7b8ae631ea587c3c7076e476c35c8b0f268213848ce4afb95f62822a24c3c10a854c6e1b2931a95e716b45794be98dbe13045f453dfa27a20fa979c6af1a772aac1524b9d89623722152c2a515823a049ba4b6f8aea5122263c37d27910ed62d683b5098e2e7247cc0e723a24bcc81d432f863a0cba12fc25f010d0cbe19788f88a2714d42894b438e1e2d0a47ac8f516dd2c4e3878b128f430f042b986450f4213cc69d84bd097e4f7c8ec54578a6a3432907c3c50fad469637091a49f4f0d8c19c920e9e2f0d7c00d8013045a4b4a75dc0f30acd305631f8aa1852624163318686902b241455046bd9e2e305475d8fa6812718ec24f881507863e5c42a86d70b4e024a35dc6bb0d79308e6118c3693431ab415282a7134151260738a129a4718f424f85730782348c23e4b0f878e0edc9ba4a1b961e286a6c2c4c102923612a1dc6af054e4daa97bc365190e0b7c0719374a4e349c416e4b6b86ca49c49ba82d896bb0ce493548f596ba282a46cc8d911e9195e247865696bb2bf46558b6a95f7) (q (ReplayFast.packedGroup 6 0xb3416289a10a4a14f493b8e82873718ec16482a7284a110c8a389f9073515460498bb124310b5604982a70d5a1abc95f92190c76173c16a9309260e1bcc2a882c716be2e6a2a8c33905bd0b560b9892b0aa1095e4fc8e8a81272dfc16a809324322e844c08257179e245a12bc2d50126095c19c8b7f24322e8447d8981972626045b648fb91f62bfa5d0c173179e1482049c2d50672095c90c89c102e62e6c5af809311f614f4292817321b216ec62c83df18512e6e0b98b8a96bf05cc47d8173286a276c5af828b17de01c45738c591dde079413b8edc96bf05cc51d42d596fe0ce412b86db24322e6c5d08c5324ee28ec57f9201179e0b5448b81c31ba23f8a57fca3b164250d45f7894f16be276c57f80711d7d2e8612b8b7f01d203848558172973703a40708ce321c92dfe90c8c1316ef05cc4958b8a961b474c2134a2991ba14a45144abb9fca3dec08a8e08934f304c4d3491782e6245c51d49a782e633e4575892b1303269c50c42d98126149429e933d25860b644c0817311f62dfc50c8b0d174204ec6c442d982e60b648418abb03ca2e6a59bccf914762bac48b89a795762e6c5bb8b0d053e1b242cd89a71b15245e597891718bd27062d2947e935b2b9c62c89c5165d24ae0b982d8922f316459b8c5291d70f7c88a443da5d605cc6278c5285b3276c5978c3d15ce2ee462c425791d60ce416c82db0de21bcc0de921904ae40bc999843d02e649dc629892b138215044398916925705cc63984bb08824c1a21ed02f2586196c5e787d9029e10f4481854110e63a0c6bd8980887b40bc719425785b20b6c37986f1039a0754625854110e626b412b865b179210f408591eb12553a0e77a90831e9e3fec0b0898903ca2752475c8eb2685313e6278a3a984b3094294894a989f30a45978c3d18be276c6278bee91d70ce416d88eb0a8221cc90c8c13135b05cc93b89179e9e26b448b48eb86721bcc7b49219288e05cc93b8c4b205e055474190230a8623ac30b90e6a047111c07f4e8382e61f6455b89da989707340ea8e83226a0f146254f69a74a4cca79bd27d24310ba636582e8961f345c6888b0f0a853cce5f393d0959f1c4c45c894c926b2b3c49a47a998b21ea461449ad90e615044a78c0d15fe3ccc4ed4917935a245c0678b6c98e721cc6394d379a6e48624ecc71313b13c8e5c1871318a131ce6b18c73103e33e43f7917518513c4635585b107ae13c2515c36314553aa621f863092f313144bc48b7916e4f326e2cea91e460bfa6b1cbef075633e2639c5c11ac6166c6394c499e2237125afca19135a2aec5af8b771ba201c46244551943226b455d8b5f16ee2c345bf8551174137a676283fd1b49280650083950b6937061e38d108a23131428891bd0e0932266e08f291bd204447b44c7b98f62472274c4e90de930b64bd8f368a431b343888cf915d62dc44d48521170910f615b843d003d304e32d858f0e012fde5fb8c2d1912304a2f0c59b0bc12c2e3878b0a8a2b15b428a4163832e058a4b6c19712d92bfe0cb89da92cb2bfc8118964a1b719649194fcf9f9e276a86bd4191b8d42be2fa8882882b105441f50ab856e43926e8c9171f9e26b25e2c767107d155e2ab883e82531a4c09481110ff12bc62738bc486e32e841b88af09107220c6e88dc69eb3390c80481211eb13f6648d8fd89c7b38f4a2c4efb9eb23bec5589008a11733848a04e3d9c7a38ec1fe90ee9c7b10241f78e3c978b2f141ec50398e1a2e127eccf57200e3f644218e4093f30f444fc501d8ece22dc9564f93a282407258dcdeb1f263fda367d15310e5045e08b86ce8baf175c2ea908a87371abc1cd4aff96622e341b68ae8953312b4a274209963608241b98a9915fd3c86790840f2256396280ece4121e60fdc87c4ff9a25a2f0a73fce7f0ad53f3e0cb8b8a9f270fc47fc443985464dd481c843892af4f0c48846cf928624d44ab86cf1251322e57389db191630f221cc6ad08724dd2623c4a7084910e621c8c468acb16542b24117822e38e47fe81151f25308e6118c5a9f571c245634fa7828647fc16e4f63a19642740f7906096d74bdc0e481cf16d51f0e3ac87c2992f448464b8e6c8dab229c87646558302060c32a91bb0da93d760e8911e9eb71d0c1f784349e5f2cec2544f2d94e60744356942c8d7b1af46d24f138a923982664d01b07ee405a441d17902423c4a1fcd26f11060fe46644f1da31636fa78dcec51b4a0fc475482ff1e3a057478d4a63a236298c00f46939ec61a4c7ad4f1d9e5a0fc47974f058dba16ac43d4ef18aea15dc1e94dd1a7b2376a35ecdd103e61af2722ce8501d23eaa0ffc1ff20b131ee4a68493124d286e7228e0e91d731ec475432f8e1e0cba453c8a7143531ee9768c7a9d5b15cc23d4e1f9c3e175c2ec90dc9c3f41f42ea908899fb33f470a85d51c3d38ce9578e329c8b41f41fb9080972329d45c84e33856e18b270cc1e50d79351e80e8e69022a3e8a1ecc04107b1348e2338c849a3738541fa8e1899fb175c78e4bd387e2425a5e6c03f22ba1ac488085a703b5116e04b809f1d7d090e8128edd048641a208dc45b0881045e08b811a951b2a341ec4bc58036005c076491b92362f12453cbd31799225644a88a69993220c93a4c9787ee44a23afc75f0e860fac3a94c7b929e149c6144c6b879612825ffce331c72) (ReplayFast.packedGroup 6 0x18343668935056a071419a904e926b1b34974809325c124ae14c91c28647034419149238bee46820ddc5b30375233e18788ce861b0c344674917854250ea47dc363240523d67a9815291cf0d945a642398dba08e2471c15911c5214621f8b948fd707144f947e981a649e23d4c6df09764d523d2c3611b251e1608188e68a234ba4288941324151b4e5b986d28e474bac90c46bf895a4f5a35dc65109b10e5e35883970c551a6e355897f207519ee1e883bf141914a625d856d0a5243922e7c595088233822b4c5511a2114c61b385308aa32fcc2b445299bfe1592104c2090b020f7c40a451586ca1ab42d385a924e10cb63668093065a4eaa288d2bf02e51386746820d03ea386a24ac6dd19e110f604992e48873474c16e4415912a109402343b5a77634421cdd2b70a220c2218bc4a3112905ae3788984822f1ae44f440e3945228ea06ec2f51b71024e04994132431024e1da809305ae4c34151835d0db61ae41cd80dd01ce038c8e6831722ce4ddc19c816b037a10540e881c916d649f424a8d2715e6341c91285172426184c0b9851d238a045a20ac09306ba0b5c15183170736459c0b586b91a6e05f218bc415045a024a16bc3b501260a8c1ae82d70982163418b91670ece146a18bc093045a024c151835d0db61ae420a916706721ddc935803f062e02e452c84bb179910561da80930db60ce4151835d0d721ddc935803f035612549fb8bcc876b024c151841526ae0ed460a9218882f1b6c59143b5882e0ed4049835d05460ce457743b5882a105c3a483b482ef15bc0bb4417882e18ec90c4417812610541ae942506721afa164ca4d174a2934164441581260a8c1ae86b905ae4ddc0de8417082a10e40b992190fd6403c221833902161504439927721be49ac7c8843d01962b2461989e1126910f65fa8c41085e31b221cc1c9012629bc15186db0d7233dc0a3801f056e1f6c5ca44158126105416b441781260d7415182d726ee074420ad219182605f21dac78501250e6e5ae809285af024c19c926b05460d7420a409385ae024c3e6921886ef457464642e9853e0eac17442d98d7207240e782c51b4d0b5e04982d705b215c479b42d985ae36441bb82d9076a0e6c2a08873067205cc93b8c0d18a62fbc51d83ab0386434c82693331b590e6e16b839b01250ed616b80930d7215c41b28d3687370d940738749161d0b6616c837720ea05ca1bbc09305ae15c419c83b506ee0b6490c8b411b222cda16cc09306720ed416b857106ca4b246c882d886ef024c1b282d70ae21ae469b817284bf00ec12f432f89c20ddc78a88f9058a4eea16bc09306ca0ce490c82d7130a2bdc0ab8d5b27110b5e197809302e648643e6833924ee0d9416b844326262fbc61e842f15ce23d462c42d98a8221cc16c432f812648643e692ea85b349dc6318339052a28ec14690ba8127486404982d90cc6518216cd219065e0b64381920704fe3a940b9836b0af62cbc6458cf8865f2ddca23921885b3024c28a921905b21c0c32f8283067226143788bdb0bdd0c7e3ff8d8a85b31b6c90c82d924022ddc744865b04f239d216cd21925d62dda16ad19d1b5a0b72164c28d14310a960e8841684af1ab46c340938126283c90c409384ae024c0b98ae68127024c12b82d502e60a9473882c8854b05cc16c8b2f054a0db45c542d9867228aa165c5f705950b56049921924fa15b416a82c885af07b4961943085ab095c0b942cb8b3a4d6c698428f8596232a12bc09304ae0a3c16a8bcf05ae3a241b582d9165e2b9c152c2a5053e2bac606832f17de0eac4ad859b2322205c3cd8b970bee0c7c8e1432f865e17dc62c432f854a30345f78d6313f61e7462c829f0b362e5c8b2831f895a2aba16cc09305aa0a3c12b8bcf0a420b5e0e8867a85ab024c147825705aa184c16b82a505b2314c5738e71053e333c5f78c5918520eac54c42d9965e0b5e12b892328be0c7458586bb0126095c14782d50c26333c73886d310a61fa43878a9713f62fdc5f1859b23e10a3e12b809306c6511c16a861305ae2cbc629828f13b62b9c1528a7b05b2209461e8c591852166c0f2918509f2178a147cb2f181a29ec18f830b15ce0a9414f8c6318b21ea42cd81bd0e320a3c16f431f93b60b643ce882515ce0a943098c3d053e316461481e50b36178c175850123090b661528c590b36372457342d7a88e095c491809304ae511c16a861316162a5c1978ccf0d761b4c429870f18360b5c6e48ae485af166c62b42d583a24afa166cb29163224040f293d284af024c31c8363284a095c164cb2f171630f44ed813b1359095e1648256859714a44e542c995a60c7435d82c923020a7c1898711170a26945b8859b03ca12c434d91850e4613ec17542c9863a1834369885310a21e943cd918105920b2c5c28b710b362e72165cd7f040604ec4ea42c996f6080c61b425781262bac1b181d10672095c16b42a5854a2b543638aec854b1b243658c2e81270b2404982cd0aa205cc1659385054a2cda165c0930db60b241669219134e480416592f2859b0b24049855102e60b3459b8173054e1abc2b69307114a0b1c93b8afe859b486421e82c981260a9c16a839b058a0b2416681d508720c7c90c92c90ade055416c431f863e282a1cdc64127250b5636d86b901261abc9db82d50fb215440b992190736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2332452c7db088103d642b88d915fa04b404586b91192225427184dd0f1a4edc07a88078c7a456207ac8950e8a3a8c8dc810901ea511c4038153170226cc53488be81eb22548dc8ea3123e4c1c07a88a4923f05542c889b3139a2972464caf111291386097914109c11c8e2c88381025e3e4a197c5911fb106ce13c8328825b022c19c812d065e06cc021857d151a076c0d78aff230d15f616286b90392451495d41b3825a022c1978ef114ae0d942be82dd03661c8c7318b7904c605fa391c36514ae15f416e81b312ad15f635c82c701ce1842197c12d06ca1ae4197814305a615f41fc88950a7e128476a87228afb04b419782d30afa23642ba91508afb022c096832f05a6050c48f432fa3a22362096c08b0d720cbc2be8043058a2bd42be82c5065e010c167808b025a2bf452b86b91192072489a8aed1052293c25048c986721ae44644aff89ba082a464c04322be27a22bec08b15fa23241978a5715fe2c2c2be81ed0a3e14fc84f4b0b91922c2c1b182dd23b634ec0d981090942220c63d8e6720c207cc84e4b0b961633ba587d0531c8608148604b0b852a2c1e6dd8b7895ff0ce4578918695db138c1ca8aec923f4b0c0238295205e247c08482e295fb022c57bc04728f50cbe42b832f0a7d2bce3ed843e91931854301860f18d1138627090fa865f022c197812d119129ce8468e41040243ea197c32f1193344497c8cee865f215c04586b905a2137c27286f519de1ae49db91ff008e225425093f116f1022e19c8a730c76022c1b289e30aea26da045c32f0116215c91e88c90a7d27e602a94731105232635c84e313f20efc1e883cb09ba4eec35892bf0e8a338c220810b0b2a325406448bf919222fa539c32f10ae48f4796832f10ae0a5429f8a570d7227e426e93bb1199231678e82e3118923e678e8100865f0cbc47c88d98a7e215a197c8d9065e022c19c8857183e3a1416781d519de18ec4f1925d0b4e29cc041811b0a7e3ab42514a7393e209ec69649c59e36040471e48eba26a13ba46cc2d323fe1ae42e885cd0fae190c3558295119b4edc5bc4857a30e0ce2045c3391b76022c8c3432f94e607443568d6881c30a4442b408b81c2022c4e2832f05a64b443eb84a0865f2714070808b02163a140e881d50a7e0cbc81080830942511413d82e310823c7446c88c51193233447588c8938b0384045853f13f20f2c9dd84a1288a1f6613d8b7881c347fc0a18a571d09022e045889501c10b8e64488831b7e22ec10981fb021e3732070c53f065e0b8c16980e11c890b8e1528c1f021640846888e8508861f6448e812982522eaa045c33902161ae429f832f054a457c4fc83d10796139c04586b12776169467187451702032409c82e312af0a545bc48f19e6237cc0888f6c85c727c414382e3123a220c6f388c3936223060cb8b4685c729a44ab90d711820b8c47888c312210b8e47b82e32786230e17181e502c23b82460c8bf1182230c4e288cc92af379c301895694d301544418d1b1bce180c0fa93c3160e37f24d9cda515920fdc762492196a226cc4908b6914d12bbe1e592d095db486c1bb4ae5a0fa122c8424ad5a6c6024a569c3c50d3617224b0c3670c8a02042bb896095933a7c7d98e9f1afa3c7a557c27d05060d4a54fd371003e261c8e787c895330f7400f81d313851e169b88785003d29f632181d307a2174253dccaf1f411d9635987648f930ab43e44a6f8e3a48a4922804328052976790938094a74dc49dd4a4d832e272a51bc5c90b96010c4c343bd877a0f3c9b84a2b80ba07c250cc66b143128a668a843d0641286632690ce941b32745c64a0b8e262d924f9c70d18551fae0e187ea92f707140e189ec92b74b3c7cc432192b60cac19088e492b72a7c52e452985fe25ec1228f4681eb15b4294895b01ea053c0098f1093c32fcc25e49ad8fb611124d3c0e5078e40ea4d0c0e51b81264635586af14f92606a06895a92ff1c4c52e419b83360b5a157c1c7055d25e61548ccc92d30aa41af8ce492b715b42b249359ff2318a429c1b728c9201e2b684bb25cd159625d85648fd30aa450447c9898a3b7a3b2c6db22891b4e35789868d43482c0b986cd288e4b9231bc08106ce15dc6a186d302f5183631b85770dba0d84350860c8e4715dc39181788e4b36d453c4723a76a4a6a369c0b9275d1a3e2de91008c1b10ec82545bd803a4b6a290cee10bba3bfa26bd0f50bba423a1a2c59519c10cb600d8150855f0d1475741bb855e06ea038c51100e21f2218ec07706d10c661cf827080e31c2403886cd065a0c9a16bc3ab09ad01c699286cd087a0b5c30085110d9a0c6415492e906f60c7435b87112606200429092e124324c8438180710b1e22644bc8151115501c635b856d097643942c68ce7242a284409c80711b1e071c4298a370da61d9428e896902cd148616b837b0d9a3a2490c431d86320b5c974837b0c0214443668711260615ec90587031d1233e498985210e4a16345bd43198e224b7c18c860119ea500458143198e221b3418c870f25c207149748b0305364884403878f0f460c747238b98863b34f45c243198c021b3418c8b0325c2071491088b10f2a0e7440985bd0d1e2f7c28e8d390e464b9218cc6010d9a4b840e28319135222c218ccafd0756294c4ff87e913210b5e366860d06320c7416b90408c1b) (ReplayFast.packedGroup 6 0x27a483d91a3047a35cc5924b41a81a143405b8d331a6a1f6c8808b41168f321c3bb814e9683018ca0684f5016e1be6022898114a241ec8fd8b2485f70134095908314be42140c381211e863dd405b809f008a34cc69a86ad05f63b7403186f90542260483d8a5120fa2b943fe91f709ea2cee8fa8b2494a302dc4c091988df3013452842fb809a04ac8418a5f210a061c0908f43013e011401c86ad14be3dd405b8d331a6a29443fe82fb05520a8437c84f5243e03c41c4907d15ca3efc2738065234647ec1f04b37809641f2591c44d072241fa086c185030641e40868f7e95eb2bd483e40a1825601140c28df501412c3e23f907e96170a1c83c4aff89ea39ba57ecfbf283641fa57ac4f50a1e000c7bf4a5f9fd2297c7074af182ba3efa3eec0450fc21f7439587b10002015a205c40b210d2bb652b907a9527383c83e8a8f87fa421a546c3fb20f929a60c381850306421483c8f7f0a1e30c252fcf750242143c6758f4294bb3efc6af8f7e94a33fa47078f75024247347a14a438a2a4e6a332c639288219945a440a18fba1db405081a10522297a520c6b31da927e65498d8a8c1b18340be47d98fb23a3a4a6c51f12991be69b8830087871a947158643155617241e1805d0dbe1b742238a428cab195437c49f58d6a25821a6c6ad1d120d349be49eb845a09ba4efd1bf16f127362e089338fde24ca4e0d47705a60b8a4d9c55f087d21761c6844f0a12217403a499d8d561ab4064498189ce4eba4abc2e1123f03e40858f9c8a5314a461647e98fd2247c1fe83f51be5247e80a840f1be124162a3859091eb057477b48d981de300c46a8f4e919b07646958543919a2a3c0e289f48a83150c9ed8540919b2a3c5204587802e1b8436d805d0b0e138400b801b003a4e547ad87528b0f005c02e86db0dc246bc2c085868f071e0c779808b25692316258857f190522fe198808a91731d64049422b851608aa42bd36310ad08ae0e0822a90af022c3ac481587be1df20e5c1d30396007a3f4ccc91bf11f561b4947d06b51ebe31d89c117f51df63be87af1cb607ec70a47af842607e484b477da18e38a4100906e8e9f4d843a78213040241b23a7ce2503f638423a4c04b00d212148fb472382fe05ec05c940a8dcf1bcc37782708bcb4f0c5c245cf821614e4030451f91722e22161d43902d7024c3ac85cf06c605ac2f291bf0de2499c5c082c30db61ae489d86b10a3e1b9c5c09187116e0a547918a39047e1f540e18c2d021e3f840fd8fde8dcf0a54373871314211b9e11f86091e4517962e78363052a024c8c388b71106322410982071bca372c0878dbc8b9f42a416e45ad866234122bec043007a09c22b2c6e10fd113be6c6903a823b4fcc2774119823204746fc44ef84ea383499e411f823e0fbc2048df084b312e41df83d11d91078e12c81e289c30e04024449980ee3cbc13943f9807635dc98b846f0a5d0d3e23f844b0f5d0ce61f58498865f0d3c6ad42158e9e1efc280848b042a4a3216ac6b9072a0b52105cc2b03b71c345b8411792a203a6386890c8117022c07486a5227103a604592a301d20ce408b808b11b20cbc10580430afa076c0cc81af0bd5082e81d86ab04150cbe8548cd884c3098414a4317874e393a096cb0f025a3894106903c822f0ce40458317059e082c35585a30b5a2364197804307ae224408b432f81d20ce4045831704161aac2d188d909e21bbc94d8d1102860ad41fc84a1112a0cbc5c88559262e17b413d88c487f33074045420ba276082a18bc0e90116236403083171d0a499c1df83d10de24d0218bc8d910ae03a404590a9062e137416e83630d721ac41ca86f107f2138414a84ef16f2147e2f28bac89df16ac379851f13021d141c084cd0b2a15942e7899d029e112487f80ab09de04bc77d860f128d13be44184ef0c1e314228fc3630e8a147c2508e81021623d412b451f8b221c8c52e8b61021613be30a888289c30b743788c1c87f31d1415a832f008e26041c08581183a0a54587812d1912247218bc2dd0de644ec27842098e165022070c0e10efa2dd2096c2070426380a074c2d105a60b1c04588570a7e476c0748f32823f40341fe8dee81eb047c14a408b81161aa43738fa70dc21b6c1c0858704121d4a045c339025a03d416782d301164d9446c934b0aea3e32045c0f5058a0b3c19c812d01160c5c46c83f91b2a1d221fcceeb262e1ae441f93df02a223d48ae820b003616d421f8e4a862f03d416982c5059e04b404583390d720fe42708143056a14fc7758d11062e0cbe0238581065e246c1c08591123a1d9c7ca8f57021e401a1fcc0f5058a0b3c19c812d01161ae41fc84e1994a3bac4ef43f981ea0b4c0a182cf067204b404582b507f23bac68b84ef097e055419784a314a10cbe023858107020cba1fcc0f505a6050c045851f07f2011c2c08381200a38fc7aa8121123903d619c812d11b203d41b2936523a2039c9a58575248503d603088d915fa04b4045885701ea22fc40a84e327ca13743c684a30c7a34ec22c84e111922412270c10b068a1ae49db84e111ea0322270c5910e8a0e040a784e10702220c6f4810113f1205645f80f511b22bf4096808b094618f494d8c11097e042440a8b7911931a04a1148158e8a0e0471e812f102a42bc4f548bf81ea215c46c812d0d720b4427284df1676)) (q (ReplayFast.packedGroup 6 0x3efc43c83e9015206443948733012e001483d802d0006129c224807502ba3fa205ac04d068a02d205bc27520d5009e1a28027016e474c0b880b5816a03b20b8c00520f6474c707802920fe21e41f480a902b205c476e8191012e113c5254171804e03c484180b719e6421483f800320fa121484391d31c1e001483d80a9049a05a47f48fbf0ace027c2a48ca71c3e17f41078681128103c68e980050a3a109c43c40a1807211bc1268d331a6a05c2013cf7f20fe02848418027006602d601f81f08143000c43c83e901524dcc707907d016a1c6c9f58edd0f8a083c0f8916101421b5a05ac34511c1009e01384f50a3a0d1436740279efe41fc002907b10f20fa4054907d27d61f043e2873322c202d47df802702b205a47f48edd005a02649404027815221e41f4907d27d61f148b080b51f7e0d1452c4005800621e41f483450152010420d841d2106383c83e80051efe13f4013907f0e364fac76e87c527ca4584050c1691455009e707907d21063dfc27e8847004d00160018041068a001422c80278722129c3d783da800b0d1405b804101da41fc43c8003083a0d1405b841b210601041f480f10d9e41f470780a909ea245c38d8c871dba2c141074003a3a642047f4842b20f60104001908310f20fa47078385000a212476e4005814e02a48d9839f0892118483f806908fe125c3f087df0e56354c74b8027000a409421986d704aa45c48358287014241e21c2ce0f21023fa41c29085085641ec43c83e902b2008c1cc8edc8047029c054802303221ca439687330ee601d46b0818908922bf21ccc1591c1e000c8419081015205a47df8181281e1dcc83e8a0509ea0e621c2c0032106420443c83e90152120c27d815923a6383c0518fe9070a1dc43ba872b0fa2064401384971dba4094224825f041d13ee00190830af610ac83d8041068a02a48aa8f7f09f6146449d4849868a02a452c8af111951f7605380a90fb910ae37c8003073a21e4026842a9077421c70780a923ea1cac02b8005041e20ec13d8e1e8007420437c800320f63fa4053887907d202a4176872f0fa22124494892513064212494c44908a20e7c76e4925868a2bd47cf48498152000c83d82ed0e5a1dcc7f480a702b2212476e81691f7e06040ce40039fd2029c43c80a9083e383c83e892502b2000c7bf80b719e642140c3819d0ee6281427a8cea800721e483e841f1c1e0d14001492590f241f420f8e0f00823fa41a280ed016e3dfc001c00311c313d47cf48798eb221e41a2854490f3420c1a2915311c1211e054846b08b23b74528907e868b421c1a280a922a62cea1ccc4fd19d63dfa1a2c34521021334273907b0732112437c83c1015200a442382ec87830fac83e4399868a4204054892709ce41ec2288edd00720e7c7f4815902d23efc1cc80591c1d0e660c080a701522a8c17643458782128c43c839920fe41ec1e080a9068a3b742278926868b02a41e0839920fe21e41a28d39128624a449290831a6634d412684eb13223a444bb8f7e924b249449c494387d241ec1c684cd09ea3ebc1268edd005a113c1d687b70f7e4fac83e492994be511c25343f989f241f21a2c87920f60e641e093730a6a14ec7079087041a40941a283f9183e2cf21fcd07f015234cc300892912be113c2178edd07f2250a59ed087288e3c3c3094345868a297a1ccc399210602a41e084a3210e14ec59dc601129d297e0548591228242121ccc3c1094e21e428e8d39087e110c1cc947e93cf19b430d907d0cba422470f848d28a521e61e089e7083a139c25388790d02083a4f3c3c1094521e684391530bda387c3008c58878341f443c9083099a02a41e0907b11b634e41f6838b097218144f343c190f2420c26680a908d60f0422c83cb1dba41fc1c7914b1c1e0fec52880470c0a13d42ca908494a30fec38d4a2b816a3efa38dc71b032121e622484cd09ce41ec9b98e0f1fd2464c43c49e78b1e421243cc09f005202a402b8847a0fa1ca43dc924a815302a47f442fb813a279c03a40a985f6383c0548f7f021e211a3b3c4511b3902a6843876705f6383c43c80a91926420243cc2fb1c1e420c0918847a3a63d0a054d40d09ea016c6af907d20f6421457283ef1cde47d43f080a9108e41ac337827b21111d9e17d8e0f0ece3d0c0919083033f340c02d907b1f7e3d0c679908500c21084840907d020e0fa40ad84f51cde1f148fa87730fc23a4c0cf476785f61be68e98e0e85f71d9c026812b2106297c57282fb210a061c0908f431eea02dc04f80451a6634d408384f50a1a4cdc37c8edd0072338c5288b3b10f214d43478a2a967741f46998d35190e45745f68d2720d241ec8d18b3b1aad29460908f43009a3dd4095908314be0bec3b386f91dba00e405b810701da139c29a8a512346230237ccd351a6602dc08393370a1a41547df8ae520fa42140c3809f0046057437c8b3d1f7e2d0464346f9816e041c27a80650df12d066998d3522ba4404693839920f6217483f4b3d816e013452880ed007e09e444d4a5189ce14d48d189b08ecf0134095908314be2b9417d9085030e04847a18f75016e027c3b39055167a3b74528815906f2053a59ec379243d2946a06850d09ea1d9c83e80b7009a008c5a0907f167a2604528907b27d6113c65a4b3d89ea41f46998d35168e457401f8b3d1a4e) (q (ReplayFast.packedGroup 6 0x61c04780a7033a1dc48f781131efe02fc003907b08c206ac2204007814e02a40c3819d0ee21d2c3b680031e86328c00380090f6102de0358edd085a025c84080a32106120c0ac8ca10892118483d83ff016e125c0c487e0816f025c84080a71fd1028e70780a3016d025e0358edd085a117404b9085024a056465081499c1e02dc04f8fe8824b04942ad80031a2e34d40358edd08ba420c7a18149010a02249f293170026005c83d8071029e110426889c706be18e44f14149824a01ac76e8097210a1174841842d02923fa40c3808f088206ac707809f016d06ae30d8031283e007c11e822f034630048348227226e0f6a047c0031e8602a41c4839120f641f426883ed09f2023a092c06b1dba025c842845d2106000c7a180a9245a10fc83d907d071213441f68604812f11742af89b32382006c00b85b102ae021c8838cd080d7420c0018f43015201ac7f48161012e008c84281251f7e157c8a4907b09a206ac7bf80ad156211244ba91ea8357157c20291b7088608dc952898d094d04967f480031e8605840119083015e06040c8874b1946049483d876f229247748bb41918ee20cf204bc42d012e000c7a19083015202640c38161004606741cf877120f606268fa80ec812f383c04b80b7a10641fc0018f431c1e009405480b72102103402b87270f7e062484180b72102383c20684830152000c7a1802500ae1cbc3e88497089248ac2a38e0f2106420420680031e8602a401280570e4e20342418a9520fa13e43858582816f420c0018f431c1e009405480b70946129c1f480570e4e1efc0c88d2120fa421c27c89e68323420c0c4d07b01db490483e40b780063d0c01280a90892117422c8edd20f6101c076809d82c23fa2007c0230142008c0018f43005602a407681911072112439387290f7e472404e906b00063d0c05480b7031242240d5907d24620e2400792891b5906ae84493e11a4241fc83e838f2461062634084a6813b08f402180031e8600ac054824120d2335495781ab056a49ac2e385c501aa0a0411d80ab272a18aa011c0232102421c04e80d78cde19e4844827b20d5027684081bf013a010c0018f4300ba41f4240841f21063fa41f4802b03122c8c17d409d80d6409404e8243048a02da04ed081013a000c7a1802b00e61cd48fa9087037e0a7401b80d7001e02a402e83e91fd241f458f848107c606145858e1e853b10cc70780a9143620e206bc1bf2102000c7a1802b01520a7484183f30722102c2138e0f01da064441c84490e52472406b84cd0866010c21483d4886701ac44d82750485109e84081bf053a420c1f9840b00063d0c01580a920fa10cc224844d01ae1d1c3a680950fca109c84284f90a65109e1c880031e8626cc213444d87e606fc1c88433089213344748441238a4afa219d08120fa0a74841809d00063d0c01580750e721f443e38fe887e70a7484181bf2102000c7a1802b015241fc22683f31c1e10cc1f48a568867000c7a1802b210241fc226809d00ea1ce43e8847f092d0fce20680ec853b0a74011ce0f14363fa48408023037d0a7602d81bfa10241ec1e0908120f621bc39a874b23ea02a40018f4300560fcc267843301aa41f443787350f7647d4398845100c6012c215838b1cde216c1d787150d8e06fc2f8829d1a7d10ce0018f43015a02bc7bf8fbf281a2bfc83e43f390de1cd43a5809d00561d9c00780d6831312040018f4300560fcc17d844d20fe112404e80a920621f8c3b9819d0312061c7df89b3210910ae240845107d60bea213d22b1f7e151c9c18fe8883b11640268fe8880b4acc45a91b687c311742028edd0e6a1cdc3998063013247bc3b9841d07c23efa20ec0a903110f860018f4307c2157c2c784f50a1e20f47bf43e1a0fa012c8428ae5030e330a026c04d083a383a026c42720fa000c7a180a9009a10ac393872d0f7e1dcc219815902c23b7404293e327ca022400b855f20f6468c220908515ca0e2c10a83e11efe13d464f8d4b046a0d7c5124433a4a241ec8438e49211229a41ed442b813e000c7a1802520fa02a45478056884f000c7a180a91f7e02bc0ad8181083a383c012809f084e1dc43b7872b23ba015c0a083992345109e20e8e0f013e000c7a18fbf0302056c054819c883b1084251412580063d0c0ad80af0152420c09289311c1e0e7c83d440580063d0c224845d07f7069c76e433d80063d0c3b0837507f641ac13a827906790fee0c083db211241f40c080650096123444943db815209ec143906b070a41e21cfc391006e1074945412580063d0c0c08ce92102027c092907b229241f42a383fb18dd0e662a39148870b029444f434fa4824cc4498434589ea1404a068f7e823b0bb4917834e81e31014843402980523a5a05acd331a6a099a050d14b1c1d009e2248461161e125a011c09701520644011872d210a1dcc8854005a29641ea001c0a910f20fa4001800520f6009c05a81590142112422e8edd005a1be4076c191012e292a050d0870006129c0508edd016a0564002907b10f20fa4054907d071603c484193731c1e064441c8727047a1efc6a690890d0241ac1228241204a047483440a1816a028400140b5804e000c05a845d073d02d637c8edd016a21e41f480a903221c9c84387bf009a000c002907b041e03b4340908902e3392483e40ed8172) (ReplayFast.packedGroup 6 0x3457640298016420c0148a8d009a383a014c00f20f206140059083000e41fc03480031e8600a4039ce0f008a009404f806ba36a3a5a014c00d20f6003c83c907d009600a4840846b154d00a60c2800720fe01a405480a7042226543e8802782b2009c65d400d966e001c83f80690016420c0079079030a00a470780031e8600340268edd0132113ca268cc2801b002c841800f20f2003404c80a51dba41ac843806b0f6e1efc0b8406b800e41fc1c680031e86134401783b1075a16e4224825f20490036003907f00d206140148e0f071a000c7a184d1005e02a48fb8cc319821d2c3dd8a490eda0eb4224844f1dba00c4650941f02b208f41c2893120d600346b8932f20d100a60228407013e46d4014400f801e0a1c844400f801e09fc13c906b20d2001c83f861d20f6421c338907d1c921754329400f80d602840059083151a027c0018f43004a01ac13f800b21063a5c3948733010e3b740b080730486003c84340878e52472439387810e56027c0018f43004a011413f906906d6001c83f80a910964f941438279047a0564844917120d64cbc6ab82291a9e00340c089d080d7002c841800720fe000c7a180a92102008c0538edd050e42240358e0f004a04742068e97152a41ec393872f0cee00f43c087d120d6009c0438d7104be08f48349025034a4cba035c00b210642040118edd050e4224026907d000e41fc1c790870cde35348fa87e1206101361f492368017002c83e804d012e41ea026c00b20fa016c5478e0e8017421400580031e8602a403580b51c1e009404f80570e521ccc02684a3089211ac1fd404d8152000c7a19085016a383c012809f00ae1c9c003907f20fa12140258069009a3dfc0c187ce809b421403580231dba00f4005804d176641f4003907f090a0e3c05480031e8602d47078025013e015c39387bf07c61b1c025851d00d234cc69a80c5030204340c28fbf20f202fc1439089072a176c00f81a30e2a02c4059884f09650316003907f090a012c03487ce816b01ac0058a568047000c7a18161004501ae005806b0147026404f8edd012b48dc707406b800e41fc83e8485071e002c026907b00d6012c0348cc30302060c52e406b8f72354c0018f43005e001c83f80952102128c224806b086102563dc8d53089620dc035c3af0a8e16dc0238590809b41f4003907f000601ac7a1400ba0fa001c83f80031e860fa4026800b00d713d428793eb016a3dfa026c3e9000e41fc83e838f090a012c0018f430152106c20f90811c1e421c053802500ae20ec39387bf07c6387c1439079030a355c14090688017001c83f907d090a012c03480a920f6002c2108e0f210e027c65391b11c3e1c9c53487ce801741ec003907f2102112c053907d210e035c19c87df1aa64a5c41b400780163b747f480031e860584011800707c20132005d07d1fd2025422e908100063d0c054800b1f7e01940c0815b0902012c05389948017025423284631a6634d49bc80a30abe025422e908100d641ec1f584811fd2029c05493e72526054c7bf80130306002c04184f51e2e0df42cb40a3812a1174840806b20f60fac2408fe9014e11240018f43015242140628187033a125c0ad87e11f7e47d41a28e6e812b028c8408fe900d641ec00380031e86036c04a84f50a1e41f47bf848107d62c9405ad1631079025683e80951c1e507c65080db000647ac73d85710b1d02560519081090201ac83d838b009602d406d857b1fd2029c0018f43005e10b405482ed194e1c9c3df80951cde1b1c8f58fbf00ca02bc0c0815b108605041ba8715226212c414d85a12305036e7f480a32102029c035907b015242140c380c5033a06840ac8ca11c1e100c3ee8e92818b41f43b680b5015201ac83d87710e560bb470791f5210a3fa400380031cde0d1410a80b7833e3dfa05ac06b078241ea051cfe9009a001a04ec547088d025e1f7908680d7000c7a1806b1dba025c04e8022812f1074003406b807a1184042922d0ae211846bc803d010a0e440518440800f01ac76e80b50062025c842908300063d0c83e84f9000e0214224845d08c2420483d8e6f28964aa2003c097210a420c83e84f915ca000c7a180071f7e02bc0358edd015205641a7907b08c206342a3922a816b025c842842d0291025e04b806b1dba000c7a1908308c241ec268802f08ba42041ff8449000e3efc05780a9016a409405b89310e9a1ef484385b9076502de0018f4302b63fa205ac09700d63b7405b8463016902de0018f4300d63b7404b846120f611748408449000e3efc05780c5016e020a062c0031e86420c268802f07fe02a4018803b1c1e409417687290f7247241d981c501b5025e0018f43012e41ec0038fbf00d63b7484180c5002e00c421f8e0f0a8e101c6378fe8818b025c83d806b1dba021405bc1591fd2000c7a19083000e3efc05780a912621d2c0c840a386ce34cc90d409780d63b746998d790aaa4c2465d808f86ce486a003c06b1dba000c00390850abe023c0ac929302a60064009801b018a49ac04280831cae3334232822d06be0a1c13c88090d11023e04b9081210601ac76e8007210a157c916907b00063d0c054808f1efe02b449887470f7e4fb483e408f800e42142af80bf236e04141548c74800f025c840806b1dba420c21680031e8602a405180b71fd2)))) (q (q (ReplayFast.packedGroup 6 0x1b7c00580b10c7a02dc30681d922b608e48d68e57220a03c43ea40b5a41211ea005c00b0472002c05a800b0c7a4e6c2e886ab018a32f469089f0818b0a1c45540b5829a270a005c0b504ee18f400540b58c7a15bc36f80b7016227bc31e856f0dbe02d406280db016e03cc21b8e5701da18f42b786df016a031406d80b701e610dc72b8807093e03c41ad86ad06420ccc8278759258e185a078c287127903b61bc8aac81b702d4062863d016215bc06d80f1098e1b7c05b919b06960d1c08281eb01d90416330933f02e60c9c19a8543209240d41b88c6681e302d406286df0ade18f405b80b126ba1bd45128327066a05cc2a18d1c81b71b7c2b7863d1a5e466c06d86a306961bd206dc63d0ade1b7c05b8d2f2336036c1bc8c1101db0c2405f9187281a357c64c40db8c7a15bc05880db093e1b7c05b80ed267e185a076c6df016e0c844f78333209d036e05a80c50c7a02c40be856f08e5035e37a86a306a5031631e843b0cba18ba05fc33b060102de35c9252816b09d41408992816718f423940b18c7a15bc1af86df0dea4d7411686a31d9a0df49724007800e000a054d40507961a6a051d41f0e45028691b8722812f010c1eb853b1b59025613a81b2810f4964677404d96ca1c4c6059037282600c60438a231416302c31f8095012e30145b28acb010e288c603804d0f3a1e441868030809b301c04b8c051416302c5b28acb010e288c050803194e200c402640a1810e288c6038203162e17dc18a8299038a4d440518cd718120dac607834d1999025e05080311416025c60540a3980e4e4473e40a19416302c0438a230c7e2b2c5b2831524ce4e446088003066633e40438a23230e1f5c5b28f5d125a016c4de81971bce3fba04bcb65010e288c31f8985205500c65b28acb062a4b0c9c88003180e021c511833303a2073c60285f7012e33e40f08030812f301c60285f7125a2ebc02f80551c3902564c29036810f2d940438acb062a025458b829f159a025c6028713181640ac02b94470eb2461c60491330b3a1e9c19f87930c9229b44008bad14e209e4030868b125a22dc4e04097a05617cc0438acb012a2c5c14f9447278e51146048c070c92167c19f40958e26302c697902a810f17cc0438c090e1a511c607408799f2021c514822b26c629c2043c5f3162e40dc039c37b1315015e0f094470eb22ff4604830b00ae301c69e870314462d940398acb26c60dec538822b162d01ce5b28a23125a30240398d2f162d01ce98f8d832265015e02b8c0500d7198ca2240578ba624b40f08bfd16ca015c9b18acb021636ec2fb939127a5015e5388d2f070e2c5a026c59b0bee013458b836316ca40dc3898cf9181631c431f8acb062a0db422b864910020a4c8f1404da06e0a8c1b18ce4806324b45fe8acb005703e4014c10b1f05009e013870f004e2a5c19d832700521fac0ec904e80532d0c013c295059207642a18327274d001e0038c58801f380408a8fe280170a143434005800a07849724005801e18ec00281e101263044005402381260cca007c1e124310036006800f1cda0814833400f8426081c705400da19e38c4106904680170cec0f8400587ca00148e281e10ba21bc48e99428800b28a400591c50a224afc0f0800d07ca497c923828504ee0a0c4008004801b002c8e283e5248e0a540fb400ba38a1f5c1e48058800f4fd45aa40058c9a0b2485f40039fd202a400281870016420401180a71dba009c83d8007089232ec0ac819d00061dc2003c00b00463b740078007008a0252003c00500164204053800720fe121c0c3806901521ec424d876d0279000e007800b00463b7483e8003246e286a001c00720fe0e3c39591f50016420405380031e8602a48bf800d1c46383a013c00f0016008c76e9081000e41fc054811d0129003e83e83e90016008c76e80052102029c0c3800720fe02a41c7802920f6009c84184f922fe1f148fa8773001d00a6003907f071e00140059081014e121c054844b023a125c70787e1001a47d48bf402787d2002c0118edd000a420405381870152107c41d8771001f1f84013819c801700140c3800720fe000c7a180a9001641ec017800f00520fa42108e0f20fa027c02b872b0e9100a6005907b000e41fc0018f4300563b7422781a70e6600a483e402b801e002c83e802b2562468a015c0031e86002c83d802f000a061c003907f0152028c3a491f50e56015c9f5800d1c1d00a6003907f000a121c0c380690096028c661400fa106003c3fd80031e860014005907b09a202a41fc80f10a65003e005907b000a1efc076400d800a000c27c83450a0202dc841400b8016452c549400b8142001c83f800500063d0c0548045004a027c02b8d750e4d0016003907f000a121483e40058016420c0068a8d1c1e0014011804d1db900160059083001a2a3470780050016420c078800d801e41e40c2800b2106001c83f806900063d0c039800d211200ac59b80288057002c84180031e8602a40538099014a420476e906b00621a04136908718fe452c81285d1246e41ec25385b909e613444974029801a42240079079030a001c83f806901521f3c3b6827b20d60e0c0d0400d801e41e40c2800b2106001c83f806900063d0c006907b00523b7401580990046021c050804500d5021e0059083010e2a34707408787d2) (ReplayFast.packedGroup 6 0x15cc4794161833e065405a8d9b01624a8c0b040b5816a067a0b5c1c5052208746cf877a816b2c4459380b514aa05ac58181a51a0228a4480860f00aa05c45018645130a1a420d2cb11164e02d452a816b14522c0c594859b0bea071467f8b31120201540b88a030eca265c9f480cd1cf20e9c931804d0eae366c09b8527163105c60e2828b1b1e2bea0b5cd0123022cbc5888b27162a0e8c05a8a550db605c45818a290c1e07142e188210efe1e64160890100aa034410e804d05220a2c2ba816b16590686068858882e302d44cb8b11164e2c541d18a551452183c0e285c310421e6416080cd120102d65888b270c1e2c0c480832b00aa067c05a8a9d03a601341d3852d032a00a458a89fb034a1dec3e58b2b0832068431984911652079409e8ac3043502d65148b0316220cc405a8d4912024fa402a8deb028605c205ac33116222c9c3078a29009a0e9c05a90d482e347fc2d640b586620a8451486b914ae1d043088ca505b500c654e830f03ca1b242e99211163203e4175879d24aa00c48d380b5162104160b08194816b24040b080b516522a740828b1882c324045948161164e366c2fb91a716322ca454e8b1107be247a0b0cb29153a18ec8d38d9b16222c641ef8c11222902d65948b2d0bf217ec59791a7162100a631e8b030052261463c4029953a1a8459780b51622078458c890101f218f45948c1103ca17dc01440b5837e29543508b2f07d22c0c0b88a030386058442b8d9b016905c630781ab165606fc52a8e71163a05c402684af03022a420b8c36302e22c0a0e9cd9b10ad06fe54e86a1165e484418781d31622183c0df41d383c2469c58c804d12e624020dfca9d287a2cac0d5d4471a010696412879d009a2a740d18b290d9207942f0864916062a7459481e50c3605cc59783150e1a2cc4400854b06d62c741729461120203e458c41a38c3605cc597859d009a461c28e80b5233e2c440f08b1883432c0c86d8690833f2c0c0cec711165d06563488b0282d7496450140b58eb216dc1f489010d66013429680b5230e01341d3890102d601543078e0900b641620b5c04d074e1474514890102d629549088a1e82d701341d3851d1202015430781c3140606540b58665019627dc595419592ca0e04878805b1c8502d65888b27009a0e9c5148901037a050c7588a55058a01543078435194a393a058cb190c764d8c5818a551202065493380b1037a063405a8a6e832b4d8c52a8b031202461c58c863b0322469c0c681bd0ba2106c34286631a0106465948901163218ec588937b24c10636191804c831301340de81e1230e1d64588851d1202050c514818d066229540688cd3073a0e8438e8189162906360f08b11120201540a18a9d25462ca49618f648313240402a8b290c0606241988a9d25863ec20c4c901009a29540688dc701de00fc30589f510c102d631d91a71b362c4458c81891caa15cc05a8b291822050c40a418983a24cfc8d38b110c764ee40e881d326e224040a1918700aa062436f85310aa20ed20c4cb1527722cac58e8445085e39843ae860303d22ca20b8c17111210606296890082e31b6c63c4161953a2ca42cd860302c2206488682bf1b163abc2df8b1514062cac1d386a106c61b740188eeb165d058618a860303ca1dec10c80551201056e6d783ef1b61053638988d0828314847864131a02e40441f88df881ff199c5ee400f8a7603fc61e853b25ca0504007853b01264b8409881bd241e071457541318a76056c7e78a2901264b8429a851d13b6033416087970e4204c4a098170801f05040a6900f13420584a09853b02b64074007417196c630a2007c093066e28a40ec8f7900b2003a0b0c141201e053429d80930a85050629d921881ff14ec90c853b031a14d429d8161185212c407f842d0c7a151c35b819115ce050462f817103121b6c4c2818118b2192499686c70c3e0a5c6b24189856a30a4216854718ce164436188c501e606220c8c53b25ca056c29a853b185203e431e85730a3a1adc20b898518b22e2c10f89db032a053451d896f18a5058629d8161262614ec972854725d5050629d8141031b10f454441418a76050462985350a8e4b949878eb918b22e2c1c38b2e82c3056c29a853b0a3a2fbc614842f096205c40b08ae7087a2a2497281810c92197c90b861f18b215ec41186c726061e240c4c29b165d0606400870106d60dec2bd8b2f22620a6c5e8880b13b61eb4807939d1475058638f8c670126058454441718a7616642ce93db18a5058614c83110d9612c4217882719062114324857b0f3a3664383415ba86614ec4a7414d8c762b4a0a4c00b088d05062d293da818749241bd82a907364a3c061920c827b248c3ff925a824b0de40b9410985e60422089c2930d0d04366f8810f1ba904161ef895681b727944e7842f137103169cb85ca816f3f5c47a8ffc816b09741e18e7681671b8405b40b1a73e3c62003c335000d002e058863d0ade1b7c05b800b0c1a076465f86b522b608e4a3680c501e62f5475d8563016a0d2c1a384c10bce02cc8a580db0d02503494781050a3a461c86841058a7e0c848c383350ec5036e06d89b7060d036e1908705136e14f4292833511b1031600580b10dbe15bc31e80b70c1a076406280b50086075c03581d90d6a036c260859481b71b7c8ae40c58ade)) (q (ReplayFast.packedGroup 6 0x95c53182d925f1047e04988b904520b4c02b8f8f02be086c99182c5059e0cc445b86b90db6047c8df803b04561bd4133826103320b8a115c6db0aee0b5402b84a70829047e16282d3059e024c0af821b00ae1b6c0bf93cd253a047c2b882d50026016420a84a103c2163a114cf8f045208ac8df824106ca08ec15382dc848336ec59c822500ae2b3a11dc365023d08ae6dd82388453024c45c815f04361ae436d82c70456011c8ff8228845722e416382d1012636ec0af821b00ae1b6c11591d30d722de414a896105aa311a11ccb3916f108ae6dd805723a62b3c8c742298c220fa402b84a91129089e2fe86091899088e47d81d113bd080e148828b1471057e8c3809282531c4c62b411f82fe05d42b88156811331344e98e1915bd015e5078093230e015c6dd808902520224378811e825351dca0340899b76080c8df8c1502521ae436d815f0dea0224236915882bf015c0af8b7884071b6c11186b90dea36ec0948c1500d6015c5c0815f044a073411f82030bc907360e688dc844b08941138fe7040e3fba113c1f503de3fd2112cfe11fbe07ec7f242238dde03c44c5421b8662469c29b808a840717dc5e541cd92da2842094c12906ca015c37781cd087230543e6941f06ca22e4163817e839b015c583815f8cfe508a094c0931b76015c8c3811f28ee1a3208fc8c922b10476331868480af015c3e6811d0946024c02b88b9066204740458d91058a050c0e682d30f9a047c44a825f123a011c8c3863b02be2fec45b8128823b073440880570f9a22e416982cf023a1bbc31f8f8c823b22e40499447066226140358203023a2522101c093117223241988dbb230e10840f0810b1381073602b87cd11720b1416780930d721b6c1ca8203230e078404b863b12ce4be202bc6db012622e402b81cd0d720b3c20b8467100d073602186b9058a0e541678203230e469c04b81cd0b8a45bc6d385788407010c0cd83d480af22e416786b900ae080c98b846d082d080e02b91bf0dae204408fc8951a5a011a02bc0570cc63e3ca228203205e053a02bcd2f0126047c8c380571926204202bc09311720cc408f9187116e0b4c21282230126047ca2386db0d7222e4162849f114a0cc48c388b7234e0b4c10d88c900ae2f2c4a38c89044a089c4df422593a6033c8094057812622e4169811f0662461c45b849f288e1b6c35c82c5114a086c464851d03c21bdc1128c8900ae089c01489891396275c17489b4844f084c6d240578126469c02b42258bee251210dd1a71106232c6e28927074a24b41d58bca823f22e416980930286086c78d918711720b4c0498331116e088c112860f1796047a112c8831195088e31d81d50b92087e4ce8ce28437024c45c82c505a60cc436d8047230e18ec0e681d5116e17244ce938e842b010c4f4421184220ad493442119566084429d8539009a23dc1918ad084232afc28e88f71452084429b8eb1009908465148abf156614fc1068ae904222b141d188b1005246944e44211948200a4908922122da1e545718813286e305c570420d8e1a2aca102c6e124b215c422141f786ca259a08ec90d11ee0c540f2894b128e1c344a881f711ba3aac0f28dbb00060ccc1b185f70b3e18fc1018649027a4d24165882510560a2434088310efe086c84e811d0c3d080e31f944283ef17dc14581c313f107a62db82b5038a076482d41d78e1a23520e9c0d3037f07141608e7912661e5a0d5c1c52795052620d91588263047c09841098292110207ac68301e903060608108834716bc554419f8de6155a0cec6b70f5100b6016842a83370cc46cd808a83231c3462d418b84a2326a0c4c4530225060627183d282c33fb4970933f12fe504c543415f8d6a1b6c2d2865b072d04ee36386030bbd01be33393e080db10bc09d93c11666489c0c287950f1e1e5c41191890f461da489f854f1996059c34a84b5096e088c037806d0c3e123c68f409b86be0a4c4f5402f838e167414d8221244241c444687950f1e00bc11288230f4619cc12486210c4a2a6c04d815f089e12240c59204820b220c17b8f58816b024c335864d1432419c0f790a481632aac54c4031851a070444b915680532c0c348819f006202c40828a55016a078486d92a3234e2c645958b271202013401481c501a212b40cd8b14806302d4594819f03c202c40828a55033e00c448040b1960606540828a55016a05843888b2f03c22c640588901031a07145934161816a469c0ce4105960602d45148161153a06045938711165e06540f0802916322c5436581051652461c86d91a70a3a2cac480804d2602068c2ce80f9075612b43f687e710261e6c3f985c10a0e07d42bd82e5240e2592082c19500522c5405a81e11632174c2cd85f7020a01348cf8523120106060c092a3165217f4596806b1a0106060b08a9d016a1c443898d01165e2cb49e381e11b76042c1664161a6c6067205aca29033e058405a819503022ca49148189136d060658886030ba606540c08901016a18ec0b08b1100aa06449bd81891c1106060ca81bd037e29540c081ab016a18ec0b089f506ce17449c5803d08ed06fe0c081bd016a14549cd8194830306f458180b5030218ec3484181932e06045818161009a2c440df839d1202033c02a93e9101d06060b0804d03022c420dfc5d1016906ae0e08a02834b) (q (ReplayFast.packedGroup 6 0x4603f8085055a0a8401c80110a6a515c96b822f01d500e603f8085055a0a8425c8537045e48fc686401180fe004435480610106047c150833a80230aac1508083097200e40de81dd045e1dac06d814f282600420a7c60105420a5c5148b1320a245b454b40db8072050c042829880730aa41568083010a0a842b4815500ee12e4038814f09e203ac5f983190072111431f8bd9094224d480d91231fba3c240ae80da829f28a4150808500e22f0c03b86ef04e248dc12e407f810a0ab415582a10d5a01fc93d801f01d64eb443e84371751047e9a58a2909422ffc0238a2904c2038a042c6a900ee1adc0a7863f09d2053c31f8077284a01dc5d480850aea05e2042c2a705560ab408f801f077602120a7c29d2431047e08f84b9054e0aac156801f0a2e0bcc17e82a1076e053c2de806103e1053e15686a90cf5047e35b86a900ee138c15385350a6e139c0bf82ad0552053c08f86f505560a846d0411f84e211dc322811f00e209b2153c2ad055201dc03f804100860f1c01e857d045e11dc3778537023e05fc038814f04db24d456489da80ff01dc25c864500fe3a0401f827084c307ac960422f80ee12e45a586ef0aea15f468687790631038e2ff866b0da902de31f9218810708bc04182ad0c72038c05b86dd287e03aa117c0b70c721b7435b8041007e00e41178b350ae6126423e422f816e020c01f86390d5a00e4130807704e6005c21f827b0c5502de31c80830d5a02dc00b84b91d0209841178ea884c318e43d040b78c721b74a1f808305560ab403b8639016e007c130829d0d5a4e5431580f7097a01c45e1824904d90a7625c853727de1b62136c63904da01743f4426d991e471a130c08305560ab405b801f01ee12f40718a29097223ac81d853700e22f0c02f825d8676092458d40f7876e515a05bc0830d5a038c31c80b70b920aac0ee40b781060aac15680e30dba19ec0ee408381c61b7443d85b30b4a020c07b89788107098412e85370a6a020c36e887b0b4a3c140718a2904da15cc2ba856d09c6054c14e803b006a0cec30b80b71ea2435471c8ffd02422f2c48e83a3118d0a762d285b303b909b603b86b72435098612e808300ee12e435b826d092a1f2413084b91a2249ec81d946702a509b612e85370a6a020c25c8e8104da40ec030807105332f0c147c249026109b603b86b704c3138c90d425d81061b7443d85b10b4a16cc78280e30c7201dc25c8c811a1a293c12e810328b601c400f83c7007a09cc14985a50942461c12485ff04d9097636e926510f5079e12e88e481071b7443d80e303ce098429b85b10b6618e400f803f006600e40418bb684db24d480d426181c61b7443d81e70b4a18e4514807709721adc34793dd092a010401980e511b6461c038833b0492000c7f181f31bd5079e08186dd10f6499403b86b709ca486a07bc0770c7209fc13c868881c7038c36e84b91a2616c42d98ac081c700ac03b80f725c9020e19d827d03e1009e2dc8bba800b4ef429c800501c6020c0159413004d020e00980e3010600149de853503ce106c12187c9098a040c28d8593254a4a1c31e826c81c7006c081801304861f24262851b06064ef4002853503ce14e48e7864504c223bc071426da77a14e490c426186f23c5a12eccad0051001600282430036004c00c86b50b8a2a7a121c10304864ff2104c2091299090e12185350a7210f407742499f9e253a122cd9b0675080e5e58609129904666a381190405090e009810300360c0c081824319524ff2121c10327fa0cc491d42418d6a0ef42e28986847708ec2fb85fd12a908ee4a9860912b108ae10086191fd617547f842299d1e09dc0064227916200a2111c0ef237e1c8a101cddb02563dc20fac4c1227906660e283ab057a1e543cb881313990656965860a82bf4b2c6ae413383ca0c3c001411f88d21282071ce630675024e2c390e880e701cc049851d25da31741e2870f15f22c346d14073984a1c3c0498af900e6038c8078faa81c701cc3668a290c0205f407192f10e122b1c015872480e72be436681730c020a3c3848ac7005629e408f80e3055e01cc978411f805629e4514896928024bc2049c6cd10e50226913802880af410c83981f51ec500ae0499363012604cc6dd811f0112057c02b8b89170624345598b85044e0c6c0f28003043601340ca804703c200ac5b8419580aa0e9c98e4133823e02240af851d00ae024c35c86db28722e245c186091b7622e410d8f0f009a2e1c2ce8133037a0b147578817103e1fbc0ca8b710a72011c652814300aa0c5a0cac0571712182455980930d9612b48cf8f990e322d5c4d2829f14820652099c0931e1e2e1c559831b00ae2e245c186090586032c16882c7239a27dc02381e116e203e42568f831ef6200c0f987570265047e08f8ad50332022402b8dbb17122acc5c285fd03ca088c83b828d1421066602b8199285e0a520ccc08902be015c6dd829503a22e1414a8b89248e4afc02d8b870c961f62044cb3901264d8c044815f00ae024c45b8dbb0eb2088c101819916f20b4c64493228333016c8e98e8503aa016208fc66922d502267c7815f00ae024c45c8331116e08a4991811f238a36ec16982cf01260cc402b86b90db6220c171829504c21b5c9e686f511de066411380890bee315a0ccc1cf03920b1416986b90db6) (ReplayFast.packedGroup 6 0x20644388a106de2202000c3670d66021401580710112021401580010cea02041b386b300ca01a403380910aea50fc90d825b08863f2a048c06500d2228c014804d02c2331c8c6878681130214000807b01021acc032806900ce022404884431f9609541298fb91fa609f40f78fc081230d9c1a4825b23c1022667b82b101fd0216000867501020d9c677863f2696259c04288b30122022438688848113022485b40918cea4d2c31f807b0102019403480671e7a08147e5825504a6461c9c5921d248d0226032806900c6228c0268cc707563462042c8b306ce33bc31f8967000219d49a5806500d2019c44588a3005201343d583428107222c004c70d116500060b4816f00f602041b386b302b2023c04192590dea099c131825b00120004125802b18e20b7c95288bf1b0a110a000c06900ce429c7f9824b00d2019c7a58001246e0484710400984b6098c0348067001214e4a06824b1d0e02148538f4b1fe63e240878000810b4fe41c891968013096c131800927f2092c7438391084500260348067214e3d2c7f990b50246092c000c06900ce3d2c04680090002024415a802b18e21d148e58381070642c2041c06900c61b7c33a8085010632e2042c6df0102021413f84430091021633a806900ce15346a840838e7a46aa03fccfb0f0d01ce12589e280e3092c297405f80e6439a02ec0d112a101662ec90d8807f02240b040398dc2138201acc4911e1001629b9153005600141994027a5a60cb41ab4015805633ba008c01d0c7216cc1198ea8800b12e40418005002a14d401380110a2e010c514810300b2017a008c0050d6e004400a80270972457429a85170206349a013c53528ae4b5c69c803f0a6a12e428b8513020603ac01585928037027c0528e2e802b1adc25c8083002200e400280151b36006c1bb843d0b79006e30b81430869005600280391b36004404184b90d6e005443d81eb004e00840e78043007e240c01a803b1a1a3a0481d89ad14520cec182850f25662adc5da8bd900364352013cd9b087a12e435b8015007236cc002401b9c723bdc87590e11fae116c42e40159452001425c86e50072050c3a08015284e0bd49ea84f0802b28a400284b90dca00e400a801b02861d0400e86df0d4a1b6c37180770bde09ec1408cb704de13c487f859300fe4caa00ac6df0db628a442f859323d24cac0a1807e800b009c00a92d7076e12e44d3800501be2dbc6cd8a290d6e007c02e827d23520cec3718bbf0e810176013801525ae2dbc6cd8011067602fc13c83e51135005601380050a6a2cd400884b900ba13ac5a583b700e2021400a407180ee1b8c18c40159b36020c59a8039002201dc25c86b710f602dc00a405d804e001459a80770dde0c62002c535166a00e4008808300ee12e435b8a1301ee515c8a68c810dde1b941e380051c6a0052013cd9b016e00e46cd8077004e28a425c805d207649ec038824918a650a47fb8ffd0b723f8a02ec05d00ee004401382dd1b3628a425c86b7014e1b942b9857509c63554038897d049200dca148ffb12423ff42088dea814f01dc0138d9b14521adc05a8273246e029c37a40b580ee00e435b80b5246e43fc0c786f4816b09d45db40a7a8521d0202ec07700ba224401380391b3602d202ec0770022009c01c8d9b010612e435b80a70c7e036c81d84f100e21b9450b887b002a005c02e828e81b7009c01c8d9b0022020c06d80b58c2e02d206dc6b7140221ea053c0270072366c008808309721adc2ff84a1016a21ec0538a01008e229c81d866b225201c449a40b589721b9421a8a5709e1029e01c801101061adc43d8a01002221ec0138039010601dc25c86b7207613c444a86ef00ba005c00a40278072004404184b90d6e009c37186450c7e21ec05391a9016a16d400b8395094218fc32291ff04d20a1420a88951a8a229c00640a7814e02d605a80271b3618fc6b340b5804e191431f80390972004437186b71aaa12845b391ff0829029e013863f0c8a00e40538047094247fc20a84e71051029e0418039004e366c322863f014e28a48ff833b094a2ffc07140a78bfe00ac07391ff0cd601c405a864d01ea325c5e14027804e0044053887b00ee1adc8519264814f009c36f86db0b264caa042c4b90d6e21ec5048d8d0485009e01c8d9b0022020c51484b909ea1adc081802709ce010402e805f10f60e5450483d7003e06dc0da8b3f176e4f9487f8617089220a448e918f213e04ac7338e611cb6029c8a7405f8dbe01fc1c88446804f00e46cd808300ee009c02f86df0dca0214a378318810b1a94514805d0e8210d417c85eb0c2d017e013807711220c62013c103145212e491c80e50a1e017402f8027287e01fe3a091bd0091009e02e80390022020c35b807f010247044d6875f0e761d0c013843480ff15d40818039010601dc25c86b7176e01fc44c856504624c2a03fd1b702f5017e0728575020600e4008808309721adc36f90e510ee2fa42b192ad2616487c0db8bb6807300e402f864300fe040c33d85d080ff01dc008803910f6499403f84e31ced01fe923805f83a20914008803910f616a42d38a7d0f0900e651486a50dca385ca3a93b30dca51d43528e170072012402f818f0e7e1954143871680730f0c36f864301064b1422240158b6a0ddc00a88528023004404286ad2821))))) (q (q (q (ReplayFast.packedGroup 6 0x190c0c585ca824b0d7c1ee812503da0aa4557412586be0a0c13e90a906a5048e00394110772190c06285cb06be048c42c9223028e062c8b34123800e50447cb86431976026a08fc11325c9001e00386ad045a3b3208ec91b123a230c6fb40078b460d7c35684530c861a1c13b8379024a0c8499f80068227190c550410382c2488401440ff970a03fca09819081ff0ad4388933f18b10336066813681fb34b464988ba81ef190c2d29469046a2b746e78d2481eb175c26b40e786be1b842bc883280cf3e046e685d500ce3e12072c04d02c200a40688e7281c7097c9c640db8c76128c8ac40b78c764db205ac3fd07de3932053d09317a63872052c02b0db63cea04fc2810bdd021e38487112416504c5c6402f8d4a021a000c001005d01b6000806c8123000432b408d80021f3a044c1d10ba1021e25493650a8902169b1843c80bf28a407e894f0c02017a041c3ab038a28a40cc86970d32170496782d680fb29ac5d3404782c200ac57440238b6e1bdc015804700fa0764507897b010a1bdc023807d0046020c04488c907d2021c0f44089810a0a2437b8023005629fc2fa8d4110421dfc514821d00aa2392042c07d0dee008c01585b7011a17d40428a5b13da07644bd8090810b1d6418586f7008e511c011808d0bea022403e802b12f6021441087992442027c580817d0582268c066890a813f00ac03e897b0eb20c2c37b8023011a17d40448047288e02144108799244216dc0ec904505720b0434c905b07be027c1458a26813f461c28e86f7008e511c03e80230056366c61c802911c62a440be89ba811b02240158a7f011a01f401585b716fa28c40e381d901230a2c822408d8dee008c04180898dee283c0234087a0c201841fb8e08810b3abc6218d8b1465020e2fa8c3680fb1bdc60a804680e7018472d406980564cfa023c93f008e01a461f4047804630ec51480550046181c0b58b7a804701f461d8c3f0626008c0238c3d234e1d6418581e116f600ac0b08c351832013449f818d057601cc0e38ad9005225a45174023a78e18ec015941318224cfc0158a8118b2008c0998ada80ff18ec140811280fb1c4c5bd4073a49a3062038c60b0d6e4402033c201042609ec7be40658916123c890820104ee4262031ce1d1cb61774736402780560cca008c15302a2004c01340098bee4c12002c3610aee3caa000c0010e22222a000c88b0002001443a400180020704004816080030004032806300ce0a2c123878b0ed205940cb8868800b0014459801100d300ac0b04011810601a4000806500c6222c03887970ed200440b3407180223b42034c005116601a4014896910fd0006000886c80d300044368005116600ac0b08011145201fa008c02b02c2033443440058e1a222a000c8af0022228c002807300e20004032806910ea21fc0b0824b11fe013466388050f26267a039c00527e60014154801106c21b84359916700e623b47618ed515e501ce0028001002201c40be86b300e646b40ec86350b4a3b547544073800a0d84154835300020044038808505ea459c0a3817d0dc21acc0dd8073056e007c3ed824b0c6101ce00283610552004403891670dc21acc0398ec300fa2bca039c16f00e50216154836122ce1e94514806300ce3b8c2c9816f02d242b451480671e9222cc0b088a30afe22749b488690103034402640719116002601580088023001499a80050d66092c1a4400581064f34008800100ca019c5c080051f52019c0328fc71002198c0328067052a3f141c18871051a223a002c00500561b6c359807101021634953844706fe0aca040c06500ce0044000800517022f9403887b31f9a1bfc7e8858f0ae2020490a8465023a09e47e286771159020603380651fa20a0c7de85e9115217747e4407180222e0437f806700ca3f440158071049618b2038c06500ce16ac4548fc90bba0a0c7de4011970200140088159011a018c03393cd0abe47ac8db815709ea3a5405c82ff1d7a20f408791ef0ee2342a002c06500d2019c0028b811f950016002801180561b6c359816d02de0212002c06300d2019c5c08ee6800300149e680010112018c03480671dce004413f8ef8802301a40448063000200447838005010e3c0a008c071002200040448585236e0014040851b098a055a040c00100c601a404480110b0a0a1c77c8071236e3a6c0028f030102140477e4089802201c4000808901220d9c5f2827b07ce1d52048c00117ca018c0338cb100e20d9c359809104f20cbc8ea83e71359024600080050e02027c4594089802201c414086b304fe02246ad85610eaa1b743144089800a1c04000806500c63acc75b8ea7010f1bf4459400580e200442c78593000a00ac04840119482021c00886e100e200043598089014a2f941978af2814b0d440ba4089800201c404380890885027e03180671dda3ba437e8ee481133dac79e8a65279e189c2de8850810f0004031801105fe01c403480671dce16141a882351df2021c45986fb0b263c0a043c06500d2018c03393530e0a20042bd86491d8e021c432886317d621aa043c06900c6043c0918e9b0a1e3c02008c00100d2018c0338011045a3b9a042c24b0de90046038800100c6019c2218f6b1336004479e823504ee47146d58ed903fa32dc771407186ce1acc042802b00e1021636f8571010d) (ReplayFast.packedGroup 6 0x18a029c187032603d4805404b80a21cc4416804b04563372025c8c1024201d417f40058092004431d800326c6461c29c801700d6001c3ac81ad26f601b492291e900e2338c2d291590946270c01d85371aba0f3c224827b0d56146c17b802109ea19b471e8131030a012c022805500a60014850860300ca44440538141011a177439881a71ec100162f2895d122200141b78028809704c403f85e502b22d3c2a3804b02b6026403a8731101a01642c58e5107de397202cc0b500b1012e039911128d636dc0258099012101fe301806280e3001c001863b0022461c024853926f64d8c00b8759035a01b493986b5266e3d02036c6b505f206a417a926d21d228da024c00704ee0044001863b26c606b40038049197e041c7a04049a30e18ec0389159136e2bbc2514011800e000c03582790c7601242e8871d0b92307c13b91c50b4e06bc13d910522b21d64199882f059e0ca48a3806d023602240f08e050216038c4ce801103ee259403f8093184629ca049c0f52122176487e40118022151c4b280932812073426c802904421c3485980f51709024e8008ec12016400c8048fff01ea3772044c63b009217242d38c1f000e000c03591590eb20ccc036811b0ba2441413c8329035e20bc8e284a3117e11242b7857708da13d40a989c5123a1604461900701124002024c007000601ac13c863b27aa4a8c0498c1104f6452c425827527c234840249187273601c435585a70b52128c3ac84670666456c05988e70ac6054c1688e8f0d7a275408080f480934cfc049800704f24f5405884a308ce0122058d3190125026e16987588127001c13d89f08113400c46b8fac80ff43dc87980f5184501c631d81490ba100be5d18ab906e62c22003d187000618ec3468687003e06b400381e10836174465f8287020e1d6460883090665001e31d8003003e005c0d6868d19261a1c3ac802f016e112403f85d10b9232fc35586a5050e01c4671828500761d3c3be88411b7e03f40258099034e0614398808d091638b4003946b219a241a03fc6b5079611641e7853f26be47a41438ce325b25052017d33f003f18ec3468c930d0e4d8c142801f005e01b420d808b041d01b631d85d10b921a94024d15b059e1d62017c63b003e02cc3439363050a1a34649806b0a721d641c0809322b60b3c5bc401f8c761a1c9b182850d1a324c035801f0a7214dc3ac86b516f20b140ea82d3005e1b94691402f8de618ec2e4828708a64db43a7802f08da23e200fc6f30c761a1c9b182850d1a324c0358b79041e0b14169828708a61d3c08582e3025d005e00b91ad27722aac9c540079c5a37dc6df81211cd5000e3218049009a000c01480070b9650440de81d1073a058419092210f2e461c3f7851d22ea31f46eb92991276232c49f807712cd001e321807f00da001c1b181d11486022465d9168800f1d6418591870a3a0124001802902c2001c03b836701e2031a003c7590092000c99f85a5000e058418591870a3a168c2cc8029009a007c8f480ff01360e743eb81bd24421e3c0589413041502c636386be813700a40b0829b009a039499d893a803f169c1ee86430396007c2be85d080db01242d2807f0d4a38140368007267e26dc8f480b080db190c1b180890f1a11c48b440038c861ad4673806d0d561ab42d2800303a2290c7968089033e010452c809b01ce119c8ac406d8c86172ca0881d1000603dc22f8b948093190c15293b900921b841af8003284a3bac2d288508093190c9dc82a50d6a4cfc3ac918700da168c86d871d248a45cc062819d09ba0bc417a844500921ac2036c643234e0a949bd81611b3603fc0368b71176624ec02a8603086a44bc4e581971bf101b61529187145200a40b08643023a1a942d2912f000e047c09180c90196044c5c38b7b16ae2694444806c8193190c2d282a5000e047c09187590d4a44bc35686ab234e05846cd93b9024a1c140a98a7501924e640e587d6823b0a940b080ff234e190c99f8c1126f6461c9dc85cb28220314a028f8709c604ac003811d024649642228079086a4d7c67e412b8dba294a08ec2a5267e190c60891870eb2001c08e86db0e0a0bbc9dd411d8246469c6cd815319760472092c15326f6168c60880ff023a32ec98b87d6823b04741ef8ec52621048e3d78ce0823f190c9dc83c31dd60f2c0d292d10ae602c413290bd23b1044e9138795103a147407891a7022626c44eb9311240e1c0407f86490b3e04ea089d2270f2e1da439091a70226065c09b816300aa281a089c94b10ce249c036893f17f63382078c04d095a33b46c09226818f0ad45b8933f0e1a504c615409b9cfe4b142b54007822616540038643023e017e8c387591822143c19980f10611001e08986430d5a0314a0886b5000e0f9404d805f06660cec5a99371277226da02fc6ad0eb2150402f409b8d5a1aa43fe4007a5ca1ab4a0881e10eb20ccc1de80da8007000c00386af0d5a0aa415894110666216412c87c2800f0d7c32181888007049492280070246049432180c702e6026c09593b9267e000a02cd09504023962001c327066a14f42928c5900060164873412b86be190c06285cb03164b4a04dc1230c86001ca08828704f2026c8eb868a818f001ca088113018e0e4c92492e4818f0aa432180c50b961b8435a81cb02560d6406393548257)) (q (ReplayFast.packedGroup 6 0x104009819d0aea056c1098be71b1a2f1c08d80a70951084e89c815a833b457c0b6404182da4c640204103a30e05b2020c041095103b65e5819d129901060b6815b00d6366c86d915f1a4201042ca81328083056c0209417014e3a8a03fc16d0eb2461c10d8332808305b40ad8d9b00d624148c3914b21b6348441a87590436004c02080a707ae040c03f808c814f11a460e404182da056c6cd806b120a461c8a590db1a4220d4273915f27ca004c020810b04ae021c15882128083029c1eb8469220a03b2009c16d02b6004c1e383cd006e010401e84a11b3601ac86d859522be34840998213277e46940ab4213a82e4c440f8cda503923b12099c1890265056e0f8815b04260f142fb8aea842707c40dd815a83e3084c0f8870d0bee2e120f8c21303e201ac2fb8c5a842707c4001820580d642da0fec70d170507c60f881f7263206ec0db8c6883ef0f1463541f18cda4c64028819d09420f2c62641ef82a206242764023804603ca008c413002107ae1f5801083d30fd400841d587e200420e8c3f70021013e0278010839f103c00841c987fa004202ac055002106ee3018010836f183c00841b5880200420d8c3ef002106be2048010835b0ea400841a98a5a00420d3c527002106961ef8010833f1854008419d8c0e00420ccc5470af106562a384ca82af151c0ab40238876008a0c9c55d0045063e2a980228297052c011418d8992008a0c5c571004506262b68022830f130401141858dbe008a0beca291a1d05ee1698194824b04940ad40718d4e01c20bbca29280105ce514821682e328a410c416f945205c2018ca290061053e2d1814e82db4b94035921882d7324c8c3416987460042098c1310021059e44a801080d734bca09806a814700ac051416590520042035c02b267e01aa09ec5f702790576294869314410516045814482ab1634011406b80d600ac575815d15d6283c0ad834100564b845758a29119e48840aa4163873a10920aec1c525c1003e31180228017002c007415b801631620aac00b1549054e2fa801082a312ec011414f8dc20aa40434149829229141488a1482930a2c1468b98828b1dac0ee41419a22008a09dc4ef010d04ce2b1802282574ab4011405380a64eea093cfc31faa07e46f14125989a000c62b41238742004208fc0cf1f32148c3e9411d8c7a022208dc0190649044e92b8022815f0d8c0e4903280bf0714008860f1fca017c0e280110c1e046c831914b1c12015408984a3056a16dc2358ed70fee14fc79f84cd156202b40578f7b281a3eea02fc1c50022183c08d90631452413c08982b50b6e13d408e846708b211ac82f8ed70fee3cfc7f281a700be1cc47bd87b50a1a143c2b1905b20ca10141c785091f7504761e985370675046e28e80110c1e07148c38a29209e0ad419d41138892128a059c3d913021694059401f86ce4ec2003c01f000d029600f80a48223007c10a4103803e4a52047c01f011d040600f856481ff007c65240fd803e486a07bc01f0fb503c600f8ea081cf007c3fe40e5803e2a0a071c01f19b5036e00f861081af007c96c40c9803e179a063c01f1a4d031600f9354817f007c71b40bb803e451205bc01f259902d600f8c848167007c05d40b1803e339a053c01f25fd028600f8a3e813f007c97e4099803e06c2049c01f2555024600f8266811b007c1ca408b803e4572044c01f0de9021e00f86b080ff0bc4960407599d6041c25f84f080e3007c35586d280db15bc0114067803e1dac4f44065a34a1282029c3bf07a24dc2028c5fb0021012e00f8ed48093021404540458926004201cc3a70021008e7af86d1000630d436880230289007e02891c500a6012c028801f0dd61ad437686b30dd21ae401c8421083e1a348df827308fa01142a18937009100e601c81270096014400f86b50dda1acc37486b91a52150c8df82728073014437586ed0d6e1ae411186e9003e1bb4032827300961ad435986b90071014e0258051003e1bac35a86ed0d661adc37486b9028648dc050827311a6014c01c4065a37e0142031c04d19da058202fc83d1966069a029c6b70d7203ba028cedb1bf632446b7801f04263562025c6b30d720c9c76d86011add012635a86b317f1007e13c801f27921ae4359832700920cd46b5804b003e1a8c0288ccd0d4225aa028c6b90d660c9c19a8d6b0dd61a7c376869d0dd205cc4b580d704fa027a025c6b90d660cd419386b503b227bc68e40498d461acc35c827904ee02fa022c6b50d661ae4466401f9bf6007c35a86b30d72184ca2a40398a86331200fc2770d660a4c35a86b903b236a419d85430d3e1a8c374827927420c040b940178072161c42f40118b762bdc0018bc08017021c35040078a1e1ff2002c9ef0205000e02280031c0a4a8c01580050c76304435a80070b2a1b7c0fb8177230e143c0308759003e09ec16782d100161c34a04918e8017243400885e5231d000e0228005002e000c31d81ad00d61ad400386df02ee002c1b480a900be26da022c0db002f01ac00281e10b29004644180590402019c08a81111e4d001e2c980058092004431d800326c6461c29c8017000e1d640d6937b00da49148f4807119c6456425189c3007614dc6ae844904f61aac28d82f700421b342db866d000a24745de90a100a60164032804b008a0144046405999fa) (q (ReplayFast.packedGroup 6 0x10c36d8085011607742e283b90189007e0de8007073a1b6c04280db03be32fc25586af09ba02f4064853f0186007c51480850a3a239401492210f2e1fbc2698136803f0214003805b00d60a540408dbe800f01ac04281d70016007c01d82950062001c0ec802d0dde1bc432080a3084900b604281d90db6172435580bf0849001e11881d7001600ec03582950062007c21280dd019a1744003806900c6015c0358295044a174403191bf02b20b84016903f1da63ddca2e80a4805b0384016905b03363dea052d1d31e71001e0eb800b007601ac14a8031003e109406685d117c203748df80070d5a018c8e980a4805b07ec33c90291d9e00b481340a5946a05d409c8d5f23d60c241b5827f014a0572066d1bf010a1bbc3788722814b089417080fb01ca0292003c1d7003e01ac01d8295084a002c01880dd044a46fc36d82e10bd6001c2e68063019a28d40ba91eb01f608ec5c0815d01cb043c7bb81fb1ee50336042934725ba0392031c08513dd00c604280ef0062073445e8f351e52018c1038f24807700ec0eb801f1021018e8e290128077075c0058085007603bc9238063167203347948f25040e3cd2066c06b010a11541018d6d1795018e04280628077007c0eb800b00761092052ca29010a079a01dc367010a46fc39191c50dcd007e0eb800b0db6021459c801f01de00ec06e947702be50ac5c0824d284100ee1188085268e2ce441780dd28ed007e59c81d701ba05ac0058085117636fc073801f08aa0534484401fa8ee05ac36d808517c20804382803b02ea357c18480cd03164ec400f86f128f900ee035803b094e088c0524201846228a404581bd010a0dac17782f7010e0b8c4728029195a04e40ba803b043e0772073c6db0d56039c1bf928e83af01ac25481c180c2059a06ec0dd046104de005804c819b4a5c3824031826e00c403180ef0382000c145823d13de03320e0c28b047a0a5479487130a3d04de0188063047a03bc47281c1051603340018295159e3ca2066c23d03b23ce4792829500d61c34a044031921a28a4026806302c2070416087970e421fbc6cb8b7102de0154066813719a6299c01c86991796000c018851e829b053403581d6803300649e641f18096071c113419396e2293449d415b83e2056a0c7c0d503a2073c889911d0a923f6a094c18b034d007603581288033007400c8195031e064c23c41ff810200a40b0852b00990016190800483eb15fc04741e38e0a0bbc04f416d809a048e01c812316b105ae0b5816c8007000c0b641e1842205b20edc21b02d9030e061816c812f025c0b641ab8b9e05b20d3d25902d9060e29c816c82ef4cfc0b64027804e08c2034c16d283a01a20b7c1e102d9015e02b906103f640b20b4d2e302d903360d4804c80930124118400f843a1654007408f82da33bc0018c55036e05b44a88cef00063154066816917e2060c2b9821d1856076c0b08b8d00c201540b78a3d016200a40bb8c6121b6023c62d9409034a37c2066c16d030608740ed8161141a33bc0018c5512a2069c0d581e300aa1d5c01491a513ba5024066418382da076c0b08cef00063154026805d0305078e0b6800318aa2e340f1817718b6436c63041db810a018400d804f12ca25440dfc0551c85069e4a881a71855050652b91ff028106ce10e81da835b469c0b6419b8a0241920c1ca29007206fa0adceb51bb103560ad818303d203520c1ce591ca615246ef40818102058207fd05b1c12074483040db80860292056c035004a02b206cc1b10ea50196025806481ab08646f040b5816a073c0da8e4c816b39940d79108815b442489381af1cc9026e1af8361039902360e28322809f00ac00d8380804b4a444a84021a13a074484b401b812a05b400d822d06ba0a8c0428bc50f0605642ac82b5041e2de43be804905a613d401080251f0638740278dbf015a22ec17189991079009637081c903620094709402182da006c116808506ba15645bc820f05a636fc02484f50efa0a8c5e287830dc20ad445d82e3004207ec10081b11c4e009607f85c7011a010c02585c51a123b22010c1590dc207fc056883d0ea2472406c80d5004206b40128e4f009602d200dc16d01b6156415186e1013649ac116819b0036000c07f8095117601345e581b70072430c72781f92125006e1ae82a301b6026c935804909ea08b4042802b178a15640d9851b107e4a9400d82330529006e45d8dbf0efa25340cf801b03ea07fc41e91ef0452060c3a442299cc207e486441ff943a3e2a0facf832136060c41e91ef0e9106ce1ae82a301b6026c93581f50091026e04d816c81b7156415186e100561d143bb91ff00922de410e81b3231e013406d92bf248a0a0411440db81b62f2c0db803903fe393a119c251036508c63ac816c83eb07d441f422fa82e20fa116d1ff02861d12114d18f0452502435d85e4845705b48d380030941088e36d80ba842706945ad413382a204ca018c19f006104762bb811c8387070c109418d8c861aac0c68dcf1a11088618f8922843b366c0b642199cbe1524732421793b22692102c2051e4508561b093f323c102e605c941684274a1465541f7833e25620adce6b1e26378a086c10d202a406c0e48df2821b04340e881e91bf104366f881cf202d010601a8883039e07a4086401382da004c00181f68027) (ReplayFast.packedGroup 6 0x2f2c0fa81a502a6447201ac005234a01ac00181ad001e087403e81310bca054c5e5400f835a087401a8133000a012400780238946008c254400f806a4f3410e8165006a043400794090256503401084e7011500d610e80270b29003e002814b042a003a005c10309be002c0a8819d043a009c0208035008a017c039c07b00f90116020819d004100d6020821d02a2009c482810309b6137c005819d000a0d8402591a500ca49fc0568c7b006a4d140fa8045184d0106081800b00c100fe273802d803e004c4414005804e06b401f807f00e600b4002878f0fe6040c28e821d012224140478061010a021c0fa8505008207644f790650392381a020c0a9045500fe03f8073005a00143c7808f010a05840148091043a082c25886c327ae1664020940504550016042803f000a032c02fd02104550106042816100c208740ec89ef00f63f9402f807c805b0874048807f120a02140b0807300c200b402080750ae6408403d843500fa06740a2805f1fca407c0fa91e680bf017c5e5407d920a04c40c981f5223a443c0ea8e6a80eb01fc0398091005a0104014808502c20a6c0478103045603a403a86e509c6136c081851d00c2087403d813100fa220c0c987f5020e03c425886c314ed01d61158061043a01ec44181071d4601d203dc061002604c40db8bca808315d41b38d431cf605fc115807b0236055a016c07f005202140b0829b011e040c04880730196139c26f84e5007e1e3c3f98061026200b4081851d043a01f405d804080fb064c03e81f50d86084c2f2409182a2061403f8061043a023c04a812b281a1c345b88091121a015463b4091836e02445c182612629025610e859480e70874039808f0b2a040c0a0816709ce0874095940d0117007c07440878366023a039c21d120a023c0d981f500e601fc52b808f0052087408184e7010e07d40128b7106de022c0db809125463082043ca57120a00660438019222e073c72c4091836e06ec0cf8124810f449c73581d1223901f61308087262a16ac5e584d9036e05f2039c073224e44240d8911680e701cc0da81e9220501ce88781eb223901668328e07035e415a020c1a7094100d605a8882803f010400f8034809f08fc0e6403b802240e438681fd0c9200bc081809121b608340268b870052307431e863f16ae28441d581c2805f15642f640118e1a0164026804f037600bc328864f0ba600448f68b9f14c224540688055035201847348dc725ba02cc25481668023013c0088055037601cc02c802f0006013402786510dee19242ee90b700aa06ec01c803b150a07149e5877b02e100ee319868502d6304401d401180060164026804f037600bc328864902062394489890f0a3a18cc0e280390d0a1a1c9e5849105121dec3e581730bba004202cc90d009e08745b881a503760154039404f805e193c3248b89035a093c081851d000601345c18161121a2d5c2cd85f7034100be0178085156500ee02a8058805f194432785d30dee0b84386809f0076006c027806100fa07940dd80950dfa04bc01780551e9a39aa04ad08f04ee4b0c096407d80c20b84027801b0376245403e81be80771c343278b89013e1c341708651000605bc5b8809512262e3c07c859b03ca17dc01d82a306ba15645e28f8280770b8437b8b09005e0a7c01d40958dee0b8404f86490c661a1c04a89650c9218cc608868704f203d201dc2e10d8200ec3ce879f108a20742f1816f16e213fc25884ad09ee04dc0268fa3164207ba04fc2e102ed009e0038026813b28a40f840999452047a04bc17b046100fe514803e800328a4000409183b608c2045c1050461020651481d280ef03041184071972208c2037ca75046101b651491fc80d328a44584063945211d202dca29101d015e5148cd280a728a409a404394520b0201dca2905cd00c6042804e805b10d406c8742804310940b3401f803e07a40e78dc2803f371c0e88f60803307a40e48e64800f040c06e8007043a007c0c18019010a291c02d8238803f001c0c1806b0952001c0c181c080330064003818300d61b6c04285c50b8e02dc4c080310042055c00f84a108d6119c0ba831d0111008636d80b705520dec0618099018d007e118800700321714018801f008600b404286db016e260406b8b390306050c0358157004206ec01d809f018a0bc49ff82e303ed00ee0c181bb0286130c2858071039603540c781a30392052486240218462001c36d80190b8a02dc0188157003e010c0168b390306050c01d850b0e0a03540c782f5004207e4865403b8462001c36d80190b8a02dc0188157010a260406b80431672060c0a1821d00d61bdc170808b01b6027c5c0807705de0bc473b824103320b8c3a78dbf024e056463d813f217100c61188155030e078a016c6db072202740c380c4803f18d400f81b900dd007e0038c1f278a00649fd8b8115b9006659c8007003201dc3218b8104d50066003821d030603745bc8031019a4dea003c019000e016c06e82388033001c36d80850032137427180530289006600f800700861b6c042853f083600b4355839300763ed432292cb03ba06540368091003100ee514801f000e14fc0168085072625a40de839d0a3a025c0c6803b11ca00a491087970fde4a6409b403b9452001c29f802d003e25a41ce80850726025c0ff818c805b)))) (q (q (ReplayFast.packedGroup 6 0x7462d401782de000a002c1690009004e015800b0026148c08b4013802600ac4f9401380322432002c0210006040c0c1800f00d6004c00b801b001600045b8808500761b0c2568b83156600145c290db005b2e1c014c59d00461984017402392ca00a414f884d00d9006e386801780420814007806b171a002c0018103001e01ac0c18c2b0006004c081800f00d6060c0468161010a011c36280170c7a127c1278649000a316c86d8c610b3a058c011933913560a7c0508d00802f004c0468161010a011c007806b17e20eac98087ed0fce1fc4409879b0eb6464400180210026040c007806b030603e498f80532812316c014836521521b8403880371ba5004e007806b022d00162fb81e51cda0a1470e40038026003c020801b005602144b280410056021400b8003001600b401c8005121e18f48a18042805b01040158085002e000c0188061008a0d9408e802d1c7643c402a81b7121d0116486804380060104018806100aa010c0db8bcb1bd9010e020803100c206fa011c0cf0045010601080010027003c0358012800b00140b6403f800a02ba01ec005012d00de00282d4805b00141e940138e1a023a000c00502c2013410281c5001e040c035851d0002004c01c81b701024c42009c005009a05bc5b88909095a135401687f0800300040078013006b215413d824e802700140008205009605840e2804d007206dc0098069013a27fa009c005040a06dc00080bb0c6e01e4009401f8cda003a000c00f000208140b08b57006a2692000c037004e001c000801f007a2e14002816f16e2013408190db0a3a45d43f3918916ae2e345458b86807b00144d4820480030014102804d00020eac5ab4001807a040c86d851d000100f60038b84806f08140078037092200140268039000e05845c28b570206436c28e8b87000200d431f89a50d0a007c32481b7103500de0028205009a00e40038161170a2d5c08190db0a3a2e1c0008035134a007c5eb9298806b001402680d3010500060028b87111201340b08a11038e015c0318e9d019600044d281130051001e003803380420812003c007001500260029036800f001c019816100ba0022019c16100120344074400782c2002406985f7013e01ac0038161038a078410b400982c200240b081c5104200b63cc8042804b1c3455a4023832e016a010c003001d007e0c2812880330014026852316e1004e002804d00c210d472780bb0245003e0138cee80170134002c00b0046007c0d6929b14ae002c011801f2536003c72a80050dc215cc0718111003200b400981ad021a2f2c01a80ed039a071c07f401f8016008c01084f1001e08740d68049000a007c01e92a3023604040bb401f8016008c01084f1073a00640168013043a06b402480050dc200cc11e835f1cee03f47518107004a007c08688e518f6064c5e580ed09b244647d08a7b0b3a140c27f892a80670084002803f0066010411b80368083003c13e9244807f002c00780050dc24a8c03340338016008c01084f1003200b400781ad007e3a8c01b80250b5604342f58277006500fe007821d035a01240058005029e05da01bc00b004600842788019005a004c0d680050dc208747518647020e0224012810d003e2f2c01a80ed013631ec0e39060804b003c00580050dc200dc0128092804300b40098103035a0014379818909c600840128f6f045d009610e81ad009200940024033802606b4076804e803300b408181ad000600cc01f80190302070200cc21d001e00b4019803f035a000c005802309e23a8c08390db00d601842ca9309003e422c00c403f843a003c0d690db00260124002857313c218f408484788067008c009800b000a00cc2b980e325424a6a019c0130206001401984e3016246e2019c1ad246e0084016c041001e06b40198573020600b4035821d21b6008c02f8181000a165402480f30266004c0394033800a00b4007821d00d616540d6804921b603cc099802300be004c00584f122964f940198ea3282e056c98840338016008c278800f014e00b60d684a88047004c081821d035a012400284e7005a4bbc01980210172009c2ca8023026500b60d691ff020606b427380210952003c009810309ce00b437891e5035a087402484e502622f2c002809b006a071c0c986e100160d7c0338bf300d6436c08494090b2a04cc2bf8058806b08740d6804902c100b600293670206139410e81ad0092004c27380eb0066008425480050dc20224007867d1f4a20fa009c0050aea0d84009817901be00b2009c21d000a06b40248147002500b610e81ad00920014009c013004b0aa40bb4013801e040c00283610aea002c370813b09ce4af4049400f835a018408181ad001e001410e8013004204342738027120a006401281f5003e064c0378077281a0d52009c027035a00d42508573089200140328103001e0874016801309ce01f409885e500a22532009c1ad006a12842b9800f043a4a5c0028065001613c424e8013041201d2016c21d252e0014032800b099a503405c941709e200b4055801327ca0094785901f15623d9a01ac1ad00f60874007806b120a503401a8045021a004c80f8025007e046203dc21d001e01ac48281ad006a01140868399002601d680f90190a923eda022c21d001e01ac4828005234a000c0d681930bca) (ReplayFast.packedGroup 4 0x8400280010e1a0084001800500020584019800f00d605bc4a8800b011a30aa002c0030012021415a8033000a003c86d806b02de002c4a880471856318436284ad00510026386800301d2001400780850066436c035816f00162dc436184ad005a2aca002c00520720022002c00901d2008400380850012004400285f700490016001800d02de001c042810b00420014003801903e6220c01e8aba8033000c0b780191f0604547f74019810a2c847a281211fdd00460018021000e021400486c100221bdc0b7800d03ca1c340058b71003212b407c8b8306c6166c2fb8c4500463e0c14b8bc480330084008870d17060884508400d800e0214004801104ee4b0c142800c801300cc0018019000e00ac04280090016007c48c8abd135e05bc5b894090131007e00f80090032001c01585f7010a00c44b188fd005e18fc0f28c11006d00c600c80070012021415a8031007e07b40238007005617dc0f28037a8123fba018c003000e00ac00580311d9625c40cb816f013228b2018c003000e00ac0058085131e27f40b78d8b12b62b5a017c0070056021447e8ecb11bd002600f8019000e002400dc00302de004a004c019000e00ac6328019000e0d9401585f70b36001403c811d0012000c0b78c2b233e2fc200cc0190056316a00cc0210002)) (q (ReplayFast.packedGroup 2 0x1c0108000800f1c340018021000a001c08191bf001e436c0358137083e10840b785d318aa2514615808d02c2021400490a90356011c5f880f907561fe466f80f70881001e01080030022001c015800b001a05bc004801b0e1a31546158b4517e100360068011803a0642006c015000d002601a8002800b) (q (ReplayFast.packedGroup 1 0x2e0c5c68ab3002e004c5b8810b01f2040c210841f001e002401d8b5707564c0474c813d1f361fb45c28659104641745c34011a37e0012006c0850003) (ReplayFast.packedGroup 0 0x27000600140008021001a002c0088007121a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32954 : (runProg 6 (evenMask 217) (s32954,get4 s32954 0) p32954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h48 h64 h76 h84 h87 h96 h99 h112 h116 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u80 := (R (R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96) u112 112)
  have u23 := (R u87 Z1129 87)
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
  have good : Claims4 f s32954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R (R Z7454 u80 80) u99 99),(R u1 Z4 1)⟩,⟨(R u20 Z980 20),Z5227,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1830,(R (R Z5761 u48 48) u112 112),Z1830,Z1830⟩,⟨(R u20 Z2675 20),Z6796,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z293,Z4387,Z7592,Z293⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5395,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u7 Z1984 7),Z5960,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z6893,Z2914,Z2914⟩⟩,⟨⟨Z519,(R (R (R Z4819 u48 48) u76 76) u112 112),(R Z7799 u99 99),Z519⟩,⟨(R Z1389 u123 123),(R Z5513 u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2207,Z6292,Z2207,Z2207⟩,⟨(R (R Z3258 u123 123) u128 128),Z7023,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4953 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5631 u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2414,(R Z6604 u99 99),Z2414,Z2414⟩,⟨Z3517,(R Z7220 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3783,(R (R Z7488 u80 80) u116 116),Z35⟩,⟨Z1032,(R (R Z5261 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1862,(R (R Z5796 u48 48) u112 112),Z1862,Z1862⟩,⟨(R (R Z2741 u54 54) u61 61),Z6823,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4619,(R Z7630 u116 116),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z5426,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6024 u116 116),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2952 121),Z6919,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z557,(R Z4847 u76 76),(R (R Z7832 u99 99) u116 116),Z557⟩,⟨(R u20 Z1405 20),Z5562,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2245,Z6370,Z2245,Z2245⟩,⟨Z3337,Z7064,Z3337,Z3337⟩⟩,⟨⟨(R Z783 u48 48),(R Z4981 u96 96),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1723,(R Z5648 u96 96),Z1723,Z1723⟩,⟨(R u57 Z2522 57),(R Z6712 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3579,(R Z7285 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7516,(R u65 Z70 65)⟩,⟨Z1079,Z5301,Z1079,Z1079⟩,⟨(R (R Z1920 u69 69) u103 103),Z5826,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 Z2815 126),Z6853,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4737 u76 76),(R Z7703 u116 116),(R u65 Z427 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5453,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6108,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R Z6937 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,(R Z4880 u76 76),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5588 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6440,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3386,Z7096,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z875 20),Z5016,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1749,(R (R Z5690 u48 48) u112 112),Z1749,Z1749⟩,⟨(R (R Z2585 u54 54) u58 58),Z6737,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,Z7326,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z3881,(R Z7559 u116 116),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1115,(R Z5349 u96 96),Z1115,Z1115⟩,⟨Z1957,(R (R Z5849 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u87 Z2858 87),(R Z6872 u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨Z476,(R (R Z4786 u76 76) u96 96),(R Z7757 u116 116),Z476⟩,⟨Z1341,(R (R Z5489 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2171,(R Z6208 u99 99),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6969 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z663,(R Z4900 u76 76),Z663,Z663⟩,⟨(R u126 Z1536 126),(R Z5607 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,Z6512,Z2339,Z2339⟩,⟨Z3445,(R (R Z7156 u99 99) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z916 u84 84),Z5047,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1787,(R (R Z5718 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2635,Z6774,Z2635,Z2635⟩,⟨Z3691,(R Z7400 u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R (R Z7459 u80 80) u116 116),(R u1 Z12 1)⟩,⟨(R u20 Z984 20),(R Z5236 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1834,(R (R Z5770 u48 48) u112 112),Z1834,Z1834⟩,⟨(R u20 Z2679 20),(R Z6804 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4441 u48 48) u96 96) u112 112),Z7596,(R (R Z297 u69 69) u72 72)⟩,⟨Z1182,(R (R Z5401 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z5976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2928 u128 128),Z6897,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4828 u76 76) u96 96),Z7809,(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1393 u123 123),(R Z5517 u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2213,(R Z6308 u80 80),Z2213,Z2213⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7029 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4959 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1659,Z1659⟩,⟨(R Z2426 u48 48),(R Z6632 u99 99),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3531,Z7232,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R Z7494 u99 99),(R u1 Z39 1)⟩,⟨(R Z1047 u23 23),(R (R Z5278 u48 48) u112 112),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z5800 u48 48) u112 112),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2764,(R Z6832 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4655 u48 48) u112 112),(R Z7641 u116 116),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R Z5431 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z6044 u80 80),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2960 121),Z6924,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z563,(R Z4857 u76 76),(R Z7848 u116 116),Z563⟩,⟨Z1410,(R (R Z5567 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2252,Z6386,Z2252,Z2252⟩,⟨Z3352,(R Z7071 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R Z4986 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1727,(R Z5652 u96 96),Z1727,Z1727⟩,⟨(R u121 Z2542 121),Z6718,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R Z7295 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,Z7522,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5307,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,Z5832,Z1924,Z1924⟩,⟨Z2825,Z6858,Z2825,Z2825⟩⟩,⟨⟨Z436,(R Z4742 u76 76),(R Z7721 u116 116),Z436⟩,⟨Z1319,Z5462,Z1319,Z1319⟩,⟨(R u121 Z2128 121),Z6124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z6941 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,(R (R (R Z4884 u48 48) u76 76) u112 112),Z632,Z632⟩,⟨Z1478,(R Z5592 u96 96),Z1478,Z1478⟩,⟨Z2310,Z6456,Z2310,Z2310⟩,⟨Z3413,Z7108,Z3413,Z3413⟩⟩,⟨⟨Z895,Z5020,Z895,Z895⟩,⟨Z1754,Z5695,Z1754,Z1754⟩,⟨(R Z2607 u116 116),(R Z6749 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,(R Z7336 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4023 u48 48) u76 76) u112 112),Z7568,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,Z5361,Z1123,Z1123⟩,⟨Z1962,Z5854,Z1962,Z1962⟩,⟨(R u87 Z2869 87),(R Z6879 u116 116),(R u87 Z2869 87),(R u87 Z2869 87)⟩⟩,⟨⟨Z486,(R Z4796 u76 76),Z7765,Z486⟩,⟨Z1364,(R (R Z5493 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2180,(R Z6236 u80 80),Z2180,Z2180⟩,⟨(R u126 Z3204 126),Z6979,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z683,Z4926,Z683,Z683⟩,⟨(R Z1547 u96 96),(R Z5612 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2346,Z6532,Z2346,Z2346⟩,⟨Z3456,(R Z7191 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z958,Z5055,Z958,Z958⟩,⟨Z1818,(R (R Z5732 u48 48) u112 112),Z1818,Z1818⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6782 u80 80),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3708,(R Z7413 u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R (R Z7466 u80 80) u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z988 20),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1838,Z5775,Z1838,Z1838⟩,⟨Z2683,Z6809,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z308 7),(R Z4465 u96 96),Z7604,(R u7 Z308 7)⟩,⟨(R u20 Z1200 20),Z5408,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2030,Z5990,Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z6902 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,(R (R Z4833 u76 76) u96 96),(R Z7817 u116 116),Z548⟩,⟨Z1397,(R (R Z5525 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2228,(R Z6328 u80 80),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7048,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4966 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5640 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6652 u99 99),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3564,Z7253,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R Z7499 u116 116),(R u65 Z62 65)⟩,⟨Z1054,Z5287,Z1054,Z1054⟩,⟨Z1893,Z5810,Z1893,Z1893⟩,⟨Z2770,Z6838,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4669 u48 48) u112 112),Z7654,(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),(R Z5435 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6056,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6928,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z569,(R Z4864 u76 76),Z569,Z569⟩,⟨Z1424,(R (R Z5571 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2262,Z6408,Z2262,Z2262⟩,⟨Z3372,(R Z7077 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4995 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z5669,Z1736,Z1736⟩,⟨(R u121 Z2550 121),(R Z6724 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3611,(R (R Z7300 u80 80) u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3858,Z7530,(R u20 Z158 20)⟩,⟨Z1103,(R Z5314 u96 96),Z1103,Z1103⟩,⟨Z1937,(R (R Z5840 u48 48) u112 112),Z1937,Z1937⟩,⟨Z2836,Z6862,Z2836,Z2836⟩⟩,⟨⟨Z456,(R Z4748 u76 76),Z7737,Z456⟩,⟨Z1326,(R (R Z5474 u48 48) u112 112),Z1326,Z1326⟩,⟨Z2151,Z6168,Z2151,Z2151⟩,⟨(R u64 Z3090 64),Z6947,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4888 u48 48) u76 76) u112 112),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1487,(R Z5596 u96 96),Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z6472,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,(R Z7135 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z908,Z5035,Z908,Z908⟩,⟨Z1758,Z5700,Z1758,Z1758⟩,⟨(R Z2612 u116 116),Z6754,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,Z7342,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,(R Z4203 u96 96),Z7582,Z267⟩,⟨Z1127,(R (R Z5375 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1968,Z5863,Z1968,Z1968⟩,⟨Z2885,Z6885,Z2885,Z2885⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4800 u76 76) u96 96),(R Z7774 u116 116),(R Z490 u76 76)⟩,⟨Z1369,Z5504,Z1369,Z1369⟩,⟨Z2187,Z6252,Z2187,Z2187⟩,⟨(R u126 Z3208 126),Z6986,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z695,Z4936,Z695,Z695⟩,⟨Z1560,(R (R (R Z5618 u48 48) u96 96) u112 112),Z1560,Z1560⟩,⟨(R u126 Z2384 126),(R Z6564 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,(R (R Z7200 u80 80) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u20 Z972 20),Z5204,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1822,(R (R Z5737 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2667,(R (R Z6786 u80 80) u99 99),Z2667,Z2667⟩,⟨Z3715,(R Z7422 u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R (R Z7477 u80 80) u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z994 20),(R Z5245 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1844,(R (R Z5789 u48 48) u112 112),Z1844,Z1844⟩,⟨Z2687,Z6813,Z2687,Z2687⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4563 u48 48) u112 112),(R Z7617 u99 99),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z5422,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,(R Z6004 u99 99),Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6909,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z553,(R (R Z4837 u76 76) u96 96),(R (R Z7825 u99 99) u116 116),Z553⟩,⟨Z1401,(R (R Z5552 u48 48) u112 112),Z1401,Z1401⟩,⟨(R (R Z2240 u99 99) u123 123),Z6352,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3319,Z7058,Z3319,Z3319⟩⟩,⟨⟨Z775,Z4975,Z775,Z775⟩,⟨(R u65 Z1704 65),(R Z5644 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6680,Z2507,Z2507⟩,⟨Z3570,Z7267,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R Z7510 u116 116),(R u65 Z66 65)⟩,⟨Z1067,(R (R Z5295 u48 48) u112 112),Z1067,Z1067⟩,⟨Z1903,(R (R Z5819 u48 48) u112 112),Z1903,Z1903⟩,⟨(R u126 Z2807 126),(R Z6846 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4711,(R Z7680 u116 116),(R u65 Z418 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5439 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z6080,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6932 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,(R Z4868 u76 76),Z599,Z599⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5583,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2276,Z6420,Z2276,Z2276⟩,⟨Z3380,Z7084,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z856 65),Z5010,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z5684,Z1741,Z1741⟩,⟨Z2576,Z6732,Z2576,Z2576⟩,⟨Z3633,Z7314,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z3864,(R Z7544 u116 116),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1110,(R Z5340 u96 96),Z1110,Z1110⟩,⟨Z1951,(R (R Z5845 u48 48) u112 112),Z1951,Z1951⟩,⟨Z2852,(R Z6866 u99 99),Z2852,Z2852⟩⟩,⟨⟨Z463,(R Z4769 u76 76),(R Z7750 u99 99),Z463⟩,⟨Z1337,(R (R Z5481 u48 48) u112 112),Z1337,Z1337⟩,⟨(R (R Z2162 u46 46) u58 58),Z6188,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3120 u123 123) u128 128),Z6959,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z652,(R Z4895 u76 76),Z652,Z652⟩,⟨Z1498,(R Z5602 u96 96),Z1498,Z1498⟩,⟨Z2326,Z6494,Z2326,Z2326⟩,⟨Z3437,(R Z7143 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5039 u48 48) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1762,Z5705,Z1762,Z1762⟩,⟨Z2623,Z6760,Z2623,Z2623⟩,⟨Z3677,Z7367,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z271,Z4239,Z7588,Z271⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5383 u48 48) u112 112),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z1974,Z5869,Z1974,Z1974⟩,⟨Z2897,Z6889,Z2897,Z2897⟩⟩,⟨⟨Z503,(R Z4810 u76 76),Z7788,Z503⟩,⟨Z1375,(R Z5509 u96 96),Z1375,Z1375⟩,⟨Z2194,(R Z6268 u99 99),Z2194,Z2194⟩,⟨(R u64 Z3220 64),Z7003,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z701 u80 80),Z4949,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u87 Z1590 87),(R Z5624 u96 96),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2396 u112 112),Z6584,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3503,Z7205,Z3503,Z3503⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5215 u48 48) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1826,Z5750,Z1826,Z1826⟩,⟨Z2671,(R (R Z6791 u80 80) u116 116),Z2671,Z2671⟩,⟨Z3722,(R (R Z7446 u80 80) u99 99),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R Z7455 u80 80),(R u1 Z5 1)⟩,⟨(R u20 Z981 20),(R (R Z5228 u48 48) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1831,Z5766,Z1831,Z1831⟩,⟨(R u20 Z2676 20),Z6797,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4411,Z7593,(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5397 u48 48) u112 112),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u7 Z1986 7),Z5964,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,(R Z6894 u99 99),Z2920,Z2920⟩⟩,⟨⟨Z535,(R Z4822 u76 76),(R Z7800 u99 99),Z535⟩,⟨(R Z1390 u123 123),(R (R (R Z5514 u48 48) u96 96) u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2209,(R Z6296 u80 80),Z2209,Z2209⟩,⟨(R (R Z3259 u123 123) u128 128),Z7024,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4954,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1614,Z1614⟩,⟨(R Z2422 u48 48),Z6620,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3519,(R Z7225 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,Z7490,(R u1 Z36 1)⟩,⟨Z1041,(R (R Z5270 u48 48) u112 112),Z1041,Z1041⟩,⟨(R Z1866 u99 99),(R (R Z5797 u48 48) u112 112),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6829,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4623 u48 48) u112 112),Z7631,(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),Z5427,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6028,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z559,(R Z4848 u76 76),(R Z7835 u116 116),Z559⟩,⟨Z1406,Z5563,Z1406,Z1406⟩,⟨Z2246,Z6372,Z2246,Z2246⟩,⟨Z3339,(R Z7066 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z811,(R Z4983 u96 96),Z811,Z811⟩,⟨Z1724,(R Z5649 u96 96),Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,(R Z7288 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,Z7517,(R u65 Z71 65)⟩,⟨Z1082,Z5303,Z1082,Z1082⟩,⟨(R (R Z1921 u69 69) u103 103),Z5828,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u126 Z2816 126),(R Z6854 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4738 u76 76) u96 96),(R Z7710 u116 116),(R u65 Z428 65)⟩,⟨Z1315,Z5454,Z1315,Z1315⟩,⟨(R u121 Z2123 121),(R Z6112 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z6938 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z623,(R Z4881 u76 76),Z623,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5589 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6444 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3388,Z7097,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z877 20),Z5017,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1750,(R (R Z5691 u48 48) u112 112),Z1750,Z1750⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6741 u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,(R Z7330 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4007 u76 76),(R Z7562 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,Z5355,Z1118,Z1118⟩,⟨Z1959,(R (R Z5850 u48 48) u112 112),Z1959,Z1959⟩,⟨(R u87 Z2860 87),Z6874,(R u87 Z2860 87),(R u87 Z2860 87)⟩⟩,⟨⟨Z483,(R Z4791 u76 76),(R Z7761 u116 116),Z483⟩,⟨Z1358,(R (R Z5490 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2173,Z6212,Z2173,Z2173⟩,⟨(R u126 Z3197 126),Z6972,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4902 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5609 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2342,Z6516,Z2342,Z2342⟩,⟨Z3447,Z7158,Z3447,Z3447⟩⟩,⟨⟨Z917,Z5050,Z917,Z917⟩,⟨Z1788,Z5722,Z1788,Z1788⟩,⟨Z2637,(R Z6777 u116 116),Z2637,Z2637⟩,⟨Z3692,(R Z7401 u80 80),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R Z7460 u80 80),(R u1 Z14 1)⟩,⟨(R u20 Z985 20),(R Z5237 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1835,(R (R Z5771 u48 48) u112 112),Z1835,Z1835⟩,⟨Z2680,Z6805,Z2680,Z2680⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z7598 u99 99),(R Z298 u69 69)⟩,⟨(R u20 Z1193 20),(R (R Z5402 u48 48) u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1995 7),Z5980,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6898,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4830 u76 76) u96 96),(R Z7810 u116 116),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1394,(R Z5518 u96 96),Z1394,Z1394⟩,⟨Z2216,(R Z6310 u80 80),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7034 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4962,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5636 u48 48) u96 96) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2427,(R Z6636 u99 99),Z2427,Z2427⟩,⟨Z3533,(R Z7246 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3792,Z7495,(R u1 Z40 1)⟩,⟨(R Z1049 u23 23),Z5282,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z1870 u116 116),(R (R Z5801 u48 48) u112 112),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2766,Z6833,Z2766,Z2766⟩⟩,⟨⟨Z387,(R (R Z4659 u48 48) u112 112),Z7646,Z387⟩,⟨(R u121 Z1276 121),(R Z5432 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z6925 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z564,(R Z4860 u76 76),(R Z7852 u116 116),Z564⟩,⟨(R u20 Z1411 20),(R (R Z5568 u48 48) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2256,(R Z6394 u116 116),Z2256,Z2256⟩,⟨Z3353,(R Z7072 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R Z4987 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R (R Z5656 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u121 Z2544 121),Z6719,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,(R Z7297 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7525,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5309,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z5836,Z1925,Z1925⟩,⟨Z2826,Z6859,Z2826,Z2826⟩⟩,⟨⟨Z440,(R (R (R Z4744 u48 48) u76 76) u112 112),(R Z7725 u116 116),Z440⟩,⟨Z1320,(R (R Z5466 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2131,Z6128,Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R Z6942 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z635,(R (R (R Z4885 u48 48) u76 76) u112 112),Z635,Z635⟩,⟨Z1479,(R Z5593 u96 96),Z1479,Z1479⟩,⟨(R (R Z2316 u46 46) u61 61),Z6460,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,Z7112,Z3415,Z3415⟩⟩,⟨⟨Z897,(R (R Z5022 u48 48) u112 112),Z897,Z897⟩,⟨Z1755,Z5696,Z1755,Z1755⟩,⟨(R Z2608 u116 116),Z6750,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3653,Z7337,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z247,(R Z4035 u76 76),Z7578,Z247⟩,⟨Z1124,(R (R Z5366 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1963,Z5855,Z1963,Z1963⟩,⟨(R Z2872 u103 103),(R Z6881 u116 116),(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4797 u76 76),(R Z7766 u116 116),(R Z487 u76 76)⟩,⟨Z1365,Z5498,Z1365,Z1365⟩,⟨Z2183,Z6240,Z2183,Z2183⟩,⟨(R u126 Z3205 126),(R Z6980 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z685,Z4927,Z685,Z685⟩,⟨Z1553,(R Z5613 u96 96),Z1553,Z1553⟩,⟨Z2347,Z6534,Z2347,Z2347⟩,⟨Z3458,(R Z7192 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u87 Z961 87),Z5198,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1819,(R (R Z5734 u48 48) u112 112),Z1819,Z1819⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z6783 u80 80),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3710,(R (R Z7416 u80 80) u99 99),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R Z7468 u80 80) u99 99),(R u65 Z21 65)⟩,⟨(R u20 Z989 20),(R Z5241 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1839,Z5780,Z1839,Z1839⟩,⟨(R u20 Z2684 20),Z6810,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4487 u48 48) u112 112),(R Z7610 u116 116),(R u7 Z315 7)⟩,⟨(R u87 Z1212 87),Z5413,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2042,Z5992,Z2042,Z2042⟩,⟨(R u57 Z2941 57),Z6903,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z550,(R (R Z4834 u76 76) u96 96),(R (R Z7821 u99 99) u116 116),Z550⟩,⟨Z1398,Z5531,Z1398,Z1398⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6332 u80 80),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7051 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4968,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5641 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6664,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3566,(R Z7255 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,Z7500,(R u65 Z63 65)⟩,⟨Z1056,Z5288,Z1056,Z1056⟩,⟨Z1894,Z5812,Z1894,Z1894⟩,⟨(R u126 Z2800 126),(R Z6841 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4671 u48 48) u112 112),Z7659,(R u1 Z396 1)⟩,⟨Z1282,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1282,Z1282⟩,⟨(R u57 Z2099 57),Z6060,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6929,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z570,(R Z4865 u76 76),Z570,Z570⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5576,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2264 u48 48),Z6410,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3373,(R Z7078 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),Z5000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,(R (R Z5673 u48 48) u112 112),Z1738,Z1738⟩,⟨(R u121 Z2551 121),Z6725,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R Z7302 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3859,(R Z7537 u116 116),(R u20 Z160 20)⟩,⟨Z1105,(R Z5327 u96 96),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5841 u48 48) u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2848 u23 23),(R Z6863 u99 99),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z459,(R Z4749 u76 76),Z7744,Z459⟩,⟨Z1328,Z5476,Z1328,Z1328⟩,⟨(R (R Z2157 u46 46) u58 58),Z6172,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z6948,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4889 u76 76),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1495,(R Z5597 u96 96),Z1495,Z1495⟩,⟨Z2322,Z6476,Z2322,Z2322⟩,⟨Z3425,Z7137,Z3425,Z3425⟩⟩,⟨⟨Z909,(R (R Z5036 u48 48) u112 112),Z909,Z909⟩,⟨Z1759,Z5701,Z1759,Z1759⟩,⟨Z2613,Z6756,Z2613,Z2613⟩,⟨Z3671,Z7347,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z268,Z4211,Z7583,Z268⟩,⟨Z1128,Z5379,Z1128,Z1128⟩,⟨Z1971,Z5864,Z1971,Z1971⟩,⟨(R u64 Z2886 64),(R Z6886 u80 80),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z491,(R Z4801 u76 76),(R Z7779 u99 99),Z491⟩,⟨Z1370,Z5505,Z1370,Z1370⟩,⟨Z2188,Z6256,Z2188,Z2188⟩,⟨(R u126 Z3209 126),(R Z6990 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z696,Z4942,Z696,Z696⟩,⟨Z1566,(R Z5620 u96 96),Z1566,Z1566⟩,⟨(R u126 Z2391 126),Z6572,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7202,Z3472,Z3472⟩⟩,⟨⟨(R u20 Z973 20),Z5205,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1823,Z5738,Z1823,Z1823⟩,⟨Z2668,(R Z6788 u80 80),Z2668,Z2668⟩,⟨Z3716,(R Z7428 u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R (R Z7481 u80 80) u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z995 20),(R Z5246 u96 96),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1855,Z5793,Z1855,Z1855⟩,⟨Z2719,Z6815,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z4579,(R Z7621 u116 116),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5423,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2054 u48 48),Z6008,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6911,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z554,(R Z4841 u76 76),(R (R Z7828 u99 99) u116 116),Z554⟩,⟨(R u20 Z1402 20),Z5558,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6356,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3322,Z7060,Z3322,Z3322⟩⟩,⟨⟨Z779,Z4978,Z779,Z779⟩,⟨(R Z1706 u99 99),(R Z5645 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2509 57),Z6688,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7271,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7512,(R u65 Z67 65)⟩,⟨(R Z1074 u69 69),(R (R Z5296 u48 48) u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1905,(R (R Z5820 u48 48) u112 112),Z1905,Z1905⟩,⟨(R u126 Z2809 126),Z6848,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4727,Z7693,(R u65 Z421 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5441 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z6933 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,(R (R (R Z4869 u48 48) u76 76) u112 112),Z609,Z609⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5585,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2282,(R Z6424 u99 99),Z2282,Z2282⟩,⟨Z3382,Z7086,Z3382,Z3382⟩⟩,⟨⟨Z859,Z5013,Z859,Z859⟩,⟨Z1743,(R (R Z5687 u48 48) u112 112),Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6733 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3635,(R Z7318 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3866,(R (R Z7550 u99 99) u116 116),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1112,(R Z5344 u96 96),Z1112,Z1112⟩,⟨Z1952,(R (R Z5846 u48 48) u112 112),Z1952,Z1952⟩,⟨Z2853,(R (R Z6867 u99 99) u116 116),Z2853,Z2853⟩⟩,⟨⟨Z464,(R Z4774 u76 76),(R (R Z7752 u99 99) u116 116),Z464⟩,⟨Z1338,Z5486,Z1338,Z1338⟩,⟨Z2163,Z6192,Z2163,Z2163⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6960,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z653,(R Z4896 u76 76),Z653,Z653⟩,⟨Z1499,(R Z5603 u96 96),Z1499,Z1499⟩,⟨Z2330,Z6500,Z2330,Z2330⟩,⟨Z3439,Z7146,Z3439,Z3439⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5040 u48 48) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1763,Z5706,Z1763,Z1763⟩,⟨Z2625,(R Z6762 u116 116),Z2625,Z2625⟩,⟨Z3679,(R (R Z7381 u99 99) u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z290,Z4243,Z7589,Z290⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5386,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z1975,Z5871,Z1975,Z1975⟩,⟨(R u64 Z2898 64),Z6890,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z514,(R Z4811 u76 76),(R Z7794 u116 116),Z514⟩,⟨Z1379,(R Z5510 u96 96),Z1379,Z1379⟩,⟨Z2196,Z6272,Z2196,Z2196⟩,⟨(R u64 Z3221 64),(R Z7007 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z702 u80 80),Z4950,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1592,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1592,Z1592⟩,⟨Z2401,Z6592,Z2401,Z2401⟩,⟨Z3509,(R Z7213 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u20 Z977 20),Z5216,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1827,Z5752,Z1827,Z1827⟩,⟨Z2672,Z6793,Z2672,Z2672⟩,⟨Z3725,(R Z7449 u80 80),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R Z7457 u80 80),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),Z5234,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1832,(R (R Z5768 u48 48) u112 112),Z1832,Z1832⟩,⟨Z2677,Z6800,Z2677,Z2677⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4427 u96 96),Z7594,(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5399 u48 48) u112 112),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u7 Z1990 7),Z5968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6895,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4825 u76 76),(R (R Z7801 u99 99) u116 116),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1391 u123 123),(R Z5515 u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2210,(R Z6300 u80 80),Z2210,Z2210⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7025 u116 116),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4955,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1615 64),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2423 u48 48),(R Z6624 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3527,Z7226,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,Z7491,(R u1 Z37 1)⟩,⟨(R Z1044 u23 23),Z5273,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z5798 u48 48) u112 112),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6830,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4639,(R Z7632 u116 116),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z5429,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6032,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u121 Z2958 121),Z6922,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z561,(R Z4850 u76 76),(R Z7844 u116 116),Z561⟩,⟨(R u20 Z1408 20),Z5565,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2250,Z6380,Z2250,Z2250⟩,⟨Z3341,(R Z7068 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1725,(R Z5650 u96 96),Z1725,Z1725⟩,⟨(R u121 Z2538 121),Z6715,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,(R Z7293 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R Z7520 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5304,Z1088,Z1088⟩,⟨(R Z1922 u69 69),Z5829,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2818 126),(R Z6856 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4739 u76 76),(R Z7713 u99 99),(R u65 Z430 65)⟩,⟨Z1316,(R (R Z5457 u48 48) u112 112),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z6114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),(R (R Z6939 u80 80) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z625,(R Z4882 u76 76),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5590 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6448,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3390,(R Z7105 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u20 Z879 20),Z5018,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1752,(R (R Z5692 u48 48) u112 112),Z1752,Z1752⟩,⟨Z2596,Z6743,Z2596,Z2596⟩,⟨Z3647,Z7332,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4019 u76 76),(R Z7564 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z5356 u48 48) u112 112),Z1119,Z1119⟩,⟨Z1960,(R (R Z5851 u48 48) u112 112),Z1960,Z1960⟩,⟨Z2862,Z6875,Z2862,Z2862⟩⟩,⟨⟨Z484,(R (R (R Z4792 u48 48) u76 76) u112 112),Z7763,Z484⟩,⟨Z1362,(R (R Z5491 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2175,Z6224,Z2175,Z2175⟩,⟨(R u126 Z3198 126),Z6973,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4921,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2344,Z6520,Z2344,Z2344⟩,⟨Z3454,(R Z7165 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z926 20),Z5052,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1790,Z5723,Z1790,Z1790⟩,⟨Z2652,(R Z6779 u80 80),Z2652,Z2652⟩,⟨Z3696,(R (R Z7409 u80 80) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R (R Z7461 u80 80) u99 99),(R u1 Z15 1)⟩,⟨(R u20 Z986 20),(R Z5238 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1836,(R (R Z5772 u48 48) u112 112),Z1836,Z1836⟩,⟨(R u20 Z2681 20),Z6807,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4455 u96 96),Z7602,(R u7 Z302 7)⟩,⟨(R u20 Z1195 20),Z5404,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1996 7),Z5984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6899 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),(R Z7813 u116 116),(R (R Z545 u67 67) u79 79)⟩,⟨Z1395,(R Z5519 u96 96),Z1395,Z1395⟩,⟨Z2219,(R Z6316 u80 80),Z2219,Z2219⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7036 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4964,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5637 u48 48) u96 96) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,(R Z6644 u99 99),Z2439,Z2439⟩,⟨Z3534,Z7247,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,Z7496,(R u1 Z42 1)⟩,⟨(R u87 Z1051 87),Z5284,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1871,Z5808,Z1871,Z1871⟩,⟨Z2767,Z6836,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4663 u48 48) u112 112),Z7649,(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5433 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z6048,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z6926,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z565,(R (R (R Z4861 u48 48) u76 76) u112 112),Z565,Z565⟩,⟨(R u20 Z1412 20),(R (R Z5569 u48 48) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2257,Z6400,Z2257,Z2257⟩,⟨Z3355,(R Z7074 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R Z4989 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,Z5660,Z1734,Z1734⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7298 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3841,Z7527,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),Z5310,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,(R (R Z5838 u48 48) u112 112),Z1928,Z1928⟩,⟨Z2827,Z6860,Z2827,Z2827⟩⟩,⟨⟨Z452,(R Z4746 u76 76),(R Z7730 u116 116),Z452⟩,⟨Z1322,Z5469,Z1322,Z1322⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨Z3071,(R (R Z6944 u80 80) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z644,(R (R (R Z4886 u48 48) u76 76) u112 112),Z644,Z644⟩,⟨Z1484,(R Z5594 u96 96),Z1484,Z1484⟩,⟨(R (R Z2318 u46 46) u61 61),Z6464,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3420,(R Z7126 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z899,(R (R Z5029 u48 48) u112 112),Z899,Z899⟩,⟨Z1756,Z5698,Z1756,Z1756⟩,⟨(R Z2610 u116 116),Z6751,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3654,Z7338,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4095 u48 48) u112 112),Z7579,Z262⟩,⟨Z1125,Z5369,Z1125,Z1125⟩,⟨Z1965,Z5858,Z1965,Z1965⟩,⟨Z2878,(R Z6883 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z488 u76 76),(R Z4798 u76 76),(R Z7768 u116 116),(R Z488 u76 76)⟩,⟨Z1366,Z5501,Z1366,Z1366⟩,⟨Z2185,Z6244,Z2185,Z2185⟩,⟨(R u126 Z3206 126),Z6981,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z686,(R (R Z4930 u48 48) u112 112),Z686,Z686⟩,⟨Z1554,(R Z5615 u96 96),Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z6536,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,(R Z7197 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5200,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1820,(R (R Z5735 u48 48) u112 112),Z1820,Z1820⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z6784 u80 80),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3712,(R Z7420 u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R (R Z7469 u80 80) u99 99),(R u65 Z22 65)⟩,⟨(R u20 Z990 20),(R Z5242 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1842,Z5781,Z1842,Z1842⟩,⟨(R u20 Z2685 20),(R Z6811 u99 99),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4539,(R Z7615 u99 99),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5414,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2043,Z5996,Z2043,Z2043⟩,⟨(R u57 Z2945 57),Z6905,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z551,(R (R Z4835 u76 76) u96 96),(R Z7823 u99 99),Z551⟩,⟨(R u20 Z1399 20),(R (R Z5535 u48 48) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2238 u123 123),(R Z6340 u80 80),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3317,Z7054,Z3317,Z3317⟩⟩,⟨⟨Z761,Z4971,Z761,Z761⟩,⟨(R u65 Z1695 65),(R Z5642 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6668 u116 116),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3568,Z7262,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,Z7502,(R u65 Z64 65)⟩,⟨Z1058,(R (R Z5292 u48 48) u112 112),Z1058,Z1058⟩,⟨Z1897,(R (R Z5817 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z6843,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4683,Z7674,(R u1 Z398 1)⟩,⟨Z1288,(R Z5437 u96 96),Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z6068,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6930 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z571,(R Z4866 u76 76),Z571,Z571⟩,⟨(R (R Z1442 u84 84) u96 96),Z5577,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2270,Z6412,Z2270,Z2270⟩,⟨Z3375,(R (R Z7080 u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5005 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1739,(R (R Z5680 u48 48) u112 112),Z1739,Z1739⟩,⟨Z2556,Z6726,Z2556,Z2556⟩,⟨Z3620,(R Z7303 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3861,Z7540,(R u20 Z161 20)⟩,⟨Z1108,(R (R Z5333 u48 48) u112 112),Z1108,Z1108⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5842 u48 48) u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2849 u23 23),(R Z6864 u99 99),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z461,(R Z4750 u76 76),(R Z7746 u116 116),Z461⟩,⟨Z1331,Z5479,Z1331,Z1331⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6176 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6953,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4891 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1496,(R Z5598 u96 96),Z1496,Z1496⟩,⟨Z2323,Z6484,Z2323,Z2323⟩,⟨Z3427,Z7141,Z3427,Z3427⟩⟩,⟨⟨Z910,(R (R Z5037 u48 48) u112 112),Z910,Z910⟩,⟨Z1760,Z5702,Z1760,Z1760⟩,⟨Z2619,(R Z6757 u99 99),Z2619,Z2619⟩,⟨Z3674,(R Z7351 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4227 u48 48) u112 112),Z7585,Z269⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5380,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z1972,Z5866,Z1972,Z1972⟩,⟨(R u64 Z2887 64),Z6887,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4802 u76 76),(R (R Z7780 u99 99) u116 116),(R Z492 u76 76)⟩,⟨Z1372,Z5507,Z1372,Z1372⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨(R (R u126 Z3210 126) u128 128),Z6997,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z699 u80 80),Z4944,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1577 u23 23),(R Z5622 u96 96),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u126 Z2393 126),(R Z6576 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,Z7203,Z3475,Z3475⟩⟩,⟨⟨(R u20 Z974 20),Z5206,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1824,Z5741,Z1824,Z1824⟩,⟨Z2669,(R Z6789 u80 80),Z2669,Z2669⟩,⟨Z3718,(R (R Z7442 u80 80) u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R (R Z7484 u80 80) u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z996 20),(R (R Z5251 u48 48) u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1857,Z5794,Z1857,Z1857⟩,⟨Z2735,(R Z6816 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4595 u48 48) u112 112),(R Z7625 u116 116),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),(R (R Z5424 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2055 u48 48),Z6012,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2950 121),Z6912,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z555,(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R Z7830 u99 99) u116 116),Z555⟩,⟨(R u20 Z1403 20),(R (R Z5559 u48 48) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2242,Z6362,Z2242,Z2242⟩,⟨Z3328,(R Z7061 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R Z780 u48 48),(R Z4979 u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1712,(R Z5646 u96 96),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z6704 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R (R Z7276 u99 99) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,Z7513,(R u65 Z68 65)⟩,⟨Z1076,(R (R Z5297 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1914,(R (R Z5821 u48 48) u112 112),Z1914,Z1914⟩,⟨(R u126 Z2812 126),(R Z6849 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4734 u76 76),(R Z7695 u116 116),(R u65 Z422 65)⟩,⟨(R Z1312 u58 58),(R Z5442 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z6934 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,(R Z4872 u76 76),Z615,Z615⟩,⟨Z1461,Z5586,Z1461,Z1461⟩,⟨(R Z2289 u112 112),Z6428,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3384,Z7092,Z3384,Z3384⟩⟩,⟨⟨Z864,(R (R Z5014 u48 48) u112 112),Z864,Z864⟩,⟨Z1744,(R (R Z5688 u48 48) u112 112),Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z6734,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3641,Z7320,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3868,Z7554,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1113,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1113,Z1113⟩,⟨Z1954,(R (R Z5847 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u87 Z2855 87),(R Z6868 u99 99),(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨Z472,(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z7753 u99 99),Z472⟩,⟨Z1339,Z5487,Z1339,Z1339⟩,⟨Z2164,Z6200,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6961,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z654,(R Z4897 u76 76),Z654,Z654⟩,⟨(R u126 Z1533 126),(R Z5604 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2332,Z6504,Z2332,Z2332⟩,⟨Z3441,Z7147,Z3441,Z3441⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5041 u48 48) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1764,(R (R Z5710 u48 48) u112 112),Z1764,Z1764⟩,⟨Z2632,(R Z6764 u80 80),Z2632,Z2632⟩,⟨Z3689,(R Z7390 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4287 u48 48) u112 112),(R Z7590 u99 99),Z291⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5390 u48 48) u112 112),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z1976,Z5872,Z1976,Z1976⟩,⟨Z2907,Z6891,Z2907,Z2907⟩⟩,⟨⟨Z515,(R Z4812 u76 76),(R Z7796 u116 116),Z515⟩,⟨Z1381,(R Z5511 u96 96),Z1381,Z1381⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨Z3231,(R Z7016 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z703,Z4951,Z703,Z703⟩,⟨(R u87 Z1594 87),(R Z5627 u96 96),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2412,(R Z6596 u116 116),Z2412,Z2412⟩,⟨Z3512,Z7216,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z978 20),Z5221,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1828,(R (R Z5754 u48 48) u112 112),Z1828,Z1828⟩,⟨(R u20 Z2673 20),Z6794,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3727,(R (R Z7451 u80 80) u116 116),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R Z7458 u80 80),(R u1 Z9 1)⟩,⟨(R u20 Z983 20),(R Z5235 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1833,(R (R Z5769 u48 48) u112 112),Z1833,Z1833⟩,⟨Z2678,Z6803,Z2678,Z2678⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4435 u96 96),(R Z7595 u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5400 u48 48) u112 112),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u7 Z1992 7),(R Z5972 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6896,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4826 u76 76) u96 96),Z7808,(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R Z1392 u123 123),(R Z5516 u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2212,(R Z6304 u80 80),Z2212,Z2212⟩,⟨(R Z3261 u128 128),Z7026,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1616 64),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2425 u48 48),Z6628,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3530,Z7227,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,Z7493,(R u1 Z38 1)⟩,⟨(R Z1046 u23 23),Z5277,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5799 u48 48) u112 112),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2757,Z6831,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4651 u48 48) u112 112),Z7637,(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z5430,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6040,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2959 121),Z6923,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z562,(R (R (R Z4852 u48 48) u76 76) u112 112),(R Z7846 u116 116),Z562⟩,⟨(R u20 Z1409 20),(R (R Z5566 u48 48) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2251,Z6382,Z2251,Z2251⟩,⟨Z3351,(R Z7069 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z823 1),(R Z4985 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5651 u96 96),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z6716 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,(R Z7294 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7521,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),Z5306,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5831,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2821,Z6857,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z431 65),(R Z4740 u76 76),(R (R Z7716 u99 99) u116 116),(R u65 Z431 65)⟩,⟨Z1317,Z5458,Z1317,Z1317⟩,⟨(R u121 Z2126 121),Z6120,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z6940 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,(R (R (R Z4883 u48 48) u76 76) u112 112),Z631,Z631⟩,⟨Z1476,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1476,Z1476⟩,⟨Z2295,Z6452,Z2295,Z2295⟩,⟨Z3412,Z7107,Z3412,Z3412⟩⟩,⟨⟨Z882,Z5019,Z882,Z882⟩,⟨Z1753,Z5693,Z1753,Z1753⟩,⟨Z2605,(R Z6746 u116 116),Z2605,Z2605⟩,⟨Z3649,Z7334,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4021 u48 48) u76 76) u112 112),(R Z7566 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,Z5359,Z1121,Z1121⟩,⟨Z1961,(R (R Z5852 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u87 Z2866 87),(R Z6876 u116 116),(R u87 Z2866 87),(R u87 Z2866 87)⟩⟩,⟨⟨Z485,(R Z4795 u76 76),(R Z7764 u116 116),Z485⟩,⟨Z1363,(R (R Z5492 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2177,Z6232,Z2177,Z2177⟩,⟨(R u126 Z3199 126),Z6976,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4924 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5611 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2345,Z6524,Z2345,Z2345⟩,⟨Z3455,(R Z7170 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R Z943 u23 23),Z5053,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1791,(R (R Z5725 u48 48) u112 112),Z1791,Z1791⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),(R Z6780 u80 80),(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3707,(R Z7412 u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R Z7462 u80 80),(R u1 Z16 1)⟩,⟨(R u20 Z987 20),(R Z5239 u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1837,(R (R Z5773 u48 48) u112 112),Z1837,Z1837⟩,⟨(R u20 Z2682 20),Z6808,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4459 u96 96),(R Z7603 u116 116),(R u7 Z306 7)⟩,⟨Z1197,Z5406,Z1197,Z1197⟩,⟨(R u7 Z1997 7),Z5988,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6900,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,(R (R Z4832 u76 76) u96 96),(R Z7815 u116 116),Z547⟩,⟨(R u20 Z1396 20),(R Z5520 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2222,(R (R Z6324 u80 80) u99 99),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7042,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4965,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5639 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z6648 u99 99) u116 116),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3563,Z7251,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,Z7498,(R u1 Z44 1)⟩,⟨(R u87 Z1053 87),(R (R Z5285 u48 48) u112 112),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1879,Z5809,Z1879,Z1879⟩,⟨Z2769,(R Z6837 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4667 u48 48) u112 112),(R Z7650 u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5434 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6052,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z6927,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z566,(R Z4862 u76 76),Z566,Z566⟩,⟨(R u20 Z1414 20),(R (R Z5570 u48 48) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2258,Z6404,Z2258,Z2258⟩,⟨Z3359,(R (R Z7075 u80 80) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R Z4990 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,(R (R Z5665 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6723,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7299 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3854,(R Z7529 u116 116),(R u20 Z157 20)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5311,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,(R (R Z5839 u48 48) u112 112),Z1931,Z1931⟩,⟨Z2830,(R Z6861 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z453,(R Z4747 u76 76),(R Z7732 u116 116),Z453⟩,⟨Z1325,Z5471,Z1325,Z1325⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨(R u64 Z3088 64),Z6946,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z4887 u48 48) u76 76) u112 112),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1485,(R Z5595 u96 96),Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6468 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,Z7133,Z3422,Z3422⟩⟩,⟨⟨Z907,Z5034,Z907,Z907⟩,⟨Z1757,Z5699,Z1757,Z1757⟩,⟨Z2611,Z6753,Z2611,Z2611⟩,⟨Z3661,Z7339,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z265,Z4111,(R Z7581 u99 99),Z265⟩,⟨Z1126,Z5374,Z1126,Z1126⟩,⟨Z1966,Z5860,Z1966,Z1966⟩,⟨Z2884,Z6884,Z2884,Z2884⟩⟩,⟨⟨(R Z489 u76 76),(R Z4799 u76 76),(R Z7769 u99 99),(R Z489 u76 76)⟩,⟨Z1368,Z5502,Z1368,Z1368⟩,⟨Z2186,Z6248,Z2186,Z2186⟩,⟨(R u126 Z3207 126),Z6982,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z687,Z4933,Z687,Z687⟩,⟨Z1557,(R Z5616 u96 96),Z1557,Z1557⟩,⟨(R u126 Z2382 126),(R Z6562 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3470,(R Z7198 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5201 u48 48) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1821,(R (R Z5736 u48 48) u112 112),Z1821,Z1821⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6785 u80 80),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3713,(R (R Z7421 u80 80) u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R (R (R Z7472 u80 80) u99 99) u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z992 20),(R Z5243 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1843,Z5788,Z1843,Z1843⟩,⟨(R u20 Z2686 20),Z6812,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z335 7),Z4543,(R (R Z7616 u99 99) u116 116),(R u7 Z335 7)⟩,⟨Z1235,Z5419,Z1235,Z1235⟩,⟨(R Z2052 u48 48),Z6000,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2946 57),Z6906,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z552,(R (R Z4836 u76 76) u96 96),(R Z7824 u99 99),Z552⟩,⟨Z1400,(R (R Z5544 u48 48) u112 112),Z1400,Z1400⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6348 u80 80),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3318,Z7055,Z3318,Z3318⟩⟩,⟨⟨Z770,(R (R Z4972 u48 48) u112 112),Z770,Z770⟩,⟨(R u65 Z1703 65),(R Z5643 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6672,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3569,Z7266,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3808,Z7506,(R u65 Z65 65)⟩,⟨(R u87 Z1064 87),(R (R Z5294 u48 48) u112 112),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1902,(R (R Z5818 u48 48) u112 112),Z1902,Z1902⟩,⟨(R u126 Z2806 126),Z6844,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4707,(R Z7676 u116 116),(R u65 Z415 65)⟩,⟨Z1302,(R Z5438 u96 96),Z1302,Z1302⟩,⟨(R u57 Z2102 57),(R Z6076 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6931,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z572,(R Z4867 u76 76),Z572,Z572⟩,⟨(R (R Z1443 u76 76) u96 96),Z5580,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2271,Z6416,Z2271,Z2271⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),Z5008,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,Z5682,Z1740,Z1740⟩,⟨Z2560,(R Z6729 u116 116),Z2560,Z2560⟩,⟨Z3632,(R (R Z7305 u80 80) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z163,Z3862,Z7543,Z163⟩,⟨Z1109,Z5336,Z1109,Z1109⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5844 u48 48) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2850 u23 23),(R Z6865 u99 99),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z462,(R Z4768 u76 76),(R Z7749 u99 99),Z462⟩,⟨Z1336,Z5480,Z1336,Z1336⟩,⟨(R (R Z2161 u46 46) u58 58),Z6184,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z6957 u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4892 u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1497,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1497,Z1497⟩,⟨Z2325,Z6492,Z2325,Z2325⟩,⟨Z3433,Z7142,Z3433,Z3433⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5038 u48 48) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1761,Z5704,Z1761,Z1761⟩,⟨Z2620,Z6759,Z2620,Z2620⟩,⟨Z3675,(R Z7360 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z270,Z4231,(R Z7586 u116 116),Z270⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5381,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z1973,Z5868,Z1973,Z1973⟩,⟨Z2888,Z6888,Z2888,Z2888⟩⟩,⟨⟨Z497,(R (R (R Z4806 u48 48) u76 76) u112 112),(R Z7781 u99 99),Z497⟩,⟨Z1373,Z5508,Z1373,Z1373⟩,⟨Z2191,Z6264,Z2191,Z2191⟩,⟨Z3211,(R Z6999 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4945 u48 48) u112 112),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1579 u23 23),(R Z5623 u96 96),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u126 Z2394 126),Z6580,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7204,Z3501,Z3501⟩⟩,⟨⟨(R u20 Z975 20),Z5213,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1825,Z5744,Z1825,Z1825⟩,⟨(R u20 Z2670 20),(R Z6790 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3719,(R Z7445 u80 80),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3782,(R (R Z7486 u80 80) u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1859,Z5795,Z1859,Z1859⟩,⟨(R (R Z2740 u54 54) u61 61),Z6817,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4603,(R Z7628 u116 116),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5425,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z6020,Z2068,Z2068⟩,⟨(R u121 Z2951 121),Z6918,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z556,(R Z4846 u76 76),(R Z7831 u99 99),Z556⟩,⟨Z1404,Z5561,Z1404,Z1404⟩,⟨Z2244,Z6368,Z2244,Z2244⟩,⟨Z3333,Z7063,Z3333,Z3333⟩⟩,⟨⟨(R Z782 u48 48),(R Z4980 u96 96),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1713,(R Z5647 u96 96),Z1713,Z1713⟩,⟨(R u57 Z2518 57),Z6708,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3577,Z7278,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,Z7514,(R u65 Z69 65)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5822 u48 48) u112 112),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z2813 126),Z6852,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4736 u76 76),Z7696,(R u65 Z424 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5447 u48 48) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6104,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z6936 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R (R (R Z4876 u48 48) u76 76) u112 112),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5587 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6432,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3385,(R Z7093 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z873,Z5015,Z873,Z873⟩,⟨Z1746,(R (R Z5689 u48 48) u112 112),Z1746,Z1746⟩,⟨(R Z2584 u58 58),Z6735,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3642,Z7322,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3875,(R Z7555 u116 116),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1114,(R Z5348 u96 96),Z1114,Z1114⟩,⟨Z1955,(R (R Z5848 u48 48) u112 112),Z1955,Z1955⟩,⟨Z2856,Z6869,Z2856,Z2856⟩⟩,⟨⟨Z473,(R Z4783 u76 76),Z7755,Z473⟩,⟨Z1340,(R (R Z5488 u48 48) u112 112),Z1340,Z1340⟩,⟨Z2166,Z6204,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6965,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z657,(R Z4899 u76 76),Z657,Z657⟩,⟨(R u126 Z1535 126),(R Z5606 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z6508 u99 99),Z2336,Z2336⟩,⟨Z3443,Z7149,Z3443,Z3443⟩⟩,⟨⟨Z915,Z5043,Z915,Z915⟩,⟨Z1773,Z5713,Z1773,Z1773⟩,⟨Z2634,(R Z6772 u99 99),Z2634,Z2634⟩,⟨Z3690,(R Z7398 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4343 u48 48) u112 112),Z7591,Z292⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5392,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u7 Z1981 7),Z5956,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2908,Z6892,Z2908,Z2908⟩⟩,⟨⟨Z517,(R (R Z4813 u76 76) u96 96),(R Z7798 u99 99),Z517⟩,⟨Z1384,(R Z5512 u96 96),Z1384,Z1384⟩,⟨Z2204,(R Z6288 u116 116),Z2204,Z2204⟩,⟨Z3257,(R (R Z7020 u99 99) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z704 u80 80),Z4952,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u87 Z1597 87),(R Z5630 u96 96),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2413,Z6600,Z2413,Z2413⟩,⟨Z3515,Z7217,Z3515,Z3515⟩⟩,⟨⟨(R u20 Z979 20),(R Z5222 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1829,Z5759,Z1829,Z1829⟩,⟨Z2674,Z6795,Z2674,Z2674⟩,⟨Z3732,(R Z7453 u80 80),Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32954 ok32954)
