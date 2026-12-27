import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s24092 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1008892086491807772) (lf 286725) (lf 286725)) (node (lf 103915460059301) (lf 1008922873220038740) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531272257522516036) (lf 7305739390291907379208) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375437)) (node (node (lf 112710479093893) (lf 864790089333997620) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 1130514566271811592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690018337) (lf 855760900920426508) (lf 53332690018337) (lf 53332690018337)) (lf 94568201642028)) (node (node (lf 100615582834835) (lf 8265096208204882935862) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356228145) (lf 138001997414432) (lf 35738356228145) (lf 35738356228145)) (node (lf 811091) (lf 891795194289324054) (lf 811091) (lf 811091)) (lf 112159515197516)) (node (node (lf 12013887651) (lf 954868680830386240) (lf 12013887651) (lf 12013887651)) (node (lf 12101460469257547055112) (lf 1103496271069052996) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3383707) (lf 891820483057057824) (lf 3383707) (lf 3383707)) (lf 105563317796928))) (node (node (node (lf 1597587) (lf 94566053527596) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 117656200872022) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 666609712812425228) (lf 52232641372183) (lf 52232641372183)) (lf 3277145)) (node (node (lf 1695919) (lf 918833288083767348) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 1103489670241091596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442819) (lf 6272586620770541846548) (lf 15772442819) (lf 15772442819)) (lf 810733704162213916)) (node (node (lf 101165338640520) (lf 100064014827574) (lf 101165338640520) (lf 101165338640520)) (node (lf 5033730115) (lf 1103496268921569316) (lf 5033730115) (lf 5033730115)) (node (lf 1859763) (lf 936831191771381782) (lf 1859763) (lf 1859763)) (lf 123154631426144)) (node (node (lf 161635054706722) (lf 105561572966464) (lf 161635054706722) (lf 161635054706722)) (node (lf 1495239061920104516) (lf 134704133767248) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3490077) (lf 7231979450987862016036) (lf 3490077) (lf 3490077)) (lf 116558434074708))) (node (node (node (lf 10000375941) (lf 954857685714108460) (lf 10000375941) (lf 10000375941)) (node (lf 12953460911) (lf 1053965466160939104) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769431) (lf 6493947545257412608012) (lf 66526963769431) (lf 66526963769431)) (lf 3408231)) (node (node (lf 14161191059) (lf 98964503052340) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1130500273559961622) (lf 12953526455) (lf 12953526455)) (node (lf 1630361895557480490) (lf 81369766297620) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 954862086377865268)) (node (node (lf 1279039888305635340) (lf 1053954470104891450) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042054213) (lf 1130504672948715562) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121147449) (lf 6789149501329412243482) (lf 8121147449) (lf 8121147449)) (lf 85772108103708)) (node (node (lf 12416491657) (lf 123153758814280) (lf 12416491657) (lf 12416491657)) (node (lf 14027448519) (lf 6051207670890045292552) (lf 14027448519) (lf 14027448519)) (node (lf 3211569) (lf 828759094365454384) (lf 3211569) (lf 3211569)) (lf 10201530470))) (node (node (node (lf 10268778629) (lf 94566456541228) (lf 10268778629) (lf 10268778629)) (node (lf 12282388643) (lf 1130485978969063432) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 7453223273088327909388) (lf 15101304989) (lf 15101304989)) (lf 3539315)) (node (node (lf 99516339658901) (lf 864791190053584950) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058205) (lf 1130507970409906202) (lf 12685058205) (lf 12685058205)) (node (lf 201219084509290) (lf 7305793440084505690132) (lf 201219084509290) (lf 201219084509290)) (lf 918839886428602432)) (node (node (lf 778263) (lf 128650914381882) (lf 778263) (lf 778263)) (node (lf 963883583311200390) (lf 1130507972423172152) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523604031) (lf 882790195266093082) (lf 8523604031) (lf 8523604031)) (lf 98966248030260)) (node (node (lf 129204361715875) (lf 1008918474770874444) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101206673) (lf 882780298318970888) (lf 15101206673) (lf 15101206673)) (node (lf 3473723) (lf 8781532989073698357310) (lf 3473723) (lf 3473723)) (lf 864776894657544220)))) (node (node (node (node (lf 1106053) (lf 85769960865820) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1053958869091172436) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 7305766411889671651336) (lf 117112149942421) (lf 117112149942421)) (lf 3539277)) (node (node (lf 7526974222789667537028) (lf 864790090541957172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638441930775) (lf 1103503963624030216) (lf 34638441930775) (lf 34638441930775)) (node (lf 123710025212113) (lf 8781532961585907662860) (lf 123710025212113) (lf 123710025212113)) (lf 10201686074)) (node (node (lf 819738705199775878) (lf 963870383869182006) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362543153) (lf 138003608223776) (lf 4362543153) (lf 4362543153)) (node (lf 2023669) (lf 738672808166719510) (lf 2023669) (lf 2023669)) (lf 116557293224020)) (node (node (lf 55528894341157) (lf 963875881427320896) (lf 55528894341157) (lf 55528894341157)) (node (lf 1486237360156401730) (lf 1103512763743715396) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 3260681) (lf 108857557303328) (lf 3260681) (lf 3260681)) (lf 123155503644744))) (node (node (node (lf 1409359877) (lf 7896071249239915102252) (lf 1409359877) (lf 1409359877)) (node (lf 16040583343) (lf 8053882970) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 7010429357724455305228) (lf 122609976533143) (lf 122609976533143)) (lf 3473755)) (node (node (lf 14026940557) (lf 954862083894837300) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 1103466581033435156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195719848542244) (lf 7231817312605183361044) (lf 195719848542244) (lf 195719848542244)) (lf 954848892238331932)) (node (node (lf 50031738724379) (lf 105559961894970) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 1130496976098770982) (lf 14161584323) (lf 14161584323)) (node (lf 2007221) (lf 765696601867157530) (lf 2007221) (lf 2007221)) (lf 9329164388)) (node (node (lf 819750800901554310) (lf 1008922871206674504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301387) (lf 6051162634893771505672) (lf 121510062301387) (lf 121510062301387)) (node (lf 3244321) (lf 999889283538681892) (lf 3244321) (lf 3244321)) (lf 117657945538646))) (node (node (node (lf 13221666949) (lf 963864886311043116) (lf 13221666949) (lf 13221666949)) (node (lf 11879686289) (lf 8456552548) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865737) (lf 7305604284502109274124) (lf 66526426865737) (lf 66526426865737)) (lf 3441003)) (node (node (lf 14161240211) (lf 864791188308705334) (lf 14161240211) (lf 14161240211)) (node (lf 106115288703129) (lf 1130514567211335702) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224444023324234498218) (lf 6272640663966070390804) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 864791193341919286)) (node (node (lf 990895282651873428) (lf 116556286296122) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 116561924366530) (lf 1130514568553513002) (lf 116561924366530) (lf 116561924366530)) (node (lf 2056429) (lf 765696604954247194) (lf 2056429) (lf 2056429)) (lf 94568201125932)) (node (node (lf 1450121) (lf 8456552520) (lf 1450121) (lf 1450121)) (node (lf 14966972619) (lf 7305586267904576503816) (lf 14966972619) (lf 14966972619)) (node (lf 3391797) (lf 855785090176237624) (lf 3391797) (lf 3391797)) (lf 10201579640))) (node (node (node (lf 1269899) (lf 7527091336166825705524) (lf 1269899) (lf 1269899)) (node (lf 31339638579237) (lf 1103472077786349576) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826911) (lf 6789167508031340363788) (lf 1826911) (lf 1826911)) (lf 3449251)) (node (node (lf 117110136316053) (lf 8633941017687197483062) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356244535) (lf 1130514567479771162) (lf 35738356244535) (lf 35738356244535)) (node (lf 1958125) (lf 7674737328758622568468) (lf 1958125) (lf 1958125)) (lf 105562445217856)) (node (node (lf 53330676293661) (lf 954868679756546112) (lf 53330676293661) (lf 53330676293661)) (node (lf 963883583311200390) (lf 1103496270263746616) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1040449) (lf 90165859352608) (lf 1040449) (lf 1040449)) (lf 963870386016665654)) (node (node (lf 1053936882281627786) (lf 112158239932492) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107603027) (lf 6125057697579801018376) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 999903577189843006) (lf 3547567) (lf 3547567)) (lf 864776897073512476)))) (node (node (node (node (lf 1597573) (lf 85770363666460) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 117656200626262) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098995421161226388) (lf 7674728314962298044424) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3424597)) (node (node (lf 1187979) (lf 864790092555223092) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 1130488178260787212) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101313232) (lf 5682272796012252938260) (lf 15101313232) (lf 15101313232)) (lf 117657945825366)) (node (node (lf 963870385950048390) (lf 1008906380545622070) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557171377) (lf 1130496975964553252) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007219) (lf 7305703369191469744150) (lf 2007219) (lf 2007219)) (lf 1008923973335646294)) (node (node (lf 12148056227) (lf 1008911877701107776) (lf 12148056227) (lf 12148056227)) (node (lf 129206509461699) (lf 134703462678598) (lf 129206509461699) (lf 129206509461699)) (node (lf 3195149) (lf 6789167521225479897124) (lf 3195149) (lf 3195149)) (lf 954875281389813836))) (node (node (node (lf 2483134469) (lf 954857684640268332) (lf 2483134469) (lf 2483134469)) (node (lf 167130062790700) (lf 8456552538) (lf 167130062790700) (lf 167130062790700)) (node (lf 1108007568553951382) (lf 5682272791614206427148) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3514795)) (node (node (lf 936845489248239752) (lf 963869284760207412) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 66524279136309) (lf 1103489670777962516) (lf 66524279136309) (lf 66524279136309)) (node (lf 13208400242012121219142) (lf 8781343814799604269076) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85771236130844)) (node (node (lf 85772310036618) (lf 112155286896698) (lf 85772310036618) (lf 85772310036618)) (node (lf 15235342531) (lf 1103489671985922086) (lf 15235342531) (lf 15235342531)) (node (lf 8121147447) (lf 882790193923620890) (lf 8121147447) (lf 8121147447)) (lf 128652189614186)) (node (node (lf 1368229) (lf 1008923970718318664) (lf 1368229) (lf 1368229)) (node (lf 114912724033677) (lf 5534689829625983565832) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211559) (lf 7305703380186586021930) (lf 3211559) (lf 3211559)) (lf 123155503644762))) (node (node (node (lf 1368199) (lf 94566456442924) (lf 1368199) (lf 1368199)) (node (lf 12953460881) (lf 128651317035110) (lf 12953460881) (lf 12953460881)) (node (lf 12691900407449987481672) (lf 828739301008474124) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3285391)) (node (node (lf 46732801122309) (lf 100062269489206) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 1130534358420930582) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906726093) (lf 8781397857995132813332) (lf 15906726093) (lf 15906726093)) (lf 100064887242806)) (node (node (lf 270363) (lf 8456454202) (lf 270363) (lf 270363)) (node (lf 954875284410613892) (lf 1103483075587145776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007261) (lf 7010591495007622332442) (lf 2007261) (lf 2007261)) (lf 94568201568300)) (node (node (lf 32438613270563) (lf 8265096220299510841420) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040845519) (lf 6272586614173472079880) (lf 16040845519) (lf 16040845519)) (node (lf 3522869) (lf 891813887195267128) (lf 3522869) (lf 3522869)) (lf 774704906270769180))) (node (node (node (lf 42334217805837) (lf 8264961099116549947444) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 1103478674856214536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 7231916387398939181068) (lf 69825364451415) (lf 69825364451415)) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 1008906378532159542) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 69823216705591) (lf 1130534358689366042) (lf 69823216705591) (lf 69823216705591)) (node (lf 1941713) (lf 999880487445659668) (lf 1941713) (lf 1941713)) (lf 105562445430848)) (node (node (lf 2885984291) (lf 105561169920064) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1130512370872401982) (lf 48933703852103) (lf 48933703852103)) (node (lf 3162371) (lf 93464394285088) (lf 3162371) (lf 3162371)) (lf 105563317338170)) (node (node (lf 26941055131661) (lf 8265105231896812109908) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 7453223270889304653832) (lf 14295916739) (lf 14295916739)) (node (lf 3293511) (lf 936856480538820676) (lf 3293511) (lf 3293511)) (lf 85769960620060)))) (node (node (node (node (lf 1204363) (lf 819749698234925100) (lf 1204363) (lf 1204363)) (node (lf 11879702695) (lf 117655798054998) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 936823495189987336) (lf 52232775721031) (lf 52232775721031)) (lf 3359063)) (node (node (lf 1433739) (lf 1008905279020531764) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 1130494775330652172) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 7453160227091591118868) (lf 7181475939) (lf 7181475939)) (lf 10201686116)) (node (node (lf 828746454143238280) (lf 100063612026934) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624272048) (lf 1130511269615927332) (lf 106115624272048) (lf 106115624272048)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603)) (lf 9329164378)) (node (node (lf 99517413499013) (lf 105561170165824) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053955576127045770) (lf 134703731114058) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 3227925) (lf 7305703376888051138596) (lf 3227925) (lf 3227925)) (lf 963886878691082324))) (node (node (node (lf 9463472261) (lf 7822338316140471222316) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 123153356193888) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 675616915825278988) (lf 53332287348821) (lf 53332287348821)) (lf 3457381)) (node (node (lf 1812127763) (lf 1008905281033994292) (lf 1812127763) (lf 1812127763)) (node (lf 1405189058732695604) (lf 137998775877654) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 61030076604459) (lf 855765297221861396) (lf 61030076604459) (lf 61030076604459)) (lf 94567329103916)) (node (node (lf 18143888236557) (lf 8053653562) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734143692867) (lf 134701315194918) (lf 46734143692867) (lf 46734143692867)) (node (lf 7986798679) (lf 6493992588950267789338) (lf 7986798679) (lf 7986798679)) (lf 810733705034629148)) (node (node (lf 1368201) (lf 8053801032) (lf 1368201) (lf 1368201)) (node (lf 8707854109071898132620) (lf 7674512142180183867400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3195179) (lf 7231979454286396899370) (lf 3195179) (lf 3195179)) (lf 123155503890528))) (node (node (node (lf 145140366778372) (lf 94566053871660) (lf 145140366778372) (lf 145140366778372)) (node (lf 3959873587) (lf 1130480481410842632) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 76971719786508) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391859)) (node (node (lf 117108257235091) (lf 100064014319670) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559221) (lf 1130494776270176282) (lf 12953559221) (lf 12953559221)) (node (lf 15906480301) (lf 7453277320681902964756) (lf 15906480301) (lf 15906480301)) (lf 123154631229498)) (node (node (lf 221207) (lf 8456536122) (lf 221207) (lf 221207)) (node (lf 1468220762355195970) (lf 134701986283568) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810621) (lf 828746999737548826) (lf 1810621) (lf 1810621)) (lf 98966247637044)) (node (node (lf 1342130966965354539) (lf 963882478899740748) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14027448525) (lf 7305604282303086018568) (lf 14027448525) (lf 14027448525)) (node (lf 3277113) (lf 7305793463174249873470) (lf 3277113) (lf 3277113)) (lf 7084369465202851627036))) (node (node (node (lf 112709673787525) (lf 819754096684089396) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915996881045) (lf 1130507969201946632) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034212558) (lf 7010591487311040937996) (lf 15034212558) (lf 15034212558)) (lf 3408255)) (node (node (lf 7822230220957683957892) (lf 8265060179407863906358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12886466734) (lf 138000118136864) (lf 12886466734) (lf 12886466734)) (node (lf 130857723101360) (lf 7010456384819777716246) (lf 130857723101360) (lf 130857723101360)) (lf 9329115208)) (node (node (lf 15235063971) (lf 918839885153534016) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1130525565012131902) (lf 44535120437257) (lf 44535120437257)) (node (lf 3252619) (lf 891813885987192864) (lf 3252619) (lf 3252619)) (lf 105563317403712)) (node (node (lf 1351104630041640972) (lf 116556286345300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 963886882651390098) (lf 6494019600652427411464) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3162443) (lf 999907975236354118) (lf 3162443) (lf 3162443)) (lf 954848891365916700))))) (node (node (node (node (node (lf 548869) (lf 1008892086894460956) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 116556286427220) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 7674674271766769500168) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3440973)) (node (node (lf 112711552835717) (lf 7527136372163099492404) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 1103496267042521096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332689952801) (lf 7305793435686459179020) (lf 53332689952801) (lf 53332689952801)) (lf 94568201674796)) (node (node (lf 118207768879251) (lf 954863183406465078) (lf 118207768879251) (lf 118207768879251)) (node (lf 35738356228129) (lf 138002265882656) (lf 35738356228129) (lf 35738356228129)) (node (lf 811059) (lf 82469277925398) (lf 811059) (lf 811059)) (lf 963886877550231636)) (node (node (lf 15235113123) (lf 954868682172563520) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 134703328460868) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 3178761) (lf 936856480001851424) (lf 3178761) (lf 3178761)) (lf 105563317846080))) (node (node (node (lf 1597603) (lf 94566456180780) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 123152013983834) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 6051198665889813790732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293529)) (node (node (lf 927837190414745734) (lf 918833288486420532) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 9076653869361651925158) (lf 1130512367516958732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772442787) (lf 6493947549655459119124) (lf 15772442787) (lf 15772442787)) (lf 819740903416971292)) (node (node (lf 101165338624136) (lf 954868679756480570) (lf 101165338624136) (lf 101165338624136)) (node (lf 5033746499) (lf 134701180977188) (lf 5033746499) (lf 5033746499)) (node (lf 1728691) (lf 999881586957287446) (lf 1728691) (lf 1728691)) (lf 123154363039840)) (node (node (lf 161635054829607) (lf 112158239719496) (lf 161635054829607) (lf 161635054829607)) (node (lf 1495237412451287052) (lf 1130534362313244752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3522845) (lf 855774095059959844) (lf 3522845) (lf 3522845)) (lf 116558434123860))) (node (node (node (lf 11074117765) (lf 954857685848326188) (lf 11074117765) (lf 11074117765)) (node (lf 12953460909) (lf 1053965466563592288) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 6789095450437302304780) (lf 66526426882121) (lf 66526426882121)) (lf 3457383)) (node (node (lf 10403111059) (lf 1053941276905127988) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719513) (lf 1103483073842315286) (lf 106115288719513) (lf 106115288719513)) (node (lf 131407411962059) (lf 1071938082556870676) (lf 131407411962059) (lf 131407411962059)) (lf 1008905281906409524)) (node (node (lf 1279038238836817932) (lf 112158239719482) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 1130507971483648042) (lf 55531042086981) (lf 55531042086981)) (node (lf 8120901689) (lf 747682206444732442) (lf 8120901689) (lf 8120901689)) (lf 85772108333084)) (node (node (lf 1515685) (lf 8053882952) (lf 1515685) (lf 1515685)) (node (lf 14966989007) (lf 6493929528659879837704) (lf 14966989007) (lf 14966989007)) (node (lf 3244337) (lf 7231979457584931782704) (lf 3244337) (lf 3244337)) (lf 10201579622))) (node (node (node (lf 10268844169) (lf 1053936878858616876) (lf 10268844169) (lf 10268844169)) (node (lf 12282388627) (lf 1130488177992351752) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 7674584201973245181964) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 117108525703317) (lf 8265006136212335362102) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992669) (lf 1103489671180615706) (lf 12684992669) (lf 12684992669)) (node (lf 16040943823) (lf 7453367392674450538516) (lf 16040943823) (lf 16040943823)) (lf 954868683447631936)) (node (node (lf 778303) (lf 128651317035066) (lf 778303) (lf 778303)) (node (lf 113263053914246) (lf 1103489673193881656) (lf 113263053914246) (lf 113263053914246)) (node (lf 14093884494345342271550) (lf 891797394520850458) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 98966248079412)) (node (node (lf 783720904639398026) (lf 1008918475173527628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322190992) (lf 891787497707929608) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3506491) (lf 7674737351848366751806) (lf 3506491) (lf 3506491)) (lf 1053928081825677340)))) (node (node (node (node (lf 1138821) (lf 85770363519004) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 116556689244244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 7674701293364533772296) (lf 121510330671253) (lf 121510330671253)) (lf 3178833)) (node (node (lf 7527046280383705464964) (lf 8265006135112823734324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772698647) (lf 1130525561388253192) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709958095056) (lf 891789697939456012) (lf 123709958095056) (lf 123709958095056)) (lf 105563317952576)) (node (node (lf 963853893275631750) (lf 100063611928630) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115691421881) (lf 138004682096672) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056437) (lf 6789149499130388987926) (lf 2056437) (lf 2056437)) (lf 116557561659476)) (node (node (lf 10773132750418740527108) (lf 963875881829974080) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1486246156249423938) (lf 1130514570432561222) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 3293449) (lf 111056580591648) (lf 3293449) (lf 3293449)) (lf 10201366600))) (node (node (node (lf 2483101701) (lf 8633941012189639344172) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 8456536154) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068439) (lf 7231790286609372577804) (lf 135804653068439) (lf 135804653068439)) (lf 3490139)) (node (node (lf 11879456905) (lf 954862085102796852) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 1130488178797658132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 7305604288900155785236) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85771235835932)) (node (node (lf 6107389979) (lf 1053947873035026490) (lf 6107389979) (lf 6107389979)) (node (lf 15235326147) (lf 1103483074916057126) (lf 15235326147) (lf 15235326147)) (node (lf 8523817079) (lf 792718200034033690) (lf 8523817079) (lf 8523817079)) (lf 9329115238)) (node (node (lf 11879637157) (lf 116554944118856) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 6272523563778688778248) (lf 114912724082829) (lf 114912724082829)) (node (lf 3178789) (lf 828753596807315494) (lf 3178789) (lf 3178789)) (lf 117657945555030))) (node (node (node (lf 13221798021) (lf 963864886713696300) (lf 13221798021) (lf 13221798021)) (node (lf 12953460881) (lf 128651317035108) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769417) (lf 693631314334793740) (lf 66526963769417) (lf 66526963769417)) (lf 3457387)) (node (node (lf 1220629) (lf 918834384642457654) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1130517865746268182) (lf 12416622745) (lf 12416622745)) (node (lf 9224444023324234301610) (lf 6494001592850987663380) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 954863185889493046)) (node (node (lf 990895282651873420) (lf 116556688949306) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954875284410613892) (lf 1130517867088445482) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056413) (lf 8191120065332397817882) (lf 2056413) (lf 2056413)) (lf 954857689203769388)) (node (node (lf 1515657) (lf 128650914381896) (lf 1515657) (lf 1515657)) (node (lf 16040714443) (lf 7674521149379438624776) (lf 16040714443) (lf 16040714443)) (node (lf 3424565) (lf 7305793459875714990136) (lf 3424565) (lf 3424565)) (lf 774704902646890524))) (node (node (node (lf 1400971) (lf 7822239241346715402292) (lf 1400971) (lf 1400971)) (node (lf 31339638464533) (lf 1130493675550572552) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690034775) (lf 7305676342096147333132) (lf 53332690034775) (lf 53332690034775)) (lf 3473785)) (node (node (lf 117108525670533) (lf 864791192066850870) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 1130517866014703642) (lf 69823350956091) (lf 69823350956091)) (node (lf 1958097) (lf 891794095985967124) (lf 1958097) (lf 1958097)) (lf 105562176946240)) (node (node (lf 1297089473536073756) (lf 963875879145504832) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 44535120453701) (lf 134702523154488) (lf 44535120453701) (lf 44535120453701)) (node (lf 991329) (lf 828753594659684384) (lf 991329) (lf 991329)) (lf 100065759494198)) (node (node (lf 1053937981793255562) (lf 112158642585676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107619411) (lf 6272631650169745866760) (lf 6107619411) (lf 6107619411)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439)) (lf 864776898415689756)))) (node (node (node (node (lf 1204359) (lf 810742498980167724) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1008923970986836054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 882780299661443080) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473749)) (node (node (lf 1187975) (lf 864790092957876276) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 134699569905676) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101296848) (lf 675621310113693716) (lf 15101296848) (lf 15101296848)) (lf 10201653338)) (node (node (lf 84122774184073) (lf 100063612010550) (lf 84122774184073) (lf 84122774184073)) (node (lf 869299194305118384) (lf 1103478676735262756) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2056439) (lf 792716003695263766) (lf 2056439) (lf 2056439)) (lf 117656804851798)) (node (node (lf 12148121765) (lf 1008911878103760960) (lf 12148121765) (lf 12148121765)) (node (lf 927853687049044106) (lf 1103503967784779846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3244301) (lf 7305676355290286866468) (lf 3244301) (lf 3244301)) (lf 112160387399756))) (node (node (node (lf 4630618117) (lf 1008900880974020652) (lf 4630618117) (lf 4630618117)) (node (lf 20401496108) (lf 128650914381914) (lf 20401496108) (lf 20401496108)) (node (lf 1108003719927611542) (lf 6051207673089068548108) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375461)) (node (node (lf 1204243) (lf 98964100300852) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1103490770289606676) (lf 66524816023607) (lf 66524816023607)) (node (lf 13208400242012121219110) (lf 738671705165398036) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 94567328956460)) (node (node (lf 10403070090) (lf 6040387642) (lf 10403070090) (lf 10403070090)) (node (lf 14161633475) (lf 1130511269750145062) (lf 14161633475) (lf 14161633475)) (node (lf 8523800679) (lf 891797393312579610) (lf 8523800679) (lf 8523800679)) (lf 9060728952)) (node (node (lf 11879637129) (lf 117654455763016) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301325) (lf 5682263782215928414216) (lf 121510062301325) (lf 121510062301325)) (node (lf 3227943) (lf 792726998811541546) (lf 3227943) (lf 3227943)) (lf 10201530458))) (node (node (node (lf 1630343) (lf 1008900881376870444) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 8456700006) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 855760899175350284) (lf 52232909840411) (lf 52232909840411)) (lf 3309935)) (node (node (lf 10182836931262867980292) (lf 100062403706934) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629418) (lf 134700509429786) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15906726061) (lf 7231889370199221420052) (lf 15906726061) (lf 15906726061)) (lf 100064887291958)) (node (node (lf 270359) (lf 123153356161082) (lf 270359) (lf 270359)) (node (lf 116561924366468) (lf 1130507971886301232) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007229) (lf 7231952423892539605018) (lf 2007229) (lf 2007229)) (lf 819754098428919860)) (node (node (lf 58827831877675) (lf 954875279242330188) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 6493947543058389352456) (lf 1712209) (lf 1712209)) (node (lf 3359031) (lf 8191246182614638837816) (lf 3359031) (lf 3359031)) (lf 7896017197248293535772))) (node (node (node (lf 1206988891270258692) (lf 819754095073476660) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1387139475112755220) (lf 1130500272620437512) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123710025162959) (lf 7305703363693911605260) (lf 123710025162959) (lf 123710025162959)) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 100063611781174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115691372719) (lf 134701180551200) (lf 106115691372719) (lf 106115691372719)) (node (lf 1941681) (lf 693636808134836246) (lf 1941681) (lf 1941681)) (lf 117656804573256)) (node (node (lf 2886000675) (lf 105561572573248) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 1130514569895690302) (lf 44535120453641) (lf 44535120453641)) (node (lf 3187075) (lf 891809487940616224) (lf 3187075) (lf 3187075)) (lf 116558433779770)) (node (node (lf 24741897609229) (lf 963886875201421396) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 738665111585325064) (lf 14295916691) (lf 14295916691)) (node (lf 3342663) (lf 999906875724726340) (lf 3342663) (lf 3342663)) (lf 85770363273244)))) (node (node (node (node (lf 1335435) (lf 819749698637578284) (lf 1335435) (lf 1335435)) (node (lf 12819243183) (lf 117656200708182) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 8191291192222633558024) (lf 52232775720983) (lf 52232775720983)) (lf 3408215)) (node (node (lf 1695883) (lf 98964100153396) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 1130496974353940492) (lf 105015642742935) (lf 105015642742935)) (node (lf 6778806339) (lf 8781325800401094754324) (lf 6778806339) (lf 6778806339)) (lf 10201653350)) (node (node (lf 84122707067016) (lf 100064014680118) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115490054320) (lf 1103490771363348516) (lf 106115490054320) (lf 106115490054320)) (node (lf 2056403) (lf 882787996242837526) (lf 2056403) (lf 2056403)) (lf 123154362826848)) (node (node (lf 810742502000967812) (lf 105561572819008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 138002265997386) (lf 1679437) (lf 1679437)) (node (lf 3375389) (lf 7674638258362913259556) (lf 3375389) (lf 3375389)) (lf 116558433828948))) (node (node (node (lf 10000343173) (lf 918828890037256236) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 123153758847072) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 6051225687487578062860) (lf 48934106603593) (lf 48934106603593)) (lf 3506533)) (node (node (lf 10134659219) (lf 98964100382772) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 1130493676490096662) (lf 106115288719541) (lf 106115288719541)) (node (lf 58830516477995) (lf 882786895388737556) (lf 58830516477995) (lf 58830516477995)) (lf 94567329153068)) (node (node (lf 15944730714125) (lf 8456306746) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021443) (lf 137999850078246) (lf 55531042021443) (lf 55531042021443)) (node (lf 7986798647) (lf 6789140494130157486106) (lf 7986798647) (lf 7986798647)) (lf 819740904289386524)) (node (node (lf 12416589989) (lf 8456454216) (lf 12416589989) (lf 12416589989)) (node (lf 8707854107422429315212) (lf 666607517547266056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3457325) (lf 855777393594843178) (lf 3457325) (lf 3457325)) (lf 10201530468))) (node (node (node (lf 145140366778372) (lf 94566456524844) (lf 145140366778372) (lf 145140366778372)) (node (lf 12282405043) (lf 1103463281693196296) (lf 12282405043) (lf 12282405043)) (node (lf 1558295504352788506) (lf 6789140486433576091660) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424627)) (node (node (lf 117108525670547) (lf 7527136373262611120182) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 1130496975293464602) (lf 12953559213) (lf 12953559213)) (node (lf 1957999) (lf 7231952420594004721684) (lf 1957999) (lf 1957999)) (lf 128652189450298)) (node (node (lf 516123) (lf 128649974825018) (lf 516123) (lf 516123)) (node (lf 1468229558448218178) (lf 1103503966308384816) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1126034063100707004) (lf 7231979445490303877146) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 963869286505037876)) (node (node (lf 1342130966965346338) (lf 112158239834188) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15101206735) (lf 7453178234893030866952) (lf 15101206735) (lf 15101206735)) (node (lf 3359035) (lf 7453367415764194721854) (lf 3359035) (lf 3359035)) (lf 7527091322972686172188))) (node (node (node (lf 95118293082253) (lf 864790088797077556) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759972) (lf 1103489669972656136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123160269340878) (lf 828739303156154380) (lf 123160269340878) (lf 123160269340878)) (lf 3473791)) (node (node (lf 7822230220957885309060) (lf 918834386387435574) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105565935550638) (lf 138000520839200) (lf 105565935550638) (lf 105565935550638)) (node (lf 974947) (lf 7305604289999667413014) (lf 974947) (lf 974947)) (lf 9060728904)) (node (node (lf 11476983971) (lf 918839885556187200) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 1103490773510832196) (lf 48933166948361) (lf 48933166948361)) (node (lf 3293443) (lf 101160975794208) (lf 3293443) (lf 3293443)) (lf 954868684320047168)) (node (node (lf 1351106279510409228) (lf 116556688998484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1744981) (lf 7305703361494888349704) (lf 1744981) (lf 1744981)) (node (lf 3195211) (lf 999913472794493008) (lf 3195211) (lf 3195211)) (lf 963856090218020892))))) (node (node (node (node (node (lf 548899) (lf 85769960849436) (lf 548899) (lf 548899)) (node (lf 103915460059277) (lf 116556689080404) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531270608053633044) (lf 828737104132898824) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457357)) (node (node (lf 112711552966797) (lf 7822284277342989189172) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 134699301928968) (lf 1499191) (lf 1499191)) (node (lf 53332287299617) (lf 7453367388276404027404) (lf 53332287299617) (lf 53332287299617)) (lf 98966248185908)) (node (node (lf 118209782161559) (lf 954863184614424630) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356162593) (lf 138002668584992) (lf 35738356162593) (lf 35738356162593)) (node (lf 679987) (lf 6272631657866327261206) (lf 679987) (lf 679987)) (lf 1008922873824018516)) (node (node (lf 8338730055520019054755) (lf 954868682575216704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 138001863344196) (lf 1663051) (lf 1663051)) (node (lf 3211529) (lf 107758045659168) (lf 3211529) (lf 3211529)) (lf 116558433779784))) (node (node (node (lf 7158066364012550996100) (lf 7527136367765052981292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 123153356161114) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038389123694614) (lf 6124985642184786214924) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3359067)) (node (node (lf 9731940489) (lf 7896161325630509187124) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 134699570364428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128658095751330) (lf 6789095454835348815892) (lf 128658095751330) (lf 128658095751330)) (lf 85771235573788)) (node (node (lf 1269787) (lf 1008911876090232890) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1103503965503078436) (lf 13356277955) (lf 13356277955)) (node (lf 9224480056518695862450) (lf 738675003700281370) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123154631475296)) (node (node (lf 12282290339) (lf 112158642372680) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920055308) (lf 134705073340504) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3178785) (lf 891802892078989348) (lf 3178785) (lf 3178785)) (lf 117657945456726))) (node (node (node (lf 13221601413) (lf 954857687056285740) (lf 13221601413) (lf 13221601413)) (node (lf 1450157) (lf 123153759010912) (lf 1450157) (lf 1450157)) (node (lf 53332287332425) (lf 7010456379322219577356) (lf 53332287332425) (lf 53332287332425)) (lf 3359083)) (node (node (lf 14161207443) (lf 1053941277307781172) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1130507970141470742) (lf 12416639129) (lf 12416639129)) (node (lf 131407411765419) (lf 6789140490831622602772) (lf 131407411765419) (lf 131407411765419)) (lf 98965375615028)) (node (node (lf 846763051944411276) (lf 112158642372666) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747289283) (lf 1130511270018580522) (lf 117111747289283) (lf 117111747289283)) (node (lf 1693419988264353848) (lf 7010528444612839030810) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 85772108496924)) (node (node (lf 1351817) (lf 8456536136) (lf 1351817) (lf 1351817)) (node (lf 16040730831) (lf 6789077433839769534472) (lf 16040730831) (lf 16040730831)) (node (lf 3309873) (lf 855780692129726512) (lf 3309873) (lf 3309873)) (lf 128653061980266))) (node (node (node (lf 684626317392527492) (lf 1053936879261270060) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 819754100241744018) (lf 134699301470216) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832803997) (lf 738667310608580620) (lf 14832803997) (lf 14832803997)) (lf 3375481)) (node (node (lf 99516071190661) (lf 864791190724673590) (lf 99516071190661) (lf 99516071190661)) (node (lf 864795044384964764) (lf 1130511268944838682) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16040943791) (lf 882786896731209748) (lf 16040943791) (lf 16040943791)) (lf 105562445135936)) (node (node (lf 4362346525) (lf 8456699962) (lf 4362346525) (lf 4362346525)) (node (lf 117661100425350) (lf 1103490772705525816) (lf 117661100425350) (lf 117661100425350)) (node (lf 1040505) (lf 999883785980543002) (lf 1040505) (lf 1040505)) (lf 100065759150134)) (node (node (lf 8633859947400709554314) (lf 112158239916108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 936823494652723208) (lf 1728595) (lf 1728595)) (node (lf 3522875) (lf 891817185730150462) (lf 3522875) (lf 3522875)) (lf 85769960505372)))) (node (node (node (node (lf 1204357) (lf 1053928082765594652) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 117654455795798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269653364932) (lf 855758701897170952) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3375445)) (node (node (lf 7527046286980976582794) (lf 864790091213045812) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 1103512759717183496) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101313244) (lf 8191264172823892541452) (lf 15101313244) (lf 15101313244)) (lf 10201653320)) (node (node (lf 7896026202252887867526) (lf 100064014581814) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115691421873) (lf 1103473179177041956) (lf 106115691421873) (lf 106115691421873)) (node (lf 2007267) (lf 747680007421476886) (lf 2007267) (lf 2007267)) (lf 116557293273172)) (node (node (lf 10773348923200854310916) (lf 105561170067520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1486246157188948034) (lf 1103496271203270726) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 3326217) (lf 114355115524128) (lf 3326217) (lf 3326217)) (lf 10201530440))) (node (node (node (lf 4630585349) (lf 864785694508711980) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 128649974825050) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 7305577262904345001996) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3539291)) (node (node (lf 14026940553) (lf 954862085505450036) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 1103472078591655956) (lf 1515577) (lf 1515577)) (node (lf 195719848296484) (lf 7453178241490100633620) (lf 195719848296484) (lf 195719848296484)) (lf 1008892087766876188)) (node (node (lf 85772310036618) (lf 105561169854522) (lf 85772310036618) (lf 85772310036618)) (node (lf 13624729795) (lf 1130504672680280102) (lf 13624729795) (lf 13624729795)) (node (lf 8121147495) (lf 828746997589868570) (lf 8121147495) (lf 8121147495)) (lf 128652189565034)) (node (node (lf 12416508069) (lf 116556286296136) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227941) (lf 855775194571587622) (lf 3227941) (lf 3227941)) (lf 117657945702486))) (node (node (node (lf 1122439) (lf 94564845830188) (lf 1122439) (lf 1122439)) (node (lf 1581233) (lf 8456700004) (lf 1581233) (lf 1581233)) (node (lf 12691792317210438565960) (lf 738667307118886924) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162479)) (node (node (lf 46732801122323) (lf 954863182198292534) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526425) (lf 134700241453078) (lf 12953526425) (lf 12953526425)) (node (lf 9224435015574619766954) (lf 7231871355800711905300) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 100064886997046)) (node (node (lf 8117414155484147122316) (lf 117655797940282) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112163408068740) (lf 138000118513706) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056381) (lf 7305703371390492999706) (lf 2056381) (lf 2056381)) (lf 963864888458526764)) (node (node (lf 828759099600830600) (lf 128651317035080) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972615) (lf 675614716802023432) (lf 14966972615) (lf 14966972615)) (node (lf 3473717) (lf 882806687940509752) (lf 3473717) (lf 3473717)) (lf 774704904660156444))) (node (node (node (lf 1663115) (lf 7896026217641687826484) (lf 1663115) (lf 1663115)) (node (lf 1387139475112869924) (lf 1103473177297993736) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 69825498701915) (lf 7453250294686092181516) (lf 69825498701915) (lf 69825498701915)) (lf 3506553)) (node (node (lf 117110136348821) (lf 864791192469504054) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956087) (lf 137999044771866) (lf 69823350956087) (lf 69823350956087)) (node (lf 1958065) (lf 8191246162823429537812) (lf 1958065) (lf 1958065)) (lf 105562445381696)) (node (node (lf 1335331) (lf 1008911876090298432) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1103512762938409016) (lf 48933166964805) (lf 48933166964805)) (node (lf 991297) (lf 891803990382395424) (lf 991297) (lf 991297)) (lf 100065759658038)) (node (node (lf 1417261) (lf 1053954471044661324) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 6493992579054663139336) (lf 6107586627) (lf 6107586627)) (node (lf 3211591) (lf 891820484265033796) (lf 3211591) (lf 3211591)) (lf 864776898818342940)))) (node (node (node (node (lf 1335431) (lf 810742499382820908) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 1008923972329013334) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653250196) (lf 7674737322161552801800) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490133)) (node (node (lf 1433745) (lf 954862082686779444) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 137998104789004) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 6124994653782087483412) (lf 1859683) (lf 1859683)) (lf 10201686106)) (node (node (lf 101715094462613) (lf 100064014663734) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624304824) (lf 1103483074781839396) (lf 106115624304824) (lf 106115624304824)) (node (lf 2023651) (lf 828744800714293270) (lf 2023651) (lf 2023651)) (lf 117657073287254)) (node (node (lf 11611185285) (lf 105561170149440) (lf 11611185285) (lf 11611185285)) (node (lf 1053955576194228362) (lf 1130525565549002822) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 3293453) (lf 7674611236765148987428) (lf 3293453) (lf 3293453)) (lf 112160387563596))) (node (node (node (lf 2483200005) (lf 94566053642284) (lf 2483200005) (lf 2483200005)) (node (lf 20401618993) (lf 128651317035098) (lf 20401618993) (lf 20401618993)) (node (lf 1108007568553853078) (lf 6272568601973985820684) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391845)) (node (node (lf 1543675923) (lf 98964502954036) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 134700107235348) (lf 66524816023605) (lf 66524816023605)) (node (lf 13208400238163494748198) (lf 765693303332274196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1053936879865249836)) (node (node (lf 1286173) (lf 6845694010) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1130514568285077542) (lf 15235375299) (lf 15235375299)) (node (lf 8523800663) (lf 84668301180954) (lf 8523800663) (lf 8523800663)) (lf 9329164408)) (node (node (lf 1450151) (lf 117655797940296) (lf 1450151) (lf 1450151)) (node (lf 130306155323533) (lf 7231790284410349322248) (lf 130306155323533) (lf 130306155323533)) (node (lf 3309863) (lf 7010591503803715354666) (lf 3309863) (lf 3309863)) (lf 10201579610))) (node (node (node (lf 1122313) (lf 1008900882584829996) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 128651317149802) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 882782497342226444) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3482023)) (node (node (lf 10182981046450943836164) (lf 1053942375476838454) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371814629402) (lf 137999044313114) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1941709) (lf 7453250299084138692628) (lf 1941709) (lf 1941709)) (lf 105562176487482)) (node (node (lf 516129) (lf 123153758814266) (lf 516129) (lf 516129)) (node (lf 1630279) (lf 1103489672657010736) (lf 1630279) (lf 1630279)) (node (lf 1941725) (lf 7305739400187512029210) (lf 1941725) (lf 1941725)) (lf 98966247522356)) (node (node (lf 1342104577746755618) (lf 954875279644983372) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 53331750395977) (lf 6789095448238279049224) (lf 53331750395977) (lf 53331750395977)) (node (lf 3424567) (lf 936849883469054008) (lf 3424567) (lf 3424567)) (lf 810733702887145500))) (node (node (node (lf 1207006483456303108) (lf 8633895980591412068404) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 103915996995733) (lf 1103483072902791176) (lf 103915996995733) (lf 103915996995733)) (node (lf 123160269340878) (lf 792710506137124876) (lf 123160269340878) (lf 123160269340878)) (lf 3416479)) (node (node (lf 7822230220957885309074) (lf 100064014434358) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105565935550638) (lf 137999715434528) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906513073) (lf 6493947550754970746902) (lf 15906513073) (lf 15906513073)) (lf 123154362794056)) (node (node (lf 11476967587) (lf 7822338327135587500096) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 1130517868430622782) (lf 48933166964745) (lf 48933166964745)) (node (lf 3195139) (lf 96762929217568) (lf 3195139) (lf 3195139)) (lf 10201530426)) (node (node (lf 26941055082509) (lf 963886876543598676) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 8781388844198808289288) (lf 14430134467) (lf 14430134467)) (node (lf 3457353) (lf 936857580050448454) (lf 3457353) (lf 3457353)) (lf 918820092602056732)))) (node (node (node (node (lf 1597579) (lf 94564845568044) (lf 1597579) (lf 1597579)) (node (lf 16040468655) (lf 117655798071382) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (lf 3490135)) (node (node (lf 1433735) (lf 98964502806580) (lf 1433735) (lf 1433735)) (node (lf 135802505322663) (lf 1103483073171226636) (lf 135802505322663) (lf 135802505322663)) (node (lf 6778806307) (lf 6051225691885624573972) (lf 6778806307) (lf 6778806307)) (lf 10201653368)) (node (node (lf 101165338640532) (lf 1053942376416755766) (lf 101165338640532) (lf 101165338640532)) (node (lf 1597507) (lf 1130512369127571492) (lf 1597507) (lf 1597507)) (node (lf 2056371) (lf 7674737329858134196246) (lf 2056371) (lf 2056371)) (lf 123154362843232)) (node (node (lf 1368103) (lf 1053947873974894656) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1130525565817438282) (lf 44535388921869) (lf 44535388921869)) (node (lf 3440925) (lf 792723700276658212) (lf 3440925) (lf 3440925)) (lf 1008922874964869204))) (node (node (node (lf 11074084997) (lf 918828890439909420) (lf 11074084997) (lf 11074084997)) (node (lf 12953460911) (lf 123153356210272) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 6125012663782550487052) (lf 66526426882133) (lf 66526426882133)) (lf 3539301)) (node (node (lf 10403094675) (lf 98964503035956) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 1130494776001740822) (lf 12416639157) (lf 12416639157)) (node (lf 1630363545429098570) (lf 891794094777696276) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819754097556504628)) (node (node (lf 18143888187405) (lf 954875276826345530) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 1130525563401519142) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577650871) (lf 7305649328194964455450) (lf 16577650871) (lf 16577650871)) (lf 85772107989020)) (node (node (lf 11879620745) (lf 123152013983816) (lf 11879620745) (lf 11879620745)) (node (lf 8707854109071898083468) (lf 5682272789415183171592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3522861) (lf 8781505956480817807402) (lf 3522861) (lf 3522861)) (lf 10201579620))) (node (node (node (lf 17717329929) (lf 1053936877919060012) (lf 17717329929) (lf 17717329929)) (node (lf 12148170915) (lf 1130484879457419272) (lf 12148170915) (lf 12148170915)) (node (lf 15101305045) (lf 7231862344203410636812) (lf 15101305045) (lf 15101305045)) (lf 3473779)) (node (node (lf 117110136283283) (lf 7822284278442500816950) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559197) (lf 1130500273828397082) (lf 12953559197) (lf 12953559197)) (node (lf 69826438324327) (lf 828743701202665492) (lf 69826438324327) (lf 69826438324327)) (lf 9329115194)) (node (node (lf 778267) (lf 8053899322) (lf 778267) (lf 778267)) (node (lf 1468229559387750471) (lf 1130525564072607792) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8523735135) (lf 7453340374375221149722) (lf 8523735135) (lf 8523735135)) (lf 98966247784500)) (node (node (lf 129204361732267) (lf 1008918473428697164) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206733) (lf 693629115311538184) (lf 15101206733) (lf 15101206733)) (node (lf 3391803) (lf 7674728344649111994430) (lf 3391803) (lf 3391803)) (lf 819740902141902876))) (node (node (node (lf 112710479126669) (lf 98964100038708) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857885867424759956) (lf 1130511267736879112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967029966) (lf 8191183108030599725068) (lf 14967029966) (lf 14967029966)) (lf 85772108619804)) (node (node (lf 1237015) (lf 918834387595395126) (lf 1237015) (lf 1237015)) (node (lf 12819284142) (lf 138001460477984) (lf 12819284142) (lf 12819284142)) (node (lf 974931) (lf 693636811892932630) (lf 974931) (lf 974931)) (lf 9329164360)) (node (node (lf 12013854883) (lf 7896161332227578953792) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 1103492972534120516) (lf 48933703852041) (lf 48933703852041)) (node (lf 3318163) (lf 882809985133166624) (lf 3318163) (lf 3318163)) (lf 963875883574804544)) (node (node (lf 97318390292645) (lf 1008922871475208276) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369477) (lf 7453277314084833198088) (lf 48933972369477) (lf 48933972369477)) (lf 3293515) (lf 963856090620674076))))) (node (node (node (node (node (lf 1161964990027153412) (lf 85770363502620) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390243469) (lf 116556286443604) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 7231979435594699227144) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3490125)) (node (node (lf 6346382602072256233604) (lf 7896071253637961613364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638441930791) (lf 137997836812296) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223393) (lf 8191237151226128269324) (lf 6510223393) (lf 6510223393)) (lf 100065759813686)) (node (node (lf 118209782145171) (lf 954863185017077814) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953509409) (lf 16442392608) (lf 35737953509409) (lf 35737953509409)) (node (lf 1666396739890462770) (lf 6493992586751244533782) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008922874092453972)) (node (node (lf 1351717) (lf 963875880085143616) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1103503967650562116) (lf 58829979623499) (lf 58829979623499)) (node (lf 3227913) (lf 936857579513495584) (lf 3227913) (lf 3227913)) (lf 117657945423944))) (node (node (node (lf 872488965) (lf 7822284272944942678060) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 123153758814298) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631447) (lf 6272559594774731063308) (lf 122609976631447) (lf 122609976631447)) (lf 3440987)) (node (node (lf 11879456909) (lf 8265096207105371308084) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 1103503963892465676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542276) (lf 7010456383720266088468) (lf 195719848542276) (lf 195719848542276)) (lf 864776899690758172)) (node (node (lf 6107144219) (lf 105559827677242) (lf 6107144219) (lf 6107144219)) (node (lf 13624713411) (lf 1103512761596231716) (lf 13624713411) (lf 13624713411)) (node (lf 2007253) (lf 747682203089240090) (lf 2007253) (lf 2007253)) (lf 9329115236)) (node (node (lf 12282355879) (lf 963886874261880904) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 5534653800828964536328) (lf 114912724082885) (lf 114912724082885)) (node (lf 3211553) (lf 936838888352776228) (lf 3211553) (lf 3211553)) (lf 1008923974476496982))) (node (node (node (lf 11074183301) (lf 954857687458938924) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 8053899364) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769429) (lf 7231817308207136849932) (lf 66526963769429) (lf 66526963769429)) (lf 3391851)) (node (node (lf 12013756563) (lf 98964503199796) (lf 12013756563) (lf 12013756563)) (node (lf 12953526453) (lf 1103489670912180246) (lf 12953526453) (lf 12953526453)) (node (lf 9224444023324234498250) (lf 7453223277486374420500) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 100064886734902)) (node (node (lf 990878240020267148) (lf 116554944118842) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 1130512369530224682) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056427) (lf 7305676349792728727578) (lf 2056427) (lf 2056427)) (lf 85772108546076)) (node (node (lf 1515697) (lf 8053899336) (lf 1515697) (lf 1515697)) (node (lf 13893198023) (lf 7231799291609604079624) (lf 13893198023) (lf 13893198023)) (node (lf 3375413) (lf 7231979461982978293816) (lf 3375413) (lf 3375413)) (lf 128653062029418))) (node (node (node (lf 1155211) (lf 94566456688684) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 137997836353544) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 8191093036038052151308) (lf 14832738461) (lf 14832738461)) (lf 3408249)) (node (node (lf 117108257235077) (lf 864791190858891318) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 1130512368456482842) (lf 1564735) (lf 1564735)) (node (lf 131407344681134) (lf 8781532965983954173972) (lf 131407344681134) (lf 131407344681134)) (lf 1008911878976176192)) (node (node (lf 6509830173) (lf 918839882200711232) (lf 6509830173) (lf 6509830173)) (node (lf 117661570228358) (lf 1130514569493037112) (lf 117661570228358) (lf 117661570228358)) (node (lf 1040481) (lf 891802890870751264) (lf 1040481) (lf 1040481)) (lf 864791194214334518)) (node (node (lf 1053937981860438154) (lf 112158642569292) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5839167571) (lf 74772696530952) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 936853182003937342) (lf 3350935) (lf 3350935)) (lf 7896071240443822080028)))) (node (node (node (node (lf 1335429) (lf 1053928083168247836) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 117655797973078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098999269653364884) (lf 7305793433487435923464) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3391829)) (node (node (lf 7527046286980775231620) (lf 864790091347263540) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 1103466580496564236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709958095056) (lf 999876089399148556) (lf 123709958095056) (lf 123709958095056)) (lf 116558434197588)) (node (node (lf 963870386017198214) (lf 1008906380142968886) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115691389105) (lf 1130494776941264932) (lf 106115691389105) (lf 106115691389105)) (node (lf 2007251) (lf 6494019608349008805910) (lf 2007251) (lf 2007251)) (lf 116557561708628)) (node (node (lf 11611185315) (lf 105561572720704) (lf 11611185315) (lf 11611185315)) (node (lf 129206375243971) (lf 1130517868967493702) (lf 129206375243971) (lf 129206375243971)) (node (lf 3178765) (lf 122052099637280) (lf 3178765) (lf 3178765)) (lf 10201579592))) (node (node (node (lf 1409392645) (lf 864785694911365164) (lf 1409392645) (lf 1409392645)) (node (lf 167130062790700) (lf 8053899354) (lf 167130062790700) (lf 167130062790700)) (node (lf 999917328870719638) (lf 666609716570521612) (lf 999917328870719638) (lf 999917328870719638)) (lf 3318163)) (node (node (lf 14027202705) (lf 963869284357554228) (lf 14027202705) (lf 14027202705)) (node (lf 35737953558581) (lf 1103483073708097556) (lf 35737953558581) (lf 35737953558581)) (node (lf 61029808136231) (lf 693635712381304852) (lf 61029808136231) (lf 61029808136231)) (lf 85771236081692)) (node (node (lf 10470252682) (lf 105561572507706) (lf 10470252682) (lf 10470252682)) (node (lf 14161600707) (lf 1130507971215212582) (lf 14161600707) (lf 14161600707)) (node (lf 8121147479) (lf 855768595756744730) (lf 8121147479) (lf 8121147479)) (lf 128651921178730)) (node (node (lf 11208532105) (lf 116556688949320) (lf 11208532105) (lf 11208532105)) (node (lf 121510062301381) (lf 8190984947447971807240) (lf 121510062301381) (lf 121510062301381)) (node (lf 3162407) (lf 6789194546121779052586) (lf 3162407) (lf 3162407)) (lf 117657945751638))) (node (node (node (lf 1237127) (lf 94566053789740) (lf 1237127) (lf 1237127)) (node (lf 1450129) (lf 128650914381926) (lf 1450129) (lf 1450129)) (node (lf 12691900407449987498068) (lf 765688905285763084) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3244399)) (node (node (lf 46732801187861) (lf 1008906378532044854) (lf 46732801187861) (lf 46732801187861)) (node (lf 864792845495992472) (lf 1130525562327777302) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1941739) (lf 7453232284685629177876) (lf 1941739) (lf 1941739)) (lf 1008906381418037302)) (node (node (lf 990895282651824268) (lf 8053801018) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 116561454579844) (lf 1130525563669954602) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007277) (lf 792718202718519322) (lf 2007277) (lf 2007277)) (lf 94568201519148)) (node (node (lf 1400875) (lf 8456699976) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 6051225685288554807304) (lf 16040714439) (lf 16040714439)) (node (lf 3506485) (lf 7674737348549831868472) (lf 3506485) (lf 3506485)) (lf 774704905868115996))) (node (node (node (lf 1155085) (lf 819754094268170292) (lf 1155085) (lf 1155085)) (node (lf 1387139475112869908) (lf 1130496974085505032) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 69825498701911) (lf 765688908372852748) (lf 69825498701911) (lf 69825498701911)) (lf 3539321)) (node (node (lf 117110136283269) (lf 954863182198407222) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341815) (lf 1130525562596212762) (lf 4228341815) (lf 4228341815)) (node (lf 16040730801) (lf 936830092259754004) (lf 16040730801) (lf 16040730801)) (lf 105562176995392)) (node (node (lf 2617548835) (lf 105559827742784) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1103489673596534846) (lf 40136939708425) (lf 40136939708425)) (node (lf 794689) (lf 91265370996768) (lf 794689) (lf 794689)) (lf 100065759707190)) (node (node (lf 26941055131685) (lf 112158642733132) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 7305649318299359805448) (lf 14430150867) (lf 14430150867)) (node (lf 3227975) (lf 8191246189211708604484) (lf 3227975) (lf 3227975)) (lf 954848888547246108)))) (node (node (node (node (lf 1597575) (lf 8633895976193365557292) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 1008923972731666518) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 891787498916200456) (lf 1761367) (lf 1761367)) (lf 3539285)) (node (node (lf 1695889) (lf 963869282075738164) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 1130493675819008012) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 6272568606372032331796) (lf 6913040483) (lf 6913040483)) (lf 123155503964256)) (node (node (lf 101715094462601) (lf 1053942375477198902) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304816) (lf 1103489671851704356) (lf 106115624304816) (lf 106115624304816)) (node (lf 2023635) (lf 855766398478565398) (lf 2023635) (lf 2023635)) (lf 9329115226)) (node (node (lf 12148056197) (lf 105561572802624) (lf 12148056197) (lf 12148056197)) (node (lf 1053954476615417994) (lf 1130517869235929162) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3195157) (lf 765702102512386084) (lf 3195157) (lf 3195157)) (lf 112160387612748))) (node (node (node (lf 4630814725) (lf 94566456295468) (lf 4630814725) (lf 4630814725)) (node (lf 11879702701) (lf 8456699994) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 6493929530858903093260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424613)) (node (node (lf 1812111379) (lf 1008905280631341108) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732695606) (lf 1130488178931875862) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1925227) (lf 792714901499150356) (lf 1925227) (lf 1925227)) (lf 1053936880133685292)) (node (node (lf 18143888236565) (lf 128649974579258) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1130517866820010022) (lf 1613893) (lf 1613893)) (node (lf 8523800631) (lf 6272631660065350516762) (lf 8523800631) (lf 8523800631)) (lf 774704908015599644)) (node (node (lf 1515687) (lf 117656200593480) (lf 1515687) (lf 1515687)) (node (lf 8707854109071898132676) (lf 7305577260705321746440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3162411) (lf 828755795830571050) (lf 3162411) (lf 3162411)) (lf 123155503841376))) (node (node (node (lf 17716813828) (lf 1008900882987483180) (lf 17716813828) (lf 17716813828)) (node (lf 3959857203) (lf 1103458883646619656) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 891789696731185164) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359091)) (node (node (lf 99516071190675) (lf 100063611666486) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414162721943142426) (lf 1130493676758532122) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1941677) (lf 7231916391796985692180) (lf 1941677) (lf 1941677)) (lf 105562444922938)) (node (node (lf 778273) (lf 8053882938) (lf 778273) (lf 778273)) (node (lf 56630687899719) (lf 1130517867491098672) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941693) (lf 7453313352777456877594) (lf 1941693) (lf 1941693)) (lf 864790094702706740)) (node (node (lf 1342130966025822242) (lf 963882478497087564) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 184724396580936) (lf 7010456377123196321800) (lf 184724396580936) (lf 184724396580936)) (node (lf 3227961) (lf 999900278654959672) (lf 3227961) (lf 3227961)) (lf 810733703289798684))) (node (node (node (lf 1207006484530044932) (lf 819754096281436212) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 99517816152213) (lf 1130504670667014152) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034212566) (lf 8191147079233580695564) (lf 15034212566) (lf 15034212566)) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 7822338321638029361206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12886466742) (lf 137999849668640) (lf 12886466742) (lf 12886466742)) (node (lf 1712305) (lf 6789095455934860443670) (lf 1712305) (lf 1712305)) (lf 9060679752)) (node (node (lf 12013838499) (lf 918839883811356736) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 134702925807678) (lf 48933703852101) (lf 48933703852101)) (node (lf 3219847) (lf 855785088431357984) (lf 3219847) (lf 3219847)) (lf 10201579578)) (node (node (lf 1351106279510458404) (lf 963886876946251860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134419) (lf 6494001586253917896712) (lf 14430134419) (lf 14430134419)) (node (lf 3490121) (lf 8191291226307494019142) (lf 3490121) (lf 3490121)) (lf 954848890963263516)))) (node (node (node (node (lf 1335443) (lf 1053936877918699564) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 117656200724566) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907527) (lf 5682263784414951669772) (lf 65427317907527) (lf 65427317907527)) (lf 3227993)) (node (node (lf 1695879) (lf 7822338320538517733428) (lf 1695879) (lf 1695879)) (node (lf 135802505322647) (lf 1130507969470382092) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 6125012668180596998164) (lf 7181492323) (lf 7181492323)) (lf 10201686136)) (node (node (lf 828746454143238280) (lf 1053942376819408950) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4765294659) (lf 1130514568150859812) (lf 4765294659) (lf 4765294659)) (node (lf 1859795) (lf 891795195497594902) (lf 1859795) (lf 1859795)) (lf 123154362990688)) (node (node (lf 161631833481250) (lf 1053947874377547840) (lf 161631833481250) (lf 161631833481250)) (node (lf 42336231399437) (lf 1130534361910591562) (lf 42336231399437) (lf 42336231399437)) (node (lf 3473693) (lf 7010591500505180471332) (lf 3473693) (lf 3473693)) (lf 116558433910868))) (node (node (node (lf 13221568645) (lf 8265096202707324796972) (lf 13221568645) (lf 13221568645)) (node (lf 1450159) (lf 123153758863456) (lf 1450159) (lf 1450159)) (node (lf 53332287348809) (lf 6272586616372495335436) (lf 53332287348809) (lf 53332287348809)) (lf 3359079)) (node (node (lf 12013707411) (lf 98964100399156) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 1130496975025029142) (lf 101717107974297) (lf 101717107974297)) (node (lf 1630363545429098538) (lf 909808493555613716) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 864790093830291508)) (node (node (lf 1279039888305635348) (lf 112157031759930) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55530505183301) (lf 1103483075184492586) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577642678) (lf 738675007189975066) (lf 16577642678) (lf 16577642678)) (lf 864776900563173404)) (node (node (lf 1450149) (lf 123153356161096) (lf 1450149) (lf 1450149)) (node (lf 14027448523) (lf 675614713043927048) (lf 14027448523) (lf 14027448523)) (node (lf 3178801) (lf 7453367404769078444074) (lf 3178801) (lf 3178801)) (lf 128653061865574))) (node (node (node (lf 9731907717) (lf 94566053888044) (lf 9731907717) (lf 9731907717)) (node (lf 12148170899) (lf 1103464381204840456) (lf 12148170899) (lf 12148170899)) (node (lf 15101305037) (lf 7305649320498383061004) (lf 15101305037) (lf 15101305037)) (lf 3506547)) (node (node (lf 86321931657349) (lf 7896071254737473241142) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685058221) (lf 1130504671874973722) (lf 12685058221) (lf 12685058221)) (node (lf 201218077835366) (lf 7231979442191768993812) (lf 201218077835366) (lf 201218077835366)) (lf 9329164346)) (node (node (lf 516119) (lf 8456552506) (lf 516119) (lf 516119)) (node (lf 1468229559387742274) (lf 1103486374658949176) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 8523735103) (lf 855768597501820954) (lf 8523735103) (lf 8523735103)) (lf 98966247866420)) (node (node (lf 129204227498147) (lf 1008918473562914892) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027432081) (lf 828737101985218568) (lf 14027432081) (lf 14027432081)) (node (lf 3440955) (lf 882809986475393086) (lf 3440955) (lf 3440955)) (lf 819740902544556060))) (node (node (node (lf 95118293049477) (lf 98964502691892) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 1103490769484300296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843297) (lf 7231979437793722482700) (lf 1843297) (lf 1843297)) (lf 85772108652572)) (node (node (lf 5838921751) (lf 918834387998048310) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 134703328296992) (lf 1581121) (lf 1581121)) (node (lf 974899) (lf 855766396733489174) (lf 974899) (lf 974899)) (lf 112159515148364)) (node (node (lf 15235080355) (lf 8265096213702441074752) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039095364) (lf 1130514570298343492) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 3350935) (lf 104459510726688) (lf 3350935) (lf 3350935)) (lf 105563317633088)) (node (node (lf 97318390292621) (lf 1008922872817385556) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 7231952413996934955016) (lf 48933972254741) (lf 48933972254741)) (lf 3342667) (lf 85769960767516))))))
set_option maxRecDepth 524288 in
private def p24092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cd403684f91cea0efc7088a99072a2ccc0f88033073608cc750807682cf19cc2c840019cde3a34735800103a2076c40e81671cde12bc0b98ac11716080c11883639cde137475b8e751d0e21440958822840739bc2578ac10a9207c43e68aa283b7151c56c8ae9095e38e457341d1903a39ac0008ac11d1a39bc2a484b903a22b642578ae703b207b40f781f115ae2a440e2804314c613e4033804f01520f0470c836301162b9418e839b005a2bb41c5837b0bfe016c2bf858c83b305cc11841d19cde20745608e8d0b6212e42a385770972074410185b7025607620e8c4b90a8e07bc58781c3165a0c2411a85bf0ae619340ed84e103a224d22d8ce6f103a12e4560854702e616c40ed85730b7e08d4537c569145b15b452a41db8b6e04ac0ed49358aca25822d8c5470aef28d42b28a328463075c2db85b90ae615dc2df85b11cda0a1417b82ff0461214e254884d8a0e39ec319481d9cd600047378e8d16522b6c257881d168d114e0218086840715cc2df8232800339ac746800108a6080c56d881d829a3ae2101c54700d608840f382030a9a15240e281cb041a088473246b383ae16c433985b888a739bc7468001029a39ac0b384b909be193c2bc85b308a63ab459e44538a8e28b4756845315b1059e0a685471c7239ac574815d173905361e68ea4800339bc560854900020534033816703da07bc27c80a91cea1acc25c81d317162c7c49a8043038a022c54083b106de2dfa359c5470d651f3673a84f882cf152427c8001029a3a347378ac11cea151c0b384b90d6729442b28a4e82cf2cd47198eac829b00047468e6b1cde2b042a6854b0a923a1c0a58a6f03e2213440e814d0f9a028427c81290d662b540b3885294df2a4442ec15115291ace2a386b3109a207442e87cd09720f74094839515d105364268eb110390006746814d04062ca45a38a6f00022a6c5a6800480033aac0a68e8d040629bc5a3806700020dcc1b78b4b168a02a41d8804501153aae0a68e8d040629bc5a38e8700022d361ba8b4c8407151c035822103ce080c743414d8a9a0534588c22105f20bf414a831a829b3a347358ac10a9a15245948eb7015a05340e2820d162205bc0d085af0ae616fc7408a9b1d4f07d41194e8180ce00e4043414d809e15342a58e810a9a152c01c803b02990016013800300b606842c180050ae617ac1ad4e75877e39d22becea71d5a16d4001857d150217c47554ea78a8e2b647538b34800716bc2da85730afa160c2f8800280033a34101806716522d1c5378eb701523aec0508e7516920c8c1ad85eb0be215cc2be85830b6a016c00081a09d7739ac56d804f01460f0c75cc15d169d3ade2a484f88407019c2a3822103ce0bf410182950399000e001805a8bdf198c2f74eb19cd60be417e82ff050a08d42df85730b5e068c7584eb58b6a18bc2f84eb38b8a08ca758c12b15b13abe0b681ea9d5b05cc0d04eab86460d6a73ac0670a8e39d2754c54d0a3a144c153831b05ed3a9e25c895b025628b2752c42908f92bee013805695832b047358add02a22bea560cac102a62bea746c54d1d191ace2a386bb0d6e13743594ea380e608bc750c5911d3f19cc2e04e9d80da0efc05145c58afa171274dce9915de058455b4e9982b20574567400380060d6a58ccb1914d60dbc58e4e978a8e05ec0f54e958056015a749c30f05260bda748c28505fe38c2747c24305f13a3611282fd05f20a4c18d4e7d9cfa16ba745c225054d38c61178e31033d3a2633885ae9cf3153417e8e7905f13a1e2a685490a8e3a16108821500d608840ba81ea9d0719c42f54e818292044c032412f80d204ba734c51d0a26013c02882a71cd139fe2d7802b0ae6160c02b4e7d8ce2160a2cbc6730b2d39ee33b86569cf30b0418d4e778a8e39c60358e709ceb0eac1ca4e7384d600d40c546478cea191a738c22103cd39be585815102a62bc45688e6b80d239aa736c173033d39ae06181329cd3027417e4e67812a0bf2732c31b05f1398e03481329cc30f342454e5384520be20bfce530bb505f60be817f0a49391e16e8e469cbf018c0904e5d820a0a9a2e4c6750b9139662948e589cb714e41ab84229cb3096c13e4e5782f200922e9c6770ba5395629383ef08ca038c2074e538cee171a32dc3e90805189632d85068c2319a430845818b02189422a4e5188ae0b54315c62b0c62178a727c60d1c9b19dc3124e4b87c2124a30cc6770c31172e2ce82518cd2172a120c2510482028a724c01f00421292723c46700fa052a722c2dd0ab5390e11081e29c8310ec71fc3e7080138f60ba820103c538ee13b80bf01e110d619684349c7301b41e3832d073138de29482c705b209ea71ac0bb01e138ce1198e318b5e38be33885be9c5b025c23c4e2b85b6156a714c05306c5389e04d809f004905e60bb81790a490d8602983c706c138961e880a287f303041fc4e238a2a147c2184e21817603ca70fc54712c510d603683c7072510be21a8517085d38762a584929c3712242ad4e1180da0c9c7084e198782385e029832506c538561e184789c27013405680649c230e9c1df83929c1f0f041b04e0d88ce156a705c17b03c5382633386358cea18d2703c51b0a1e1364702c45f0ab5116e1c3845a825b03240964e0387e20fcc0124e0182f6087c0d44dff87d611526fec35706fd) (q (ReplayFast.packedGroup 6 0x5c0514a6b835629ac578438d89720e325a2c24d062d2cd60f68232966718bc2da81a08ceb136c00046598cea196428345958b2a16d2596c92f1653159449640038ce2000a588c175162117ce05d82948bcf179c2f941ff80ce151c0ff81e6963f01ac43a4b118a8e01ac0fe81e89583080c2c94abd8ad6270255dc46b147524ae10d82f891ab398c05e814e90eb151c43a45dd8cea17722cac62f0b29114e03380a7040e114a43ac17b043e07aa2bdc62f0af5207e5218a548c1f19d430746b784ae09ba285c25705a906ae0d5850b15762c447358ac11cd6153443a892b0d6e153428e85130a920aac15281a71d2e06b4160820d103d21d635b854d0a3a144c2a482ff103e21d415582a5034e3a5c55e487585fe151c43a88d51c3d16de2db8e2f045d24ae18b854712552b86570882b82aa2b5240fc547103e2194175882a8d6705cc3598e6c925721d449546b78a9a15242a3806b00ce084435b4b1196222b5258ec5471cda067c7578ada96232aec0aa8ae09577142c55d4abd835a083248fc24d05ed142e12681ab0a1623a655e82f8902f06d4153450b96221474289850b15c2205c1218875038e2cca40bc50b15c22c4428e85130a8e219417582f11056205c1608b3290eb151c43a82e905e2267a43ac547123e0bac474450b838e39ac2a683150a3a144c1528b110a8e142c474899f05e22c74562450b8a3a144c1528b110a8e142c17582e9123d142e28e8513054a2b1458e81bf0a8e2d842a6850b0a3a09ec43a82b512392c765b0828b036a2cba588c547048a207a49ac24d05f1235617688d4835706ac2a389351c3d2c3e1ee84f895772af473c4033957a00ca516c25704d906ae0d58aba8e631594461472f849a0c6a0d5c1ed0a9a151c17381ab145a0a1417882e90e621cbc4cf8b0f15b607a40f3801f02f6085c56c8313051a0b340848ab6961f151c39881ed1cd62c3c0f4801f1cc52c3e55f828d05122ca40db8b40945b06ac173854d0a3a144c2a38a2d05d62c445878e6b163d2c3e0f6854715b62c3c0358b1c945b06ac17381ed0a8e1cc45168e6b15b62c3c58ec16d03d12c462a38b1105821642588c5471622247a587c1ed0a92151c56d806b03d2079c007802302ea05ec04a80a1042e088c1cc8ad715b22b7457481f5033e2a442da808b0c5e0e6c2fe838b06422b941d884f883570b9c5878b2d03560bac58e81c3163a06fc58e854d0a3a144c2a3831311d206c41514b1d8a3a144c56b81ef15ba071c599854d0a8e2c720d5c2e70a8e247c0d58ad703de2b740e3851d0a262cce0da82a283570b9c2a6851d0a26151c0e182a315be06ac56e83130602267a596cb0f0a8e0bc4174899f165a070c173854d06262b7c0d5828715b12cb628e854715ae38dc462818914952c3e1738547161e0bc4174899f165a15340e38316965b153418a4a438ad6290a587ce6b05ce28b41758e6b0a9a14742898547161e2c7e1528b1d91d22c661268312961f39ac5168547161e2c462b2891c961f151c1608565133928b628e85130a8e247c15282c1145a267a55dcabb15eb2b847358ac1958a054c57e4abb957a17fc55d82f8957b08a410d8000957709345604a9b84b20bc416a4a6b95b612e457445ff8bfe29aa54cc54709cd2a5e1e280a294fb0f4423c4a6b845a00042a6831b1ca529660528e80922f02f473147bf825215ca2ffc5db045200ca14ac04f0529176e11680008b672c0c0a98ac8852b0a54084457384ae15ca2d8c5b1156e054455c458795f205440a98adb1cd62afa2bcc56d105d15de33185b28407198c2c340018002080a001c5bf046900060008e8d1d52070c001457384da05fc16a43638cee176a019c7cd05f1000e2bb8ac10a8e072c0018e39163e2a0401580330466170c0edc5790b0e015a019c1ed03de39dc5a44003839615dc737854900062c7c58e84af09f229ac58e8e751c222a5c58c8004800739bc2bb8e8d02de00cc54081d11716068400181d986ea2e6a019ce6f158215dc74681d90a92151c0368033095e13e41e983bf0bfe0e640fa802106c6398c0ed403382de06842d785730b1e01b456085471cfe3adc73a83bf1c2229641ca8a7d03ea00cc1cd807683b33a3428985770f7e0bdc28e8001054e076448b881d1691245e17b82851cde151c71c82f904422ca45a384af0346193e2d985790c9e137a40ec22105f11efe0008e8d103a1efc48b8abe8f7f20742bb80011d1a39bc54c87bf1652245e1108ea90f9b0b0417e47bf8a8e38e428e85130f7e0a9c17e8221168e2d04257828b122d1efe2a38e390f9a0b0417e8221168e12bc3df4a9982a62c0a40ec0011d1a076475445ff8a8e01b471c839515460eac5c741d980023a340ec8abd02a62bda0eccac1038600040ec81ef1576054c40e4591933a15944cf45779cde17fc25c85910aee080c560815303b207bc40ec1c315e91f3616682c505ed17fe2c885ff1cee054c57c45ff8aee15342a485ff038608322ffce8700ce16442a3822103d6007c73185b182a6056456a45918aee080c73780011582151c2c88abf00d608840f5801f1572398c0a88ab68b2312e40b981c3157607bc2bfc1d70b723a7c119457780023a3475442318052015a101ce8d15ee3a340008153157900062a68b110001074659a84af171500065608e8d0a92151c40e81d10002) (ReplayFast.packedGroup 6 0xf5e0018a5c873b000c5314399800629e20ebc5b703ad0e562508024871b19542dd414785b608320a2c1470ab205121b4c4d904190d7674f85b886ab008c0cd429380a60da20b1c1270a3a144c1498e6b02c50a4e0e4800314c605445334127824e049457a85eb024d07fe0fa803100e50746003857b0b6904ce0118350824f21745704065807e384a02ec04d00c9016e057802d8786028a002c23f0145000e0168003044a0bf414d800500b616c40e883c90729016e0018e8d005900160168003044a0bf414982f90a9a0c6c002802d0006089417e829b163e0e541aa81d107a239ba002c02d0006089417e829b163e3a6c02d85fa8007151c02e806d000604cc010839907920742001c05d00da001401681270a8e2b6456e800315b6088417c82fd03d60bfc1428023071a0e62001c005024e2b7456c802d0002000c016405d80ba001401681ff00010d5609381ab0b0e12e42d941ff805a07441e8894483a339ac0e8815302c22c220e8cab902ae2b3a02ec005005a049c2a38ad915ba01740358e77044207ac0f682f905fa05b4748405d824e00b42fd800315b5001601681270a3a144c10d805d05f20bf418782a71cd62b6456a815715de053457384ed1cde17ec2f884af000a105c1b9857d08f901762a38e3900da00b4093851d0a26086c17c82fd168e0c3c14282a71cd62b645738aeb06e601742c186710b5e2c720b1c92b123e0c3c153405b87a22e6a016c12715ea151c0ff8e39024e058c1e4847d127e074420b831d064e39ac5728ae7170a00b41ae805a83ff07fc2f5812715ce057c0b1814d156d07fe1aa839d07ae39ac0ff81d087af049c415439d873a182c1eb85eb9cd6057c0aa8ab887af049c57383d708fa10a40af8ab6873b182c1aa839d1cd6074609385130a3607440b1439d8c16049c5748323024e0f5c576847d082e0dd41ac839d0bd5182e09383d102c517c60938af115b22ba42fd84af06462c441af8ad70be205bc59943958a9a152c1ca45fb824e29aa2bec0a10136049c0d5854707862e8c1e48aeb172e04cc25c801f03d62d2a0ffc0a10a8e026c099801f03d639ac09381ab07ae0f240af8ad1159212e455f4005824e07fc0028a9087af049c0b1439580d204bc0998013017a028c053814e86bb0d64741858282c7057c0b18acf1cd62bba10cc2c50545049e093885d00022174114821905fa0d742758b3705360564565435d872a0d7442e800384520bf414282f905fe000a1aec85d04520e5410c84eb05fa0a1417c82ff0a8e2d2c03588751cee07ac1ae8b36872b049c1eb80010432049c5ab84db15ed08661e981270a9213e41ca8219128a0f441e7815d172908661ca857d02b6056410c8b711d4a2b122f6c4b10cb219022bec3d104310f5e093815b16a50e561e981270a9213e41ca854712820e540ad821908fa11e420b847f0c150e76338858300b90e561e981270a9213e41ca80a107a208640ec8e98872b0f4c093854909f2028409383d102ba086459e8b5d05f20bf417f8285071a000c5a7438d8142026c2a381eb03ce0d760b681ed1c610746219847c824f06d4093821b1269049e093815b09ee2dd2093c15b165e0864093847d08f213b420b847f12b60dcc1eb81d0824f049c1e683d107922dc47378b73095e0c8c5b0835d0bda19cc2fd438980da0e520e8c37303a10d761c6838916860e740ff8a9e83a30d541ac835d063a0c8c49f81d1173d08660ad815d16f1049e09382191d1a2a5210cc127169a15f423c812500aa15342a58219152a3a4c17e829b1c3a02bc0908af900ce1a240a581290cfd049e3f18a950cea2a540938b4d0afa11f4092854d0a9614742898a99043602bc17c82fd061e39a415380a3085204140338b011546052c09c867e8fc715f43f18e6e95ef13ac737485d82b6217254cce1d08f12a560938b4d02b6256e5b8814d02b22b124a2c547128121760a88afc824f049c0ad885d02a2000457e49418452139a42ec57d0fc7056c0a88a9904522bf2305c373153208a41eb8359063a0c8c49f8b72824f06d409341d985360bf2093c15b0c1605440938b0315fa086c5c741278afa13b47378b4d03b2049c09581510bd619c42c781250a9a152c2a3838512b62a54037802700ea0e1c0a587e283b30d5423e841710ba0c74191893f03a207641ae493f8a8e24de036839890bb11f420b835906be0dd42578b3a8c1713b4737860b095e054457b460b8afa2d3423e841708f211fc1b9835d07af17ac338860b07ad15f65a683cd0afa0544580457d969a0f0c2be8151160915f60ad8b4d07920284092857d10ba2dcc17e829b0b6121760958b4d07a239bc42e8373126d15f65a683d11cde21741b983c9079a049402a812b127e07442be493f969a0f4473789378a8e12e449b485d969a0f441e1854909f2056c5a683d11cde0f241e180a1013604ac4a0893f10ba07fc2c3493f8a961524037839d077224fa4a0c54716922dcc74781e6927f151c4a0894509ba24fa57cc0510432028a4adc54709da2c0c5858af70972256a54acaf903fe2a525c2c37506de2e125cdc54717352e8e1e183d117452e761e1847c9737089c273495b895e256a0ffc21703fd2e3e5828b4780da151c1df80af168e0e625c5c02700ed2dfe0da84f896c30c8c1b9835a969b05740a88b08800739b400185ae968f))) (q (ReplayFast.packedGroup 6 0x1a41f48447080638de69a813d1895356604c82fd1ab138ce17887189ab3356400c8109022a38ba0edc1db0b5138762b586ac9ab3006408481150d8e3564707c56d0d9135666ac86a78ada1a9a6acce0f1ab131e600c800b0a52149c07c4ac19abe35fc09c8c808db3111c36c46cf804e01645608b8a8d8f00640848c790d8e3874363801902121a9407e809900ce01a417382f505ba36d40a280cb01c238cc2b586ce9c67174c2b586c28ba714c412c82b104de174c1474e1d9b3e36de16e83148d971b2c22386ce9b6b019c03484610295367e2b68d598aca1bc235fc5650da51af635f86c9056a1af235fc2b305621afa36cc06b00d235646db82d11b911b1e00c810918f21a9404c86c70aae0b8c16e82e105ea1b6263cc06700d204540a246d980da019c005806b0da21bb435c86c505d20abc6da8c7903a607cc39686571b3d1b1e35280190212044472a806700d205140a580cb01c2045423386ff0e2e1b4438586c50d8e0abc39786ec8d8f0fa435b85cf0c2a10141a187268d4b1b7436386a500ce01a470e814b08c21b6270ec6c70d4a0b7470e46c781320bf43634e318ab20c6a712cc7b027235ea363ce250d8e38be12683188db315ac36c4e258dba006408482cd1c39387e653813d188930a609b8139185138762b686d69c2704ec62c46c78dba1b5c363809905ea383e03382b31c26383c6bbcc79027235da709c0691aa2383e17482ed0dbd382e27d85010845380608283ef081a10c42198dab879a385a0c0c181030614926becafd05c6022260dc16f0ae10d7e19184af06bd2e8e6be81391ab51216240848518352e7e0b7818a973703941414b97879e0d9a5cac21703fa05d40f14b8f807a01725c2c5650ada266a5b8c04f16e12de62308aa387de2a8a5bac49909552dce308864896e3014c2174b61897215fa5aec04701ed2d5e0ed859296a72b0403944e1897213825a7c06b0442028a5a6c4d109910bee10d82fa96970c84003c0070b090d76025802483ab08bc1ae81d49693030c0884b05879a0d9a1e3c3c716092d1e12d82e104f9167e03883a50b3e050a5a1c467010a053a59ecb3d06352c0e22e8b02967b247c2494b3b9b560a246864b37892e12a2599c63f0c65214e24b8852965f11842464b1d81c209f2588c45d0ab52c2e22e840c81f702f409840f581f6003407a4b09899e156a582c32d1c512c0e249848d0636247c18a4b01894e2b5e318864886a72b5c1d14349869200441a94afd8152022a57cc045075a0c9c1a54af78ba209b257ac6290c0a0e8a578c60f0c6a129c280840095df13ac2634aed8a7a10da575c53d05492b9e1f7841095cb0fbc2074ae185b2156a56ec25b04fd2b6e0bf86b695b314f408282a495af19043004ad58a7a04142184ad181da0a02567c0e3081d17ae11085ea959718143144ac9848e13e2562c25705ad2afe121831295730f0c1f080a2956f12642604aa381da103a54fc22105f9167e302859e9533155c2ac83b6952b01140444a9188c2053a545c03901112a1e0618130818f031c0984a8182460422338c325085219c22bfc1ef02e215fa1cac4a3072929e62528524866311942ad432f86620cbc2924a7785c209ea539c45f076d29ae1e08e2894cf03dc232814a94c70fbc2064a6187d2115252ec16f1d2a39f40cf495b84b609ea4a2c04f014524fe26884cc89eb13d42ad4935892e12aa48fc21b00b521d607980fb017e09ea42ec4e3014520ae05d81108fc70ca41a74677853e0a64292467584523892069c07301a616642c94673899e1332338c3cd052519a612b82d28cc7118c207466189e2156a32fc09505f11976011834c8caf1334251819a8cab118c2ad465382f2066a328c0a500720172107c0bb0211082e10785570415187630e860a8c9b015c2c585c50469192e192834e8c6f134c10841d783de05c40eb432986560ca429245d38ba6171a154c03103ea3a8a150c2a10a320aa21adceb506b50d5600883548c4b19a431245d58cd21752318c6690c6d187e331861e8baf198c2eb45ad8cc616b22ccc6630b3115c633885708bf319c432645e98ce217e22f2c5e90bc917462f485d08b7b17a42de45a38bd2168a30ec6310c39185631886148c0f18c430345f78c6217da2d0c6310b41191632a864a8c87195432146058caa18122fac6550be918e632a86388aeb19dc2ba46418cee191231fc6770c7d18be31786528c43194431045d98ca21762003c673000d141e33085068c17197c28345fb8cba141a2bac6570a0d001e2ba80068ae315c400345f380d6390a2f8c0471c7517ae0358e3c8b77014c707439380da0e4a047c067011d022e033808a84ff14a413f42818a520a021cbc06d072d13262a384c8835301440d441eb80d607aa0f1c06b03c5079603581e483cf01ac0f345b980d6382a0f4c06b03d1103e293840e899b151c2664109809e0422087c04f021d044602781108113019c044408780ce021a046c06701190436027810c8217013c08544158a4e1052208c52708211036293840c8827149c20944cb8a8e132a263c547098d09f6294827c850714a4141427b8a5209ea096c069025904c6034813086cb014c1b2436780a60d9a2dbc1150be50d8619683608b6b014470045b380062a2a2d8c003150d16be0018a808b0f000c53b457d800629ca2bdc00314c1) (q (ReplayFast.packedGroup 6 0x19b226fc56b0ace1cca25bc2cb01f10ea62318ae48467005c0048527069e2ac204ec09f01260f8c2758d370b8201446668ce7095e0e6c04e80150466338c19184df096e12e40f58cd28467014466684f719ae0e6c04e801507520eac3308c2b0466078c66981f11d5a16545c545c1873613dc1d383b1075e198435a8c970467004c0f682e3026208cc65b8151194508ce02782330b82059c5c58c1d9842054c60e46b580a2013c0098ccb192a309435a82e3026205640a98d268d6b01446688ccf013a00540f184cb199207c425c86b4992f013c64b8c9b02a6330a64bc04f192e32fc0a98c98992f12bc04e804f002a0c8c26f84b70972079464b8153196934ce0138b5700e931266248d330276315a624c13d026e31226bbc04f009a046a6aec0131cc535662b5856f0dd5355e0c484ac9aa7005c00484d50699351624b84a69a870b6c123831a8deb005c004834e8de71bd421c84450de51bd637a843b0e211b063608b368d1b1a5c346843f0d2134e61f784329a6f027c04984d507c52d0e1718b429a570b847064d2985ea1ada34dc69b0d1a0d5c348461d8a72187472d4cb98a7a0cba653c0f701e23296232840c9927004400b801d0046380c2084c919c4e38a2317c3cf1c51076611281d889cf025c04a84e68bfb0c9c1c944df8716137c31785fc98a70fd419ac3350a49193e25784b902e6193c0d0491785c6052c48b8a90989f19143144c458c82171a620c5d10cde151261ec75f0e86033c3cf4c31802e0024614c49307ba0d32613c3ef0a7a1492611c3f106992c061a08af78932129a2e9c53d086113f627e84ff0ba5299e230848e8e6b0afc5a34725867e129a387c34115e11c1e303863a8e0314f421646fd89322c0425e46f185c6136404282108dbf126425486c195ee18f235fc33708211a0e34186858d0a1b72341c6c10d4e1afc34181bb0d721abc35d81b30132019c03486ff00e21c5c0948c3118860a2417e8c448d831a0c36046d18c62177a366c22d03f51afe36886838d061afa35dc45f0d991a0e0d981bb0d7615ac34186e50c5a159436f845d0e491b7e2b287250aca0264033801b00d21b3438080710de21bf2341c1bb0d7615ac37286df0c5a159439281bb0366159436687190e0204a404c8067003601a434146fd8352310c618828b18791bc609487188d0701c43418c31051606a461e46e78aca1c9236fc5590dbd1b9616e872e8c17182c371c61508011b8623383b88dbf06ec04c824d05fa0c4a341c06d00ce007400580691886355c1cf834b1aa506ee0dd86ab059a1a0a35dc5650d751b3626a86cc8db312a4369c6390b991aae16d806700d6091c35542ef84aa09ba0ddc1bb05dd1a9e16e8db48d0b159436f42ef859a1a22168c45d15c906ee16682c703760b7417741bb859a19fc00c82cd00160b1c07881ed00ce006c03486a705a21b4c0dd868503361a640c48c3a85a30b341638019001603c4353809900ce0b42351ccb30272308a168c2d105fa1a8a0ddc1f103e604f469581bb1a491b4e0338069183e07c40f98ca303763272366c06d00ce0f741dc46cb893212a2353c06b0d4e1b2c09c813b19691b2e353806700d6309c09b8c4e8d93026417e81268d8f019c0358069025201c415c8c4103de30fa361c49903a612fa35ecc91183a04e464946ad8932074c352c3870981174e201826f05eb174430b42ef80ce0064005806914ce051215cc06700d601a461d8d3703e234e20d9c6bd01321a9436381b305ea0bf417f80190212019c03580690d5a1abc36882590ba61b0c6a28c4505aa177c12882ef0196044c18c8bd7004e015c12185890d7217640f9827105711b0e09487168d831c842b387348ba7019c03485d28d7b06cc35846ad8d5a1aba358c6ed0ad21cd2356c11505dd0bd635281b305e91aae26b82108d4319142f042f58da20bc439a41b38d4a06cc35082f48d5318e425346a185ce156400c81090d420b3418a46a780ce01ac0348c3f1a5204f465046a18d521b4c17586c885eb1b1c31682f50366026417e801902120bbc2ac811506290bd617a8e0e8ba735dc6a842f58d8e1a9c04c82f503661b1c35285d30a62096400c810901fa01b40338069025231146ae82d50bbe1754308828f05661af4355845d08be1a8437186e101960fa41cf84048d57019c0348c450dce34bc09e8ca701d238ec37141b38d8e1a9404c8d5903661aac17e86cd1c660bbe03382ef0d4730a465c813b18a5174e2b686e48367356436386a50132019c03481b305ea1a8435186c902521b4c17585d28d431a84354c2e905e21bc2350c6a702520bbe03380690ba506ce00c81111ab22b9436386a5013206cc246846905fa1afc316812905de1a82316c5650d610bbe033806902520bbc38782f10ba7387c69742ef82520fa422484570c5a179454d86fc836700640888d5915ca1b1c35281b30d461b2c09486a0836700640888ae5021203f40d982c91c3a15ac38386c3019e0bbc2e946a180ce01a471b8cae8367048c71e82e706320c5416c86ad03661aa435086d8836701a40948ca505620a1c36084470366350a652c06700d234b4621813d19491ab603486ad0e0e1b0c09480cf0562329271ec1230a6209642b586ad02520b542ef85d5051e0ac471e86c28d430ac43508e3d85b20a0c0de831a95c314a45704e3b80ce) (ReplayFast.packedGroup 6 0x43c4158122884302a4046441d808e03e220dc6c50e4e1abc37f80cf06862ac21a5c34b1c2634d2200c45d081d0f8e29c852f0a6a294a1ebc9c9067e27aa1d7ca07068627a2061c027018503260648e62867302945454233807602ec08980f283430c942dd40ff8ede1d8c15887c881872d4c02b40b581860a5204fc4d109420e3c263409d88c20b8c64c4093808a021a014c4af0341005e027805101fe005c04e80b5013e0dd4686804d0af60dcc690836f1a36071c6898093187200a4065811b1a06070c09e80751a11027e027804d0af62f341b8836d17962f1c6a98093038e2e9c5e1809f075e1234027804d14be15ec0658e1b02362efc0e1813d178219f40fa82e30d01027e04f8bb88347118c209419f87d21002049c723012503fe119809d033e005c1b783750196013c026811b067203fc34882d10d1e1a4c1f484010c1a39340ac845681ff005c1ab809d033e0dd402881531ade08c42c18e8901fe068a1a5c13d026e312a19cc46908422dc4348423384661c7c05a85c10d3908ce2b58232833f005c0cf841d06721bd404fc09f00a6013c23c842e8673027419c804d0196013c08d869c8673005c0cf809d083a032c224833905a2159438643398196013c026811b0d21067e0268ca2816b013405a804f178a054c5ef40939aa6027c049800907620f8c6be83af0ab503560cd81cc816b005c1ba804f1af6054c68a407583ea05bc154807505fe164c2d68577173e067c1338285059d01d60fa8072802f014c2418d79002e071c6b94017813a014c2418d7907ae004c00b8135083602741eb848300a635e400b81350462162c2e2809300122cd4043401780a6013c68080b500a235b411885830b0a165c0b3802901aa0fec2428d87002e360419c81c31836359a00bc053002e00241a5839b076201d462b448580a6005c00483d306f20d3c26f448382a6013c02981511aba33ea20dc131189110662328ae487af0134029804f179235740ac8bd8876700bc09d80d4875f005c004845d19350dfe2a28595070101de0fa807684e705bc0cf41618c2e1744139409d813e024c00b8009185a058404e837f07660ebc1a5845d07c50ece029804d076630041bd8dca87670dd41b68bfe86ff02740b08c2d00a6013466e8c051ba21c6c1b78dcc813b30b404e846916e2005c009800906fe117c230845d06960f5c1d980f9059603ca1ebc7090e061124389437f82c230b404e846916e2027c049804f009a0f8c1d7837f0d1a0ece029804d177633ac1b78ce486ff30b42a5855502c2027c04983e31aba0ecc2338463075e0e6c04e846916e2013c02680130012309407c82c907ae0dfc20c8421179a0dbc68d44199ab21c421ebc6f30e121c0a1bfc053009a305c6c48c8b192a358a0b0cc2d013a11a45b88053002e004c0048be106fe12440b083d7083237d46c48379090637b434b840b0696119c25b441980a6013c379837b06fa37ac68e840b08361c0a0b0c46909222dc402681610de60dd41b8841906da1c0c2058c1082c3013c242837302c23482616c09d176e11a45b88bb9009e05840ab8d0297731bd421f84430e3d176e2ed857c976f11a424646f58e22112c389468d82361a321bfc053176e1bd41bf4bb780a601345dc8bb697c3014c6168be106ea30c61b98dd497c3374438ec37d1b9d12162348b71009e01345f38c19179a120c210871087af11a45b88053009e01345f18c17090a2f2420d8710813b02741eb8be10e3a0dcc1b78375186232d46f984891be130c65f0871d06ea0dbc0278c311b0a054c68d4c3198620f5a65bc18904e61b4c256471d813a0f5c5f080530e3a32f41bd837d196e37aa65ec0531bea0de465b8dec8e3b013c029871d1a3e054c6c4471d97c20dec1eb809d0e3a12246188cbc997f14f47004cbd80a6013c6c081531a311c26221843b0e112d5e01581f516ae2e2a38ec0531bf20dec1be8def0e3a37da5f0c3d7013a014c0268be1197a305c60a8377196e303a65ec04d197a30641b58cb7182532f6026837106da304465bc493196b005c004840b1937117c1a54c2d80a601346008c0506e2300a5f0cc2d196a326c027804d196e2f1c0a98be0996f0134029804f06da2f240a98be2996b013c0268bcd1947054c5f34c9b802e00241a64c9989ae156a64bc2cd01e130b61ee83d6976b07c40fa8bea976307cc5fc4723802e0024293834e8e3b123438dc01700120ebc205834a8e0b004c00485290a4e03da34dce0b0961137e6c083731b050f5e26f82338e3e1594391409d813a014c0268bb704660dfe674837d19d508ce0268053013a2edc5598ced009e0f5c049800904661224675811b06f633846ae837f076235f4330437f80a632ac65e8145176a30b2119c4df013a0f4c0268053176e027c049871f07c61c6c38e823306f611242218ce10e0a1c441d78ae484671c7c29685450cd619942fa861906fe0cdc1a0870508c6104c1f283ef1cb61c4204ecbb106de1a6c37a8233009a0f5c04e46f586ea0dcc677469b97620dbc1ba86f5009e013408d869a992b04e469946f585a21bd46724bb5827219f25d8c4df176235dc0268c9506da2ed434b82d10de932560268bba976335dc026804f17622eec20e869097732eec1b88bb89857147c28a8432984b004c00480f701e61ad62948d2a8b830b346ac45958bee)))) (q (q (ReplayFast.packedGroup 6 0x134c17185471dab11842ad4ed389a6151c2308e2a9da31e8c3c7843b0f5d3b3e4b9844313153b2e76587a093e30f74249474b93e20ac443547498e9611243a44ecd92d2110c4be4ecb8f1a10ec3d64ec9821210ca763ceb7105d3b1624c87249d870f6c23e4e699cd2116a760c53314393afe2b488c69d7b217c0c488be9d770c941b244bd893212f237bc0170ded3ae63338544858f0b1c3974eb784aa39da75ace9304f537561a18dd49d6320b42b488669d5f273c756c56912e13aae73c81fa9d5311842494e81812e11f26eac3411345313e627845a8ebf37543af44b79d0209b221bc4b7086d3a96120831a9d4712f462784589d3f0d142094e9b85822c6274cc98d055e242a74bcb75070e18cc72684589d2706440cb80249d23121c5904e8f8a7a0b1472e4e8d89aa0ef25e6cbcd033d19263248e7a9d130624424467d859619f2734ce6916e93a0e71385c69b030f946c04e818da62dd223ac3c308e916062c086329cff12542554e7d88ca298a3d2c46d08de1e9273dc499097d07e60c48d5703f239e62de863c9cef062436f4e75880a2f3457b43a1870e0e82737c1891a3d39a672686329ccb0d0c0cf8e43979a12b271eca270aca37da23cc43108660f3423c4e3b808203da71cc53907ce182a3ccc7990f09387e70f87889c6f0fd42924e33870a0cdc1db4e279c9a115a70fc43b0f4d1e6621f87989c270cf47204e0d82ea3832707c2c315b138261d086058c0a184a500c3e908b527c615a88dc9117111c224878890e3222c159887092ff280422589ae914f243c22288f2913327c44bf46938d26226c45b844511551a4e44c86930896225244cc8990892229a4f8c44b12d12406480844911e126fe3db89b18f1a11143d047539c261d4c3ab82b30ec126a64c589731cb6266a435c8ab110a0acc43549a79c12383a21cc9a90872269c70f49a9935226c44df49a993e227fc22189a8936310f422489b09c371e3c2b2878c9c27384c70d8780937f26fc21d8a149c3f27d421f89ac8f0f14ac298852d12351106220844b0f0d38763c484430f4d14be298852f11bd10de71c8109086d386e15a82af0ed9384e15882b50ecd24de49b83ba9c1f243c15789909c1b085c0f24e0b81c6053a704c2b1056a238a149c3cf0525380611f81cc941b11b45064df98a0609c26fbca250ace28da6f9c041014e021a6f7c47108da28526f3c45d091d3756158876a942711c45094dcf8aca1f5a6e6ce090a89372e19380490699360e4bd8071105d360619b840c9afb0abc40c4d798096011c2094ac989ae2b226bbc24504291b8e1f3834116021b8c31d4d7387d20f9c50741a9835207326b7c56b147535b64e78d678ace26fa64dc6f51935299e5338cd09ac729342b489949ab30efc6ac4d5d80960d3a520c56d12f5207e40f8565148135661ee83889aa704ec1d14d378916309a699c341019e333c5ba4ccb999618ea695c24d1a4f0b3418d4d21914615944504d1f84aa09b2651c709194534765808880800b093c0024d1b87461c1c2554d1987461c1c57b4d0d87a6136c27c4d098086023a680c24d09f133be12a82b104d933b63eb85650fa90cd6199833499d7219c2b3885499d3127c26e84bc8deb15ac37a4ce78aca22f2384c56b0e11338e2e8827099c30d0c57b49ef84aa09c24f0c9e10ace27ba66eca4d0ace28e266bc0430111334e369827099a332f45e0c56d1781333e31d863d0ba21854282c50504e13336122820c8a0b14142024ccb8c2a101a664c52f13151c3638685670ad6282a661c343094d29062b38a40997b20442b487ea996b25e42b489ee994720442b388009937231c2b388b6974f0efc5d34c99868638fa64acde71bca0dac6ef4c8b845213e262bc24509f12f8616d8be0989718c45ba4937926e0efc1de459580da00940788594941b11bc5064c49864e1032324c649187318c457b4a35946a15a42b2898c946b263c2b68a36835728d409481aa94df04a4562480394de15a44014a6f930a15b450548c588be23122c8ca6f0b21309e6138c2d8ad615b42b28992984f309c2b4856f1489309e4d0856713212ffe5ff8c258ada1a3a5ffc8c70ad222425f0c24304292f7e1fa802497b310145e6c6150c752f2e1e5822303d6008c49b4bc98cce1724307826f0a0a100a5e3c0cf0e8d269e220844b134d2f161fb852495af126456b8b00978315943f64bbf87ee041c5764bbb8a12156a5dcc3d9174f0f2c27c410f821e04825cfc04704292dc62b4856d12c905fe562817f14592b5e56b84c08d2f1a5c45c856911152d4e3088404966b0d047204b1d85620bba462c3dd091d1cc639888c4951725542b289529393111422389c2922f174435b416182c2101a401c56513051cd6456856511551c8e2b289968e3f091c38f417b82f6087c0f5471f85b60c5a38dc0bd01f110e62228447087226d2389c44508721e1a388c7f90aca1fda386c9ff0aca2802384c56510051c0e45b86f58aca22e2379c5650ec51a5e2b786908d271114223889a8d232244347c56511251a362308916876702dc1d94077806201da340c527184d19f61708b1c8b8302a46be457b8026398c027804d0af605641ce45bb81c21cd22dcc21f0b71165e021819a8b2b0c9c2094593869a10322c2c3d109bf088c05144b787920e22242c18903f1120e29182a6821f) (q (ReplayFast.packedGroup 6 0x8bc2e185ad0062075c0b881d50316063425d850b0da2129a0bec17d02f207322f5c1810be5043e14f842b021d171609c802717ba0dd46a680570b16171411781f103ea351c2f58d3c97bb009c09c8d4f00ae162c2e28cf688a304d407d83c3009204e409080f10042054c714845097af117409a85271e4e019409c844d0cc12f5618684f486233c9c1888bd68d7b1174096840e86230444793813d027204d4032845d06220b4420781a1025a18866558bb306ea32ba188c13501f60c422a4c15519f10c46024852708ba3c9c0888065026a04e42268311062e0b6464b80bb1c32054c228cbbd19fa0dd467d4311862213d2226c12f07390446088844d01d2386a226c4510aae3c9c22e8111091a04e4032847f07f6054c2a48317063616dc5ea8bbd19fa1af42c48621089a105c5ce4bd588a2155c2a4831b0222012409a80bd192d152679384510aae152422e852709e9188e166812085370bcc14d894488a311740328139022204d429380fb073a156c793847f07f6114435e85890c42188c226841717a92f5e27b831897ab11747a2462382723522228c45108ba019409c8111026a149c07d839d0ab60554311423d847a016a311cbdd17ae0c2c2a18bd488a311740328139022204d429380fb073a156c17f847f07f6352422886230c4217142c481550d7a2f5c1868bd3045e3d0e0f881f517a217ac5e74d4985fe2f7401380590b1617140aa8d5f061a353c67bc22f03e207d46a485eb1a7d1af601380588223100403280c505a204f409a806f07e604b40a9810b0d790316168845d0246046c20782c3018a044267ac0710e9d187e006861e9607096416a429b813611f214bc29b052e0c620eac17103de075230fc0210699113e011802104ca0ca2032c04d08ba0194166844f00d22c0c16e8a8701f63d0a227c15108ba01947a48ae50226105c0a982cd05fe11fc1fd8cfd19ee093467a82350b86187c2a1844e9e9711744f84f4988ba3d1e2498f45973a1232032c06509253d0e166811c9c6b00ec71a4abf85b62afa7a0c6510399051e26b8146821b02ec08648699e82236c15a88689e830acc15888829e7f033c1774f33820a048241dcf33107504ce025813303353cf616e8d2a9e77012c0cd4f399dd2009406b827c9e6f032c2004f3581da2d1a799c56510793cc61e483929e5f380c2064f2d839e19a2795cba709c6131a794c4e3099139162ac840e87570b641d54bcb87ee10ca315c2c306310eae15d895a86b318ac22b421f9232266415788be805b02b4026802c83cf01ac10f80a283070c8c1ac40d583ce078c0c184c6802b02a41df83ab011200441c9400980a201340048015049a0352146c28d1b9115ee2328e44802715ec009855b159f0b74098427384ae15d2003c00700b107460c081ea82df05bc0e88272858f0b6416344c588ca2b3a1adc4c5179500a6257835b00513c9e22e84929e4b00ec02e4f2385be064c13d4f21819e1ada78fc2df0ab53c76082811e84730854109823903d53c6e033806d07753c3e1e38a6b076d2f1608384331dea10c2470cee51789222678788ed0562224a437c86f11c2222278cc101054d238615888e090df0ad4159886e9e2f24844d082af118d0296052808a9e233c445ff4301860237141838d7e9e2b15944b64f1383a619a2788c5650ada0ac44764871934e21c2453c69311320abc4534f0f85660ad443c474b8e9621aa768c5210a2a0a92765cecb0aca3b42760c52b1d813c36224843d136d3c2e16e8a909dff0fa42024daf8ad236bc401476585d61d92477c0630161229e47788a69dbb0fcc731446f9bde11bc5124ecd9dba268271bc53d1c6d287e1f18a1e8477084c10a823b03d536ce07181450192103a6d7c971087626226cec4e5099107de0e981f69b2f3b3421e844912d517fe2b2856d0f0515f62ff857c9b230d5c5104c699b5e36440fa8c6898eb01b477f4c6f98de36cc63a81f31b3931be6cb81ef03ea31ba6cbcc6503e2365a784c57d0bfe049a10bc21703cd235646a814a9e0f085c0f14f0583a60b4a781c17503d13c06090810505f93bfe19380249dfb0c9c5d383929ac336140a88d609dcf029c7734efb844207aa77cc5650f4d3bde461881286670ccc1c9490182160a9a477c901089623ba760c3e31d812bf61ee8afc9deb0f347144eef9dde219a76ec96505d22482478cba7071123be47788f1088e23ca507cedd141d3bce1928c909c3b24bc0e9899e95032a0408c444188823872778c2a7018a1492461c87d03a6230a777ca5503a625925e2c53d17893bb626684e503c53bae419844710613ba612e825f00493b961308ee49dcf139c27c4855906a215422288449dcb098c01247899ca6049a3c2c785088e1e22507c92d05e223aa237c46f141d3b8e4b084dd12b9396e076828292ff14f41fb82630a491ec61f584711cb51e9e3d887a712fd3b8629e8e5c8dc302143704dc1820a0a826bac523054525b63c187c9056a1d8a453c8a71209226644c8971130611144c8489991321124223896c8f63273c505844514891e9e224844713810c166e48dc1060a35ea180c301060635d23d2c2e90eed1e663d287b108e21e9a389c7130f313b7e3da846b0f5d237649182f111b93b7617682eb11ad3b6e05f80c10a493b6626985470ab5233e12b8255119d287e2968a1e9daf) (ReplayFast.packedGroup 6 0x33c3a2486b8f0220ae2b487c8900306740e647ef8a523c523f3c6ab0d051f4e2b285290ec51f2e2b2898a8f3300a413581bf16451d2e1b98b908e872c8427b8b128e831594502462d874a1c1c25643ff8a0609b2014c74100520ffc31685650e8200a41ff862d08921e3a316c52713621eb42a887b70c5a124c29383dd069213ac5c4462d8f9218b434ec5690f0118b626d81110d3a14342a7824d09f218b41f08b4f0f82132426e87c48e8300a429387a30a4e15943d0456f909a129a1b3c1890d8108fe1bd837d1701026e1d8834880a70ec454a40298aa634ac3a0856f0aa20d9c029809b0222028c014848c83071d2c4358905055e260a088c55108e60f6c24540298e8200a408881830aa208662758492822314342a78d9c805300a410c823f06ce1d0423980cb0aa214342a985270a9e14a411184f907ba0d243a184291cd605240c184c703ba07841c98015002204440cd8cbd0f961d2c3cc87ee8f970ffc2248aa116aa2c5c0fa87ca8307032c2a885530e8208fc2a784f90e8639ac0a483dd03060ab40918339022233420c1c23f0a9e13e41b387411ab2032c2a885530e8639ac0a484290a4e0f741a481830f3215942938529135a226c06787f08bcf15b46cb436786ce15942938dae86cf149c5108f0d13ed08662848511034e0862014c7410a4e153c17b82c50bce1f4c17c80a1047e0884112822906ce13e45958b6d16ca0f741a480288fa71d0417b82c50bce1424288854f05f2207411f822504520a9c27c81010196154c2a78529024601840e2820d15fa2a442f7813102221fec15a87d28bcf14242888e5d0b1b089417c4183829a1d0429387e70f3226bc1ff8b7d16f62d8c0c181cb0bce29ec2c682308fcf154429389f106911e663cc8b7b16c60dd40e58a7a8f330db41bd8b65039629fa3a1c11b039604723a0cc270aa634aa014cb3f00522d8a04dc5090a1e007404d8e29086604140d9456f8ade1544725473f8a52149c349885503121cde50189c9147115be39b856e8da31124368456f80c6032c09185290a4e1a4c2a885530ade27fc51c83ff019e20040a7807b00fa070c42a834903122c5a2b7c5270aa634ac2b788988e770b1478e4739937a27244d547378a4e154c695856d11311b4622589fc8d7b00fc32546718a4e192a32ec7b70ace1f22316c5531689188e3b081890f75188629387a080a71424287804f00a610ca2fec569144117be293852912fa221c06787e68bd71e6476f87b88b8b0e1c75145ad84ae16a60e982d68663149c17183308b4f149c1538ef10d02042a2d2c2e705a51666007865c8b03010404744f191c2009225dc3ef08ff14f40828432814b1194797403980720292228c3ef15a90ece1f484990686129c1c38580863f0b4422e8311809210320edc2f104b20b4a039c1db00e604ec696430b88ca104a11ec2bd12b507fe1ee8a7283b704f403941d98e7e1d14159873a82fb15943c141738a2e35d20b5c99b12520bc4473416783a624c41c3893282c70f041b3411182222b4c09e8a8e822304ec09b8a92821f043c09d813718a9043e623813d1a6104266178caf0272330205ccca9027232ea039cc51026e310a014c36d063e05cc01440658e4e1ae40c486c4806301941268f0900ca04440be810905fe11fc0b585a90b4e059c0b181db047a0764188852708ba169410180fb006209340248ae11c5601cc31180f10e6e007c79d806f18de02e45f683751b3102e60f88bb506ea364a039c31108ba149c7158ae100ca04440be810905fe11fc0b585a90b4e059c0b181db047a07642d2820301f600c41268049066e01cc15682cd01e21cf439c801f145a078c0f485cd0446131c31c8e7f0e8501ce090831901e2007c2f94031849a00c403981ed03fe0ecc087830b17a62ff45fd85b901720c8c60d8bf68767344c5e183751a210d7e00e834c862311742788492853715943de41d988ba01bc0ec423d88ba3864249422f8c5a1aba0edc10900ca188c088845d00de1d040ecc2dd11a9058e22e817d09260e9c6e5410f8062015a084c45d02fa124c088806500de0bfc23f816b0b52169c2f7820302ce0424708810e821302ec024811502120aec0788e6b03a9043e22e8493091a02ec024810f062a0b7416c80f10632013c1e1847d020a06cc11e410f88ba124c0b1848d017619c402783c30812012429381d905ba0b6416d830d01e2043c2f581db045e0bcc11482251056113c20b802502f22bec185829b17e10c2e01881ff176201ca14dcbe917ea0d7c5f7422f891a013c24983c301463c0474041db81221a0c082829a83b31174249852703b5058e2a6812703b216dc0b1831a83b713d418d41d585ba052a0bec065022201bc785817d07f611fc17f815303b603140b585a90b320ecc35e81d51779076e23f82ff02fa00bc08881db02d505f622e817d0925075e1e485fc82fb0194088806f1e1603143a0806f1e161af4168806502a205f20eac2d108ba103c1f9810a831b1174246417d83421882088c135027204f4793811102fa0b440d0818d0d7a32bc1ba8caa831b05f40328135027204f435e8bb283170cac1a6417d8a4e1174793811100ca04d409c844d062212345ea840900920b9c17f833701f62f5c16c82db061611440278671017603c42e28bd31e86043c2f58bd102fa31d45ed8f3b179e))) (q (ReplayFast.packedGroup 6 0xb3c712416598220b8c16f80f5025e1d5416f82e30e7a1d74094812f05b634d43bd81650ead1dee06781650ef51d763cd80cf0eb91d566608151195d1cf639e87549827304c69a4c1587de2c2a609c15319f9304617182db19a1303e2b68bf897fb34a432d4bfb8ab212325fcc7a10e8a033c3b047738bba0b5a39ec73d019e1dca5fbc1b502f6082a434c869114225e415788fc85eb101c17a8b8091a30bd413847a58f4a23420e8c5190a22147429181d097eb159c5104bf188de28da5f7c0d901ce00925f6c2cd1cbd2fae2678f2a83330b7c0cc4be988c63a7a5efc1131c6907fe26a81fe828f091c0a341e780a2079a5eec4d717c10c7e1f7831e80a702a40294bdb88ba105220dc52908352f5e1318ef084730b6c11c4bd5899e3bb25e9c4d704752ee62308db2943f14ac50f44df89aa2ee20d0c36103420ee21e7c4c7099a0f3c26f486f90de3a6445949bd808e395a241c5170905222e4de888b06ea0dc41b68c10937b26f45e9837b06ee30525e9cdeb06fa303a4dec9bd1bd92f1e24b843d178d2f460748ae4979f135c1984bc7978638fa59ec46105ba2cf46db4b118a4e2c425e1c6a90c252ef624b84b0937b26f46fa4bb5819e101a5d8c0cf027d2eb625486d317012eae51b8129102122264448f16857f0afc79c80e51cb11e764c280cf0fd91c4e3898e1f0f392c26231840c8fa72c243e98c34975310cc05d8ec89703095c1384b6d807204625a2c1890c6a1724595cdf909512c860c486350b920ffe1ff84a88f9b09044ad4673872a19ca009c3d104522c845958e5305ba004c03487cd1d491c16161831a8433092c18d401384522c845958e5305ba053c1e8821908f60bf438284e900251c1602885110e0a0b0c770421996420862595c1d505f12c862308a7c9627125c29c85068d3714e430c863f0d352c2603787d31a0a07d46874afd801e007c0794161819e058257cc0450fc50efe1df839295e7052c020814895d70d0c73a4ae181822f7a350c2c5034e0bcc6e0468388e612441e0842e897f0b2c22e80e9081e148c1f883f30d050b4e25f86a105a5278e0208088916f15ac4f1487190e222da4d3c46f148922de4d388b6813f008c0f181e90446027a56dceab095128c6518854495ab13547024ad389ae06546bb4ad18a8e2c2242ec4e510b9068e1a381a2952f096c15f80e504fd2a5612d82bf15b12a4e1718148951f096c15f8ee0946314ac2968a3094e70b7c0c9823c9473008400880f093ff156418a49c98a2e148c15249bf83a631a24dec88b06f2305a0c5c4cf0316131a4d8c257031216b40e98485027609c24c8c5291e3d260e1b18f2c92fb0b84568495f887a3262140c125158906660cc80ef05011dc61dd876f8152021a373c6e70ede0bb4178877092b70b7418b4931983a30840a88930843b0c9431740af815e087454b49338aca37ba1aec32906b924c67358c1e92532b6c285488b9116304c1b98df091170dac1b78c188f0b26fc3c2888b08961e72472c27b1cb2011c079405789ae091402b48d39936033c651416b82d6257c174891a91a324544cb82e912b11e963d288e505e2249a3d2c2ed05d623423c1c16b05da0bac469476f8dce1e943c146e78dce1dba471ca0f1d99238667588998aca1fbe2b588568fa71f4c0f981ef186d1f4e61981f11a0d1e664c187eb019e2242370c6e10f451d9e7728aea860b0c04182474b8e962e823b2c04101f1160e2c182128e53011433846e78eca1d9a370cbc70ec51b6e0568f248d47241c4a582e913091a0e749827e8c6f0f9c21e84028697074c036806700d601a40388c6d187e0e1c09486da82130d2c08446218ad61b9a2c1c00b0036160a2f7c5650e51165e033806b0c6d160e122819a893b01c41d2435185b61a0a19dc6a3193909966268d25027632ca103c20704ca2ea40f78bac84cb07c40f98bec837706ec132431d80da01ac3394265957e1a0a0ddc2c10375081e5d58beb03ea2fe20b6c02300420992068c213014e022202bc2df03260832003c0570aa6032c156831b040e0c7415a8029000e09ac15880d10bde149c4be898712d60d045918b830aa615440a780430a4e14a41a4834f1686008c2cb40d18aa60ab418d816d01a215ac471431d840e09ac00382ad019615442a985270a9e14a418e8057063626244ca898302da033c4c887eb029e25c41a080d10676010c1a88b8115f20d3c01185970dc20d221a8c5530aa2053c18d89710a520f544bc8b430b2e071400f8a8086773a445794057800e015c15680cb0675015e02b8206863b081c02b831d01960ab4003833b837a048a18ec0291131081e0b68529193505b62a8849281a314242888e5d020a06e408c40cd8aca2272003c007055a154c066831b0fdd03363cc87d3000d015e13580291645001e01485290ec209ac47080cd00ae001c0df8b20819b06f45914057837e29a2003c5290ec209ac47085530196154429487610c42053c29387a1019a03443dd802900ae0de419d8343000e1e540b68b430b2e2c8a02bc5290ec2149c3d080d100ae160c116855301961544310814f00de03343dd831d0ae21274494874f1686081c1a48b16863b08b42a98551029e01bc3dd8527063a126c494874f1686081c03f8351162d24a60fd8e79095523862a982ad00520c6c3c08899960e0c1c5ac46218c42) (q (ReplayFast.packedGroup 6 0x28e00480a2804b002401248d18012380a464c1bf09f121365b98404906713644c8481d8842023405384f88fc3259c4af896a8cb70624067865b0c26185c31c85d116551f6622f89f083ef07dc365479b89b2021410941f783ee18f237ec3870df91dee17382d48ecf04a40388c3a8ecb26b46ea89c28ebb14941cac00907291d5e0048eb48df70b2416c83148def1354239405185ba0c6a00bc0ed12fa148c2074009802e0ab40288d43058e002200bc0170dee159437d47558a4610022e0c523082505160a485c102891cf617180850e67136410a46eb8c261aa624b86a880a3014437546ef89ae2642375c6eb0aca1bba392c6330c7a0d8c2de85d113611bb616c8d2a8dab2d245b6433b88ca1052132c5651add04f619d8265027a04dc61d46cf8aa60c6a0fbc5bd03ed195603889308c9f0004093461d976a033c46844f19c6e13c22e5cbef0821034e2308a92805f00bc06945c585b60c6a2a4c3e109f1056e0ad815902a6057c697415b8a9205440ad8cfe8a93152467945ab8b7239c4151458580d616122c6cd9518c607c46cd4571942628ea25cc4a109462fba239c5270ca90cae1958e2286bf1124223883281a702dc09d80d286670b7c0c98282864311043c64303857a2d1a155c3431996330a049c3b901260eda137c253092e21320ebc1d71c22122a129c4970e49082621f83eb08d618720d9c3570a72155c319863b0c7e17dc5de8d0d1bf906b61a08bc3080d005616d8015184d04b662086b680ef01dc7508ea6822f0fbc57284bb17de0c94206404f9dca00942518680809b002c1af401585c60b7c16d804d002a15b4027410387960e4a027c0cb05a22ffc2b48a0b019e204200ac015009a094c174825905c60b7c0818ebf055e09bc2e38363009e2c0a081c56d0099005602680150ad215b449040518ad215b43994015802a0c842ac82df05c60414083830305a20b6c246825304120b7c1718105020e0c0c1688332802b005412982e305b628d40948cd0802b14f417182df05b6005469c81b30a7a0054219852305b610bc081805105560be4114881d08e612e41ee811705c604b469c82df01ea06b46588c9f195632843278cac835b005429e8d390665040e29e84331392040c17c4051802a10bc239853d086612e41f0824503ce069c0288ab9035a082e033820a8973148c16d855709060aac0db89c889070be410d8c8a802b156424982e3002a14f4097844f05be0b6c0f683dd07c2386408b8c1514d6004416785c1036601741998cad19522ecc498837b073e1b3a227c559078239820d9c2c503650d663fc84490fe506ce0d9826301650826234896d0e8e1ed43d182090ec50cce02682e305be303a190c56900990c0e07a831f01e10b3e010801101f1094e5b8804c820714f408141b3820a0474799803b01f102ce0598ad8809b0b8c16f82db0aa615340d9831f05a23054190825306061b5436b82cf00990c0e190854d0aa6156416d82df05c606cc18182530a860052181cc15066e0b4418f87eb131a1bb44d086eb02520b3c24688eb141e11a454d81710bbe140431884a71329094e2a682db03660c0c19082530aa6156416f82e305a2032c60a831f0aae09bc2e38363165a0d643f5898d0dda0cca1acc26f0b8e0d8c72685650fda263c0948ac5091a124c0e784691c22116422b84cd0a02267c25c85c507ba25ea129c25304aa095c34088c88667268437581290a16283c167c97f0d0203c41678ee486430c840d9432b9dea30aa190cc15063e15641958c2886070b7c16d8690859f0c9425d41b383662fea11bc1291e42172c5d841b3802a0b6c0d98985134211244b941b385b628d416d81b307d2200a0d9c2db100606cc0b2846905c60b7c16d8cd10aca04a43cc83dd08ae25c44bc8627067a2d4a104c12907d23a0c35b420582520fa40b841b385b62ca20b8c359160505962ac8492822f10d41998432820710cc4e48225090500562ac8015092502fe025864a809f15a45d5404d919221ec158892c802b00541718165025e013c02640b38b1a3b82027c10518250136171812f002a0b6c17b8d5f02aa34d200ac559002a123201bc18f032a009200ac04f02ca0134059815105c60b7c0f68c59002a081410480531b1635c46b48d8502e200dc19080bf02062f7c0ac8d02820735ec66080b71ce615c42d540bf8242048c081876481670134027816505c60b7c05f811702a231646608015040a08243b280531b1635c46b480b31b0a05c40158b4b1d29045e02a82db0196046c08282f702a2030e0ad8d7e817f05940ac815117ce045c681404d88e6013c0b281ed009a0544037812502b2340c08b811517ce0424061404d85c60b7c16d81b3023a0484026803b015a03e400c8021017e028c181853d1d161d9a0d9c2df05c60b6c08282f70366222411b873d1afd08de09c8cd0836705446bd404f82ca0b8c16f82db0aa615341f782d1031a305406c8053059e013c082842b0366113c5f789bd0302082c11b805a859f305416782d086070564181473d8aca283a181c2f71a2e34546818889060604e43f082f10fb10b3e1678e1909760bdc39e42cf81f6304a0b2c2e305be059418f82d101e202ec05e8c1302ca0b8c16f8c1105b60b3a39ec15b02b2345a167cc150ab2124c70c8c150926014c168831f01e202ec69c853d0ea6) (ReplayFast.packedGroup 6 0x1c8c262c4990add0cee1f286be81c317fc616846106760ab426280e105c205245a4811c898b3c4419d43fb88861b8a19dcc2d0a620cec1fd84c51b2e151433386350c1e19bc170852909aa21cc76a44c58bfe30b419d84c50a620fec6cb85450cce18d4307866f118a11a45a1882907ce199430c8565135119be1fd896f16021f82262c3fb0a62032c0708d970a8a199c31a85c905de3474446433b985a11842ff85310cde13141708149024a0cec4428d970a8a248c413866704b21dca442c2e11b6a12fa262c5ff185a13140648d96898b14c4337833b0a8a199c2e480c918350cee5a1833b1b2e3734442433b88c20b8c0a7807f16861314611833a910b25a44c0466f8a62032c07180e1110a0bbc2e8866f1b2e15124b7c981130e25bc709897692d325d47628968985315945ff8ec70e4520a644388291d6e261a1fec3fd15ed21ee12a887a86ff0d5c1bf4c2184da13fc2a2424980e231ea0e8c4d7012a09240e8820c904f248c0e9882690f7096443d4c1f8aca25ea60ecc15184d306e4c088271cde221260cc24509ae083410a85b51e81200602a8800982f135c16f8be9962221ce17b81268d07148c341413f8b7604fa42ac26519b920fe1f88be880eb009c03a441b98f2106a10fc873043d0d7e42a8eeb06be112c41f4c138022020c024893697ef010401d8bf703991e461a0833f0f21304629183f307e2259c13f4c0f88921e8a49ec341067e24f23bec4430ef92fee1708e5a97df15944db49f781320be24dbc9f7136e10f44d749f7888611244fb468384ba1a0c0d1897097c30fc43ab40bd88c23c2c05e81d48c6f261c31b89809547119455145a984b216a25efc0e905a12f5e0678636941b0b6c1218d2691cf048c05d81208ae328342b8478385c601fc569416b8f0605aa447c023072d21ce43982b10566223a439c8e7056a21ca5e2ce1d105d2f0e291825f1d91111e4888447120d1f3604a809705fa1f325dec50109551f2e2b687ca977315b42b288ec8c0b18141d1405380a608525d9c2d1176328e449d4bab89b211ca36ac46505ba3954071814f0daa05223bfc2b30efd2dce1f0867496db049403781d496a703d44984161867a05824f9c5650ad6244233ec443089227ca09fc2cb0a5219f417080e10a3a04fa5a7c2b1056622325a5cedb01e50fde1fb8a9096530b044e44b1d8486014218ac31b062a123448f8492960715b46c18bc0928b0f841ed8944957b17ac55e4af98162217255ecd2302b23592548c53d17890f661ef83d901451c8e2b6872291cb096c472897f9c9225fa540c00d0115288e2b2856b147d284e16e8e0a8ae315c451149cd95e6022c0ea40d581aa132a4dcc80710b601c44f349b380820852341c0ef0d050d1e2318347081e10341a28a0a868f118c1f888d114160d1c20a49ab876e2be41dc496b936610f44d543118622103a49dc31f069a305247ac8e9024d1bee15d8f348ddf151c02746ed94261ada341c0dd004917561318f188b3b22f415a89968b37159440342d997ae2402164c197152d05c607e89cf11e6059c0b88d670fe224e44e789c3059226e412c82f102522a6c2f185a1006226d423883eb1ca100c61688c15019600c2164c7f1135a0b244dc42d7855a350a164c2590a6e04a41f48a9b0bbe189424b89c6851f0d8c334417181fa059c16e8d2b0f19059e07e8eae827f097c54040fd81fa04fc59482b10aca0b1c44e413f81fa159447a82b312e503f62b28b29165e1f9c548893b01fa2af4293893b04b21fcc22e813f05ce05c44db82d116963054065848d137611a409380310b3a166c1288e4d06c62c7422c82d7113a0b643778ad115aa20dc0b389cc82e304fc17387f3138a24ec3c7818d0dda11a438f889d137620dc09483eb1d0639ba09fc7f3127605c41688b4b182a032c58185e30b4200c609f8031028505c649d87f3136e063423489bb02520fac0b840fd957a26bc3f989c50a622d3c21e878f136e1f644d2834301fa0b9c37d871f113a20dc0678cb681fb2d2c12c8b030bbe09442ea8f3f051e227407e82d905921a0c4b54b4f969e0b9c1268a930f1d2d3e3f985311d7217745818b4b825226ea5a3c56515792a4659785651e7a1e3a540ca91013a2b5401c8a80965f15945974b3d89ae0b8c6664b2f8ada25ca595c2431e822f82419c45f10652ca62b288f495c315944e249c98d4e27245974ad988c213060a48e6b023912160c081e8873f12642ef85e10c620e3432284ab090a0e7c26046ad82520fac3564ab984aa1b022bdc5270af52a4e166831894770f9479b46ad989e1ab2509c1291d05283e468840e8607398c0ea40ed81da0c0a00bc46501da005c19d84010096308a3cdcc4b0bbd0516171879a819311945dc84c501c60cec2498045076203240a2461d814e02322c2c4ab0a061872004c0090b0913c600484f08b9700242e544b9801212e208bc009022d013e004804e937b00244de4037801200da505c00917dd0f3e00483ce857f002415f49c980122cf2002c009000919ce0048672897f002425f49b180122b823e6c0090f992176004885c9323002474e435d80120d72057c009015d029600480a492fb002463a497180123ba24b5c0091d49259e0048e928b2b00242ca495f80122d3a490c009157119d60048674923f002448f405b8012016a120c0090481))))) (q (q (q (ReplayFast.packedGroup 6 0x1d54344863b0c2a10141f487b284bf118412f8277086f398c0a4427b858e0bdc0138b0908c214a456880e1027e09ec5fd85230a3a146404e8ad5090a238c21b84e98692059c7658682886f009c584846104f614745fd8519058e14a456880e111c62b5476a809d0a460bdc09f84370eaa200c13d85230a52147428c848517f60b1c070834902ce37546d08db91bb613a4279868b16c2370a368cdb91b4207cc63f46958db6124a345cde11b7a0d04326467f9dc62592258c49709622ccc254464d94121ba44a444a78942027e04f89a68613128455d425d838a222a0d4c7390da21cda086c1c5024103964cc856914a5015e2b28eac804f009c791851d161220cc58480271e4609740c9810d048a039426b8057042a077419c81a881a3034410642e9894e19fc501402796120b1c17b8529004e0a0e0938ad4804f0b1c01387231ac5009e1638167021a2c2434a83490d16023c17b82e90506200c1a08c7f1b8e07140df8c071b86009c184864c85070bdc34a834902ce0ba414180fb100633441a08b0085d3059c0b582eb05da0ba41a08bcd14691d560708d628e1f15a452646a39dde33442b4882d00e225e2176c8e308920bae35188dd05d60bb4466469581d21d52345c19717351a0e6ef86831b751a262538687966e2dd45274683904e129c33f870e8447134449f8223098d19fe19e834113c9129e19f834113a5122628f831d11a105a63db81690f0110be18e885d11010aa61828da31902371456082a8821b04344b7805f085e07143f0442f961204344b780ad1e4d043608682c705ee01a434586870dce1a2433f86950d3e04a41598d50821b2b84086827d0a3a1a0c5848529085e2b541a4442f858e0434141816704fa065c4b8851d03221a0c17b8b090a522b54373842f1d96377c6e487910ed510be3bf81d981c221aa086c6830fd2210425382c70d061fa417b8b090fb21084093810d0dce1f1c24480fb03b23b2c535842e83b307646e447c78a521982086c6830fd2129c58483db0dae043405d85230a3238a476444a7858e059c44586830fd22c2477a849085d3125c2538253068224f447b82e912e91a0e1638b09182e2c2434187558eaa09f2341cb0908ba037459a840d0d060b1c29487c715a203843564b358a462f823e3c0dd16121174163852907de305419b8683124e3b2428c827b030e083c217846915a2038434e87c68d070d14341428d851a23aa584c2c7184d2c065d18c7e95c3064c60c40a19c5218bc1e380a101a9076656081d88eff008425080f304fa146455d832d17851dae3dd877f0ed511ce2a384729577133c5ea84c6831725f45ea818a954730341b78de493fb11dc2f58de88d5b1f143a287ad0f661dd43dd87950d5a1d3a4eecabb14551ee62b587b893a306fc18c49a9863a13c24d3c38f127d261e2b287b8930327842b288b692ef159c51e446f88de269c5f8846b144125be5c7805d00760a0a197c32f086525ae4fe833d13b920e619f8341107125a619f834113a1251e60a832912750fde01083f6910b14a460a80dd1a720ca464847c78f7a1e5c3bb87b50e8e22143e34927982a0c9449d492383a61f9247cc56b11f1237e55187850b6113d627a8492886f10dc010839686d7237c1b5836f06f2378a46fcddd180e0dcc6ec48a58cea13e23a4c7490e9d225e57089c2910b04a474b436b98120dac605471d8e3a22121c9cf2907251d5e23e848c88e31eb43d984710f910c8619084410ead225623183ba911b117471548859ba230c460242238446078a440c4c9099601b41ca487b80922d2a43acbf31b4e0dcc6d2484180920d3a414cb471ad90a364148841051a3452420c28b050e345a414cb3b1b59209e504833d13d91fa6010801101e51f8643a828283fb07f470645ed87d617b23b9c3c309191d5e3db843f0f591a0e34187568e3b1c74601837118011c761ba871c8e1f251c0e988408dd3074c42246e381420bf22f6c3570bd91b5e13d827d008e388235fc3411c862cd2323c497055512f631a864715ee38cc25e40e181c22ee233ec2b511bd19be1a08bc68c6f140420240e181c216422c1c06b00ce084a2b7c7d9185913162318bd0887b0fbc58440e181c20cce3ec8c2681c315b40708c2d0bfe0ccc09f8bdf09890cce2b683330aca222461443338ada0cca1d9c4d700d6019c21e4333985a0ccc2b283b3098b15944018997178225ec51a8ce106860fa41c386330c762bac72686071aa6280221ec58304210ece230848d1006265c4bd8469076628d2199cc2d01c20bbe26b801517d103862b680e081cb0b2c072851d1e4507460e88449088622920e8c897087a2252096c67d12d50386070872281cb14a416f84d70666064c1228f2315aa039410a81d1011103862b280e113160fec59740e19006038461685310bfe1174074840f082a0f9419b812d04b2131437484be825b1b5c25f40e1825a03841588b4f0306221c1fd888081c304b4070856f111a1fa44c082ef019e173c30a86368adf04b42988d97165e1514333870f10050bbe44687e91e7e2602096c12d05622ffa096cc2d165e1174298887b025a032c200841507ca0cdc2b7412d90f61174298866f05de1afc4c3888d088604b449346bf8932129c6c0857485df14c431e86390ba219ac177466f8a62171c33282ef85de151422188868adf) (q (ReplayFast.packedGroup 6 0x97e613853d11ea251a0d6c04f058e076413d81ad1e6a1c8c2b2856d0b222c0c4bd8973067e097c68c429d834e0a72175c04f058e2cbc39185650ada0b66401859107f6262a14ec2c705f22a520d6c04f058e2cbc0d6825f8aca15b451a8591070e25ea0d6c5650e4615b44018591178a2b5a0aac1b105b104fe13c829d01e5013e0d6804f0322065c09f81d904f6133c2a382c704ee097c13c8b11185904fe13d81d9009e055409f82d9832e06442a3825b058e14a429e89a9054e0a8c250810713ee259a12fce590ab2097a14ece590a52096c2a389a909420302141c85d099109de1a6861f12fa0c22111c2c7152a2a3c0d382f882ab06c4027413f809e0b1c0c385e70aca1c8c2b68a351006030e732897a813f0cf41a087f4809f133c2a381d904b609ec2948add047a29dc2ac809f04ee030c29e813f01de0374141804f00d6019c036888109d60ee209fc53d04b629dc11e8add0a522bf416582bd027e13ac57e853d0ab2151c176806d098613c443d80411d1904fe0d384cf09962dfc1ef8990818709dc04f81d9047a156412d827b14ee2b742678547058e14a409f80ef01ba042c204839501f606940c282d901860d6c27684eb039a29641dc40c385d613dc249844103260a7c061815513f9030e0618d34832711dc55e413f84ee027c0ec823d0ab2096c13d8a7715ba133c163852915fa0af411182cb0a2a2d3427581e3032604fc74642238ab2088c28a829d098613ac176c559099e151c1dc8a9900821f8a14ec4cf08e62dfa111c7e907f22bf415e854704462d342928361053a13ac0f187d91d1a1c4c52c8df3060a222c3bc427783b209ec56e825b0a8e0b1c176827701de03743408d9f07290bde26784cb077e2dfa165c25b14ee0b2a176c1d904f62b7413b80dd01de0b1c04f810b072a096c11e85590a8e0bb401181a50b4e145c2c942ed83b209ec56e827701ba03bc163809f02160e5411e8559091200946248aba8593133c48081cd0a2a13b4264427784f6076456e825b14ee027c57e82bd0fd208f426782c704ee0efc27584ca84ef1564176409f83b208f42ac827b15ba096c53b84cf058e14a416480e901ae0dac17b844f072a102404f81a5030a09dc239c3dd184d09de13b835b069e2a6213bc559099e151c27c8df304ee3a32227c01d069e3c6a204c395013e00921b5c2c90a8e096c1638529152a2a3c4fb81a5072a13c217bc2c703b208f42ac84cf05ee008c251836b077e2bba1b5c4cf0812131c1b584e308f91026798836a85ef09ec16381d904b62b7453b823d0ab20b2407480d7099e0af417b888086d7122c61642f789d60bb62498c2c857b16e42f98f07057a0a82175c4f90db60732085c9f7063a042c76842df9c8a3962165c25b05460b1c56e892b059503060608a9085970a9c15ec23303990aa62ac854d0aae0a0c25280250a4a102478d42838aae0d1419a88950ede2a6213fc497096509ee15e81d883d3134423941d983d2005c16587c90ad207620f4c56d03b3005c16582c70f02005c16582c702f905ae60a880282d3139c2a441678896261a0adcb11184d031e497825911d900be1a18bd91985009e0b48744802f005c17082c705ee0b7c0138b090fb207640b581e9038a072452c834905ee099c0ad827f018e0aa40b38c7f1b42370c6ad8cdf03ea00ba0adc2f7022603ec0ad416782ce0ba4224880283d3059c2ab834906d609ec13a844f01c238a41748023003a31fc60381e9000a2bec6dc8dc30b1607c4759416b82ce0bac47182ed0f4a15941a08bb90ada14c4497816b04b2125c30583e9146909d61e380a103ff008c18441d9804e076458486bb097d076601380e9002e15640ff804d03b107fe0748414804f009c0d6c7d91611009e01381ad002e1564026834903b33044207402784ea0b1c00b82f705be0b840b38c270dce07641ee81ff078e009a0ecc6e7184e076452c82f7038a07241418ddf18fe36846e1841383ea1d220ecc1670dce0bdc13d83c7089e38a4011830903b10dae30e8421011e13e41b580110c5d0a0e0b385ff05d109d60d680170ab210520d6c01705c206b40f18017035a2c2413a82df0a9a0b1c14187d90b310a0e06e80490a5225f4141853f06520d3435d80248507083c4428515157607620f1c7e9108106b600b82e108262bf413c80cb058e0bdc16f85590aae059c2428a590076064c02e809503c606b42ff8282890b0b1c00b816716120b842098afd0fd2032c17b81ad058e09e40b382df05c215642ab848501c207a4274836b0c5e3c3c27c861d050513a61ee83e1011a0a0a242c0a104f506b60b582eb05da1e9424b81ac88272c2400b82c705c20b7c20980e1182a1f6435644139612005c2ac8695002e0b1c2ab855902ce0bdc16f86e7081a09ec1f880a085071d3c3dd8795067e1b4213ec27d082606440cb848884f70a0c13d8aa284ef1f8c13b83488507376460383751bbd09f62e0827e84f70dec1b68c0884ef0d3c28a809e84bf1224209419394b21b6c1de413f9be60732013cc95004e37741b88dd8804f0db41bb8de2802f2c243ec8b09004e11842948ad104f6064c09f825f1e060b1c17b80e111c6005c274425f858e2c2429482f705060b1c584827b02ce009c230852915a203844718b7903263c0c0c382f7027e0d241748db90c9a097c13e80cb05d2) (ReplayFast.packedGroup 6 0x59e2b283351409027e1268a93013e005c07e8167079d06ee00b88a304a62272084caf71a8a294204fc24d013e117400b83170aae13e41ed810908fa2ec45724109831a027e1268a93002e027c3c283df168e15ac17b409f849a0c5c00b80f5037609343c38557103a13e42a4812f07b60d2407e80a3063206dc11581cf04ba15140848d610cce027c2ee8565069511e62b288a286df0dbc5c144758aca1b82239c5550475114e0c48ab8889f136c32444418a4e151c269888c87f7108479343f9900e22f45028293089227121fac343067e26ba1f1c7d700e2228a19ac807052622f217bc96912d502f605e82f682db05b419a43df8f0e151433386350b9209946a28af1120622a47378842879f1e1c2a286670b9215942b589f3193621547378856877f005c78a43bd8ee6124a12fc04104bd0ee61f785ca8727117465f82c8872315941b5c7af08861e3a1adc5650af10d2e4a588ad13f629bc3fc432f8f3a224a18fcbff10060a4c5e041d19b2e0ad40e8430981f2048a181c2c1157d00e616180e3060600e4091414f88ca03ac0a7430388ca284a05ece63150202f217bc46105ba2732175c55509e90b8623d847507a213e216fcb9d1e4d0b2e1f7853d020a11e215fc3ef15ca0c4415f42c985a20c7c1f782bf94722a44078411f820a047c23f803f1de502f623080bd06050a5e16081cd052e046215ec10502390a962b58b470886285a150c2430582171214ec24300010a4e067827d89fa2f242a240ab8156085213dc56510fe228c40a87d7116a04a42cf427991720ac4488425f81a2278c04a81ea84bb1594127cc0f0f1d067e224819e847b10d41e742338a8e1d72111c3290309078600d801d0949065e3d983870f2906461b082930995062e4bc899d070e26320c2c17914f1056e09487b282ab15ac4ef413f909201c44eb40fb89f2114c5ca83bd00962202076c0450475005e1638333002d035e6c889ce809f06bc1ad805c802f0b1c02780fb04f6005c53980d705c203b411e8187021606446b140fb858e309c06b82e10a52118456840f387920012074c3e301bb0d5c25840d784f6005c06b825b01ba0a7477040dd809e03741a4810b01e60b1c13d801714e6035c29e825b0b5603a42c087e9072e03ea079c0dd01d209ec00b80d704462bf40798197027d03ce163827b002e29cc06b853d01ba03a411187e915fa096c16582bd05ee13ac26784e30b0214f424182a5017608cc079800b10ba001405840e984f6005c5398add01ae39642ab80dd058e013c0aa815a81bb09ec00b80d7058e096c294825e81af013c07480d704f6005c53980dd01960b1c6b181851006062c6b9884c83231a1c3198641031703942c88a35196a0e1c6748eef156d06166b18cb5067e3aba074c27b002e013c06b8a7301ba03a435640dd81ae09ec00b8a7315ba39642ab82c7009e03740adcf031a120d240858c2701f635641c483cb1191042e174876481f7164451a8cb5070e32143518dbe81bb09ec00b80d7009e29cc17582de81af09ec00b82c7009e29cc06e80d703221ac40858279099e09d407d82bf06120e141a480cb1d5e0ba412e83d3100632d46b98e09080903ee00b8a7304f2064412d87e90dae06c426782a7054214542f9815a81af09ec00b8a730216037412d804f058e08f406b800f001a004454b803b057a155c050834905920bdc275888b1d5d035e13d8017047a15642ab8a7301ba042c163804f0d6203ec06b8395030a0af40128abb11020e440c58c26832713ac445418b88fa13ac2454185802e069412d82c7009e1ac407d80d7072a06140f0818b04660be4150418b802e069401182c7009e1ac407d80d7072a08f42ac8557039a093c27684c71e6234da07dc017047a15642ab80fb14e63b2c57e87e901e60af405d815b0a2a0b2c17b84eb0926064a0adc3931575042e13d801715ba0b1c027886b01df071409140dd84f6005c2a382c704b614a413e80dd01d203bc0858395099e0cbc0c5827902b50cbe2a385a70a4a0694244418b84f6005c11e855914e609f407782c701d2037408583950a2e0cbc0c5840c865f1664206427d84f6005c5398e5915ba15640c8819704ee09f2176c0710c590bae39686af0dba1ae437f834b0e2d0aa61fa832e83c721144e980710fed02e608780b9126107660948952835b0d0c734402f892e00ba027c04f14e60762060c025136202ec21840878816156a027c04f03b2096c13d82c7035a0bac06080870036007425288f50d01021e2628f3508c614f426a825b0a52078c07780dd010e1b6c3b7824f00460d1415483bb047a314c27b81b10afa0a8a127c02512ce0694127408783c6037407784631e6a14f426a825b058e0bb4011834505523a3411e808703620d6e32f82a285db14f412d82c7004a069424182a283c720fc1ad40c1835a1f640ec82eb035a135412d827b018216ec53b86b5038a237a060c2eb035a135402781d904f60bb40f183050181078e294854b0ab22392060c53d04b614a40608e5915ba0d6c1b5854d032e314c194877081831fa40f180c1126e0104079436b8a7a096c2948e5906b6153462989aa86b714a472c8add0a9a25fc4b343058016113a176c2eb04460762175c1ad05d6118c4f882ec85bf304416f42a98a5203bc06e82a8849f13dc0e64169849e05a2176c2c71859))) (q (ReplayFast.packedGroup 6 0x4cc0aa85650fde06241ac41558dea04ce3ec80ff802e03fa087c341033d03fe099810f01fe000c0c3825f04aa0ac4360815484bf04cc07f88f8847b1c943654133821e03fc001818702660ac447d88cb0a5a125c59b8bad0c66032c18783348267043c07f8003030e04cc12a86c10aca27aa099c56511fd043e23c80ff8ada03fc78880ff0aca043c001818717720954360899a821f1a3c07fc565047a097c08782b101fe27cc00181870562283440d807102e20cfc256862d0c76150c1e98615176a3c9c483410f8dea0934001818710f203fc5068a931a12205443f82e700e2096444e833f095a18b4319863b0a860f4c1b186151e4e0b544568133024a043c203425f8aca09ec12f43598ad627cc12a832f8d8228fa17bc5991e7509ee001818704f6246c68f85cd0c720f5c256427b8d82095c12a88d884bf159411e82f91182000c0c3825f0a5a2cdc31c866b0a8a227419f844304f628343b1427b8006342417b82cd1e4e04bc1e9807304f50bde5d982f684bf14b40018187166e18e43358545113a1124456423d9b9e159411e8dcf0aca000c0c387df04aa09b400181870b9a18e4256833f0fe508f615887de8443239c20e4003813e000c39140b3820a397c05985230a4208f423f405584be08ea001c09f06b2000c04f8c2c800715940018221013e0cbc1c185410a860d9c18f856d050a2cbc4c5899b092e094c1ab86330c7618fc2fb84b51bfa0e041e9805514ba379c5828874865f15b42b280030a86005c04f82ab9006266c24b832f05550e0e2b28003013e005c4b6437f868610121b3c92709750c3e13983e50801000e001830e86b315b460f4003802e000a19ec12908990c7e19f8b2e84ff15b418f40038ada027c110827f067a0d9c2b2892f133e095c73b882f184e135c1ac8b2f0726000c19f899b1316287c767837e86cf15b42b2892f0fda26144cf8ce10da63c8219ec56d013e1a3a13fc56d0a8e027c13f84d3067a0d662b28c271622091400a8b2f1d9e262c4cd833f0366094a19ec09f0aca0c7e4c2831f05cb1124597427f813e1594172833d06b2224c12b827e86b3151c2b58925099e2c4219ec09f0aca224c4178985065e0d0c65b4221813e088461642b385660ac433e42b3910e0acc43643358fb6033c47b4221813e005c7888220861f159404f8a4084ff266c1b3882e8443027c2b28a41013e03f400b8c250f0e08842b682571336094c137863d07ca174435b80cb08021e72110cb71125d06ee26782210505027e04f826503760b6c2b2809f1a561ee20ddc09f0aca22dc2b2809f03760bfc2b58ca310ae062403889c1067e355c0fc86330c7618f431f86070b7a17441d181fb19de08d42e185bf0aee17e451f8e6d09c214b413f42f98ad622e213ec56b19461c3413c82928377005c64d809f8376027c1d58a0d1a5609341878349057a09f419a82f90aca286c40389e7137229244e28a0506ae033c19e8c8312620b3c1b242f98692159417c89d513b2269433789ea85f326dc1fa82f906a221844258bc7108d0d460c4807118b90cd6506858106720a5a17cc7fd0fa21fcc40581b31aad09f619a8ce68377027c13e82ad1a860eac12682f906a20fec14d82ad037615943c787510e8e1e5c3e187af06ae062419f807118ba3aec62f41bb83761d64221875a8377287c2b2889d114622c40dd88c1067e0d5c319863b092e18fc2fb84b510020e021a8c09f07560be407a83491d960d4461e8ce50f261e7c19e878a86a30d24765856501ea1b843c7879119c90cd62b2833485f309f404f83ab05422ecc14d82f90aca093c1a5c7510e8e1e8c32d87b485f3150c2b286e1115a228c32388c084fb027c1d582a104fa0c3c17c856507f10c3e793818d07263b0a17cc2bd143e159408489b71d710af616082bd1e660fdc03080f884fb0a6c04f83ab04fa2ecc1508a1f0aca0dac0848eb884fb0a6c04f82a105820eac17c834901ea1594370824f198a336c13e8189107220c217cc09f07561bca115c0cf0312333c6ab409f84560b5c04f422b849a0c3c04f801704560be2187c24d013e0c3c6958557103a15242a1824d15261b8c00b809f0aca257c63788150562206a19ac8b11146230445683f5178d0c3e00b809f05f3159407f409f813e051c16d824d153e0c5a17bc75b0e9a1da43d484530f5509de2078311081a187c078421b824e086c17c830f0a3a0534289881705f909760238bf68453005c329416783120e7a04fc01702ce027c126822904572a4c693855906a2124c5b9848c845308a400b822a821318d40844229813e093400b825d152608a417e425d85361e1c2a286670c6a1594084c1bb1642042204fc017013e059e42a85650ad6326c4f9885708a628fa084c86105ee20da04fc09f05ce093400b825d059a349c2ab855906a203f4371881d09f215241e98167089212347a389210aca257c1128e0100c20cd41688c1501960cdc2cc827704f60424525885b137e2562084c109196e18f448b8822866b28141ac88ad129627ec4238129031215ca0b3c7870a8a19ac2fa86e3059a005c17e82251c0201540b38383031a0cdc60a847c84bb1e1c00b822b0a8a199c31a80fd0aca1ef412e8b2110c20bde129883c84bb005c0ddc1bb118108ae12e8bb30721059e2a286670cd617d41c1816710720d0419f8b21113d) (q (ReplayFast.packedGroup 6 0x2eb2074c567088a0bd44b240d9939e1afc51040c3831203a2021c36103420eea01cc4a1065500ae01587d900560d9c7a4402b80120ab41428039184e0bfc15b85d70b86010c6a1824d01f6118c01580c3020100ae26a824d01ce036425c8beb0056018c315895f085d00ae20481a509aa09d400b824d039a27440ba802b05e6220414183d901620eb40c98d6c81f7039c00b80fb011e0b2c237847719d6326c65189e1103e37dc0c48071070e319c646888f033503ee07384cf011e093417f82cb05c211bc6758ca313c201c411a8c76808700241428c2705fe0adc2ec858900720ab402180fb1a86118c126810105e6069c08c410189aa0f6408084e71a0104660b98662820313541ec80a309be024a07dcd430356155c6954043984e002414282ff056e17642c485d70b8600e41568d43049a133c0d5804300c6217427c83d901870bcc31540438a8e0934267811f02f6061c2378463002e0bfc18c811901f60a7c0378043018600ac1f283851bee33ac22a8629071a08d40fd40fb899e0c6408c82f302020f6457c80fa82f705ec0e641ab802e093408f82e108de33ac64d8ca313c2062403881ab14b2071463341ab852e34244988231175d063e4bb8a5281af035c529411f82ce0fbc57383f7023d00e601c8081184d00e601c8c2682bb253c4598f131465030e29381a3045101ee4638731117e230c0d5400982ba0024061807b0016006c00b819b0d4e1aec001415d8c42030e00b8543031e057400480c30aca0d2c379418f8aca00240ae807b031e1d443b18189055a1ddc12b85410dca0b243d787b507d6214c3e1418f8aca1ee40aec017055a01ec061818f02ba00b42ac845f0636000c0de81b2805b123424983c30eae1a840168f3283670884091415d9e4e06340ae845d07861d5a0d8c0470335063e2a18565031e030c004856b1c7a326c38687090cb6215a0c7c543031d06ae26e8648831f159464d80090fde030c156815d00f606242b58e3d0e12285c4aa812907d6095c097818f13a234fa0c7c2e705aa17945898a3e82f706941a340c380f60ab4372403980720d1c00f80e305ba119421b407b802e3c5400b8543001201ec616815d0ada15945ff8803105e28d43ec81890185059e13081a51dc1057603f8367059502f62958cc880f715bc00b815d165e15b403d8565017a200c5e3898a82bb3d24616414f83a6059c2d640bd8aca02f203fc463197d01d603f814e80130ab403a815d0012350c1df4009848a135c00a8017020a0fdc72f818f072605ec001820d04f60024462418f831e3ccc0dc8ee082f7135c00a8017032a06c40e28ee10e76063c07c415d855a350c61640bd91820ad44cd4075817a0ab458e80171e2a02f4040807480f70d0419f897480eb02f417184d7048a057461680750362069c0d2820d042a01ec0f582e309ae2c7c76a850d17d6079a03ac2e30f06005c1d982ad00ea05ea0c7c51d0a223b520bdc5650ada0b64597407585c6118426b80750baa2b441ca8511054e0a8c24183e1037625120aec0bd019230b2099c4d91a021aac12182db175607a474384e70ca219d4226815d0b6502f616b80bc821306c40bd8146817b005c78a8333002e02f40e885650ada0aac4bd40bd8666091426b8003031e06540e28c2d017a15b42a185b116221594597899f12f6262c4cd8ec5063e06ca05ec45d09ae149c56884890402100420680d91dfa013433940b580d6082a050c7d900fb004c616402b833605d432b4013802e004c15686e5018d004e06380bd0056004c04282dd048e2f7437b8e8700f9004e06380bd0026031c099802a8103090c084407d83862afa015c0c7017a00ac123871f153e1bc203ac513177500ae05e84d500fa031c015846705ba093479e872f1df20c5c37180b512823404000866100b32b340a98b06805702f403e80c708ce0b7456882ff026a093479e8ef916d62d640e181b703962c8c59c8a85005601d455282350102170c101805909a2129c050834f033f0dbc5c8407d818e02f4009c8c507ba1354353824d1a02256c33a807d0025055619b8bda82130b7469340b58b6e02d40a440bd8212149c06382dd08ca2b4412680bd179e055409340bd818e042405e81338a4e0b742328ad1026502f6063824d0212149c16e846515a2256c05e8bcf02ab00043718940817b031c35387cd0179042608480c7048e256c37282dd07661f3437181c3048e256c4af81468267159417c87ef04be207a084c787018e3cf42b28109049e3ae207fc0171111031e00b80c70aca04cc2b5827881fb1b3454940c7802e0554613819f01fe055407084d10a8e1e1c0d58bab002a03f413d84db146a15942b6899b018e262c24b85ec84f70f7462b41ab82aa159413f4155802e159407f815504f606ac26c82db01fe118c293856b0e12156c4aa812f066a289a0d5c1ab06b209ec12f889886b3159413d82f8866b04a41ce830f83962b7a13dc0ff1e96055609981ab02aa1c342b2830f04f61c2213ec4db097909ee12a853109323cfc14985cd0b8e18e41fe857484bf39dc2b588ce8357159407f819f09b2097c231827b101e149c4b181ab1c5509ee12f819f01fe0b6c0f4425f833e159413d825f0266290a12fc56501fe097c3d3827c861f1f7c2238293120d09ee0cf873101fe326c12fc3dd1592139417e871e833f) (ReplayFast.packedGroup 6 0x165a04fc09f05ce005c0048a0d015e006c005819b0d4e1aec00186dd00ca1abc38b87bf0d8902be506809f05e60b040f380af01f238c424980d5078a0f8405140af83ce283404f82f30a8e0c340f480af01aa153c17541e9813e09040f38a0d05e607a406a83d1092107a6160809f061a155418a41e78582079c718849303d2027c179894483d3027c0f382c11c620bcc2498bed1321079e04f82f3049609044c883c9092100be017881283bb0bc416941d986d6305412741d187c62052076c04b01d906f600980e082e705cc2b88a1a836f2c6461341b380121d4a0d5c009043d069e1b081631d760eda0c9c189032506961ee845f09aa09f427c41a1831224d20c9c01710ed05ee213842b02f105ce2b889dc82cb0774109415d91a21042099c6230e9d00b604f802d05e60b0412680f906361564725813282b3007c006819a82130b74160872e813f0b04717402d86420b0412680f905c200242f58dd68013005c004802d1b3e1ac2004c1590212283401686a70016006c004872703361aec04f4159805a002434c402d802e00b209ec47517f104b651c8c92816726542b4859d149900b6059802d00121c8a016c15902120ab401689c902ce045c15e402d821205640598009055a00b409686e5049a1cbc07c8559027a0f842a4848f09b611a42b28a05100e271450d88bd14922f5c1ab869b0c1905660598009053504f6382862b0ab20bcc099c0a307b62294247411788ba045a059c0091ac60ab4084813301660ab400481730f7502ce01680b28267002415686e5100a286445d89c3148e04cc50183e7019e10ec201860d0c3229343d88a28826700241568109005a1eea08ec11d0e9d00b622e802c823b1e5407a8bf9011a19543a240dd94b20372084c00910a904062b2859c81d307cc6d840dd8b02048a06ccccf095901ee40680cf1411017e50380cf101100be42280cf0f9d00ae033800b003601a4032819b02790026004802f00561a7a017c02b002e0024156802f00be093437280d917f2149c22e807b05b62afc26b84411c5608647428109000213ac595813319ad01ee156802b005e017c3728017001203645fc80e9023a01ec135874f0202037208ec2ad1c5e00ba080c7c501f7047c3a240e9849a38bc179811d07c23c9a06cc2ad005e350c0158017001203643b0407b8dca117417980171026093444d810111420cfc03d40d9855a00bc02f802b00120364410818901d2258437287e512720374699894881bb24e44b280b3129a3b0433f80dd12b903a64108965049a133c717895d05ce0bcc299811d168a08641f085490cf2156426d848f08d2158a06cc2ad005e00ac00480d91c5e0b9c0748b810b9a171c31c83630a161b9400b80fb0252057442740fb966e2022074c1890e9d0366156802f00be0934061ce2f05e6047410c83e102c902c62e685c7071a0d8c0fd8b6d0a1501e6094850a80bf017c017802b00120ab403c86e50f0a005c5fc80f507ee04c46578d43002e2fe464d8ca319d637dc0c4812901f6159c4b2407980be00ac0178009055a1b94389801701ea2fe423b846f19e1017e02f802f00120ab437280171a86030c64d881f194633ac2b3811f12a5017e017802b00120ab403c80b109a2118c293812f049a2b4416d84a704ea0c6417983d9023a017c71680d9177e1bba06cc46f0642363c6b28dfb194637dc24381d8816301e4293802f0056002415680e907de02c46a1802f05e609342678009002e09d464d8ca313c233ac08e8e2d15da151c01782ff00120a1433b849501b1047626780a310ba2e9c06a40f98aae0c6a058c2ad001200ac017807901d227fc05840e98642350c2378477002e326c65189e119d606240388da91a12323a06cc07103122b6c11a85c30bae0ada058c017057d01e6017852708ca0b74568405f80be01e405840b3802e02ca061c86714aa2044463811f12c902ce4e482c8805f00ac00480170d3a25b2015c02b00ce0064005801b00d2005c00480b3005e1a9c50686c50dba1abc032819b027a095c06580f9175a09c40c687170a02171c23481291c4d00be00480b30056019c005806b0036005c39586ab049a01940cd86b905721be40ac802f020a1f4a059c02b00121ac2017c7150e421b1424b86dd04ae082438b402b81d200ac00482ad016628340b98f3d1a5609342ab862b05e6030c3ec80170216036444d89b5138e268c3f880cf07ce00ba06cc11d1a8a18ec31e86150ba2390445787fb019e0362061c24d002e26b4455884512921fdc08f80c31412136c06a8d010a9226420b9c01713920af208fc1890479047650e8ebd0d7d030e50388ab108a030c4fa40d9880a14141f38e88816703a401580090fb2042c08e80d9002a03a4156802b1006005c0598bff146a16441f48e750196033c56c8cd08167135c05940d980123abc004802b1006005c1a080e517fe046406c849704d210ec71c411d802e2ffc1568009005603a440180e51d62125c0c480d9020a1f6451a810b07d212ac31d8615080a032c08e40d98232036435f8056823317f44c440e98012309c0158017055a3cf4126870d01d20b6c26b8abf05ce326c65180cf1ada0d0408c8a3d12a603ec6a281870c66260c10641198682159c2228a530dd6101a074cc9b194633ac067818901f6159c4e7834101d103ee51e8953092e)))) (q (q (ReplayFast.packedGroup 6 0xca41a680250302051400b800c80ab152c20640538b0e0a5409340399cfa00540138039001e010411d404588c6304a01cc10701ed003600680f0806f00dc573804500aa014c01c4055806e0984013801507de3954799840d047a07142394053804e0114122825c808b0b0401b8c1c807300dc131825b07de329a01bc51d002a149c26b8087002a014c01b8465029100de022803904c2098c01b8067004a0c941a283ef011214f4716842c808b00e41308263006e019c012832509760d1428e825b07de149c22e809d04ed00de12d80370d1a0e4a01bc261004e00545e984d704b6098c29e83ef076600dc1228325042210cc77d8291036d00e61308027007200541f784d90106068c023823a80730044005801507de0c442aa846501da0ee457385f100a9009e2a384d3002e00e41308263004e0114075806d004a0cb425d805a81d7009c00a852701d6102c76c40eb8072134c29084c7182a03ac53e845081d7011401c826309a6005c013854700b70cc40784045804e010400a8ad2804f011401c80270a420fbc0d184d3086a131c10e8ae6808b009c0ca802700b6011457340ab8992040c266405b804e00e4269801502ca085457384bb001614f400483ef007e386c38084330522016c38e409f89a6151c198402789a6151c198802680a7098c731402780720984131801509a603ac2c1802502860c9425d852112fa131c41f82d100060a8470d802709a6014c02e809e80a713bc029405d8ca202ac02e41438072098400a84d301d6160c0ae40eb8072148400b8191007209840ae803904c2098c168852101d6134c4be8a7d098d03ae01c80eb05220a641688015036d03ae1f785d2818309b438140398182151c34084a10946134c29e80150a4e2b9c01c810701d6160c012804515a503ae2a3835d037e165a01cc54700721a02060c53d002e151c34084a309420304122801507de149c2cb8a0b046603ac26985970a8e28e44de89b301e103061f781070ba614f40a18bca803303d42058017057e03d2006c1070042003400f80190a7a2f2c6d580c084e3105401f8a0e84d30d241a780450e65097e1d384c684532fbc7a4822884b31f2c2218b2e84531594152404b809608a2127c0310012004c0d542418d961cc211ec067068e0ce20ddc7750aca1dda0b2c4d302c901d61718074813302640dd42378a4e223211ac009111107de29681f682cf0b140b340ff801203fa118c00910dd013e01e804e84430024453421f899e09d2048c0910f990866004801310e1085e12b8189145a17342e3864506c61b0c2af8f048427159448a413f827e1fea0c9c1931031082e00480130365082637d801284071bcc3b0420187aa0e94383825283d707ac0d94197832e1f120c5c0e1031621bc43483870e620abc48e41fd8b2232d41c38a3483f71cc426e88c683d307a443b41f78a6614e451041f38f2a33d43a241938326244a0f5c00900261d7a0eecbf916a506ce00b81b28323006c035800b00da066c26984cc831f127c26e814682ff117c2308002828f074c12c81dc8287008477a40f7802e03c201dc0bb0076044c07b40fd8092192a07bc01701ed03966b580e502a23502072cd6b02a639ac685409384ae062436581d303ee1b7c319822d055a0d8c2d2831280e7073c140405f853a23a2018c0e5006228343e04031831e28bc049885f1012005c45f8073123209545238ebd0fb227a402f845d00e2257409487c10062063450e846907d6115c728862905ce0e3407e405f8736281c02f83af04e2333c2e784ab0c2a18da018c093101204a40398919091a294c23482f1153608142f18a070b4200c2049cf3d0f8101ce529897716522574404809313d2005c45f825700e6051c2e383630b9e16840fd814280e7202400b88bf012605fc00480cb00be1f041618a530ace28f41fd84011dba01ca0a3c17f10be257400b88bf04ae00240a3826c82ff0b6c12387050f81050e3bd81428127005c04985471012257400488bf02fe0b6c51786f7140e017c1f4823717fa1bb42408469118a28f20bfc95d117e291c04988090012129c75e8191039e07ec0bf4191945e25740048a2d0b8e393404984d1101204a42b98191099a0e1422c856114a50646004895d101204a42b982e7145a171c72685d104ae024c26884950a421f041618e0f1da228740c88a8707d6355422b841f0a0d024e004895d149e005c04988bf03d607cc523885f03a622fc75e8e7b188a28b20f9c0930e3d07ae52781eb0606217a0f5ca5312ba00240e98147145a171c2af828e828f0624523409385e607cc39584d507b2051c680895d149e217c0e98a5310121cac27389410cea0f2c04981fb08be28bc0978a3d08da352a0a3c2e7101225740048147030e07ec2b981ea83f704a451741f3949e257439581cf02ea22fc0f982e705e639c433483d90bc22b2432284db1cf6291a0f9c1f305861f020f9cabf042e0c620bac2bb075605d40fe8efb0631050e0a180710e3e217a0f5c017117d060e004818283d31f74067890483cf26342b48a3681b3033c06c40d580120acc4578909055e2622061c3c3014502be00b8bfe813f027c0578be506e22f9a057c37306ea363204fcd8717c60df46c4402b849a0b046a182c10186027c00b801b0016006435380f1049a02bc0cd86bb000600ac35740af85b6) (q (ReplayFast.packedGroup 6 0x29a45868743164e001c2578379155a2c6c07e8b16800b02cc0668245036a071c29480650326001417d81110e7e2ddc5b58287167103ce5368a7f095e2a32066c0b309da14342a780e1063a131c1e385090a1e03cc21640b3836a14447474057912e015c0598013165d02ce02b80b30aca2cbc41b82db048e1c1470d40b380be199c00b8009112e2c84066405782e2273c02b80f71069015e49c8017113602cc0b88897139e20a402b82170056272a07bc2a100ad03d6224870c81e3006c005819a81db117c18240eb92ae062443e40c18ad60302073c8e7061102f66ae826880bf15942b6856b00be264c02f800901ce15b405e82590a89039e02f856d0aca039c07582e5130903ae4cb8009001a0b4460a882f01960cdc65b80171125039e004856500be15b4073854480bf0a84004856501d603b4078803d058227243ec80031a1231ec00b8003030e15940e8805f0f7903c616087d9007a2724001801705ee076201ec2c30fb23ccc4e48003035e00f45478ee102ee066a076c56b0aca03b442b807f10a903b6075856b0012159407685450a5a28fa076c00d0f4d03ae1148009143e1512073c52d1335017602e8b6a81b7231433a804e81a3243c484843f11e502ce0048170814f283401040a58332234204bc9bb146e28d400b88b5014e1ed404b80a4814f0024158890c814b28c433385c9002e22d40528a2d12a1029600b88b5145606245068850812f28ac3da8097146e1c64224844b088627ec5138a1102ce045a04bca37012e004c4c7409785fe28d203ac1f103ea364a02ec029155d0116006802c807300fc1a081828047005c12681aa80431974052801701a2011401c819700461d3c0f9802117f203d408e81dd012a025c04780a70712003c66c8cc703ca07bc66a4021802e0294022803908ba008401181f3032e1e5406887c50f7604cc24c8d1b18c216040aa4023814a01140cb87b300721d14068882b0f02017426b807480430e5c011802100220fc42ca4075846e04bc0dd8129073a2ba419c8397004608e202ec7bb0f661e841f48039002e2fe40228795014a2bac3e24039808a1e543dd80db00ba02943e287bb093220ac3c0846105ba01143ca80170f66065c03a814b00de346c1d181330c0200e472687ad08e237fa03ac0a500ba1eec3e2812500ea30e43134075814a01140cb87b300ea116202ec05d01961eec415878108c201143ca80a50f8a1e841a180b300de075409287b31dfe393c50040b380ba01143dd87950f420d0c0658795014a1ecc0cb86051dfd017605287c50f7620ac3c0846105ba01143ca8f0b029201bc092805d01ce1e843d981970165039e415878105ba11840a481251e1601bc022803902aa1eb405287c50f2a1ecc0cb83eb07462b2c22d40b386862bd4500405d90561e0416e84610292049405287c50f7601143ca801704061d3c0a781ba808b03444158781014a1f1400b8203008a0b7402e874f01661eea02ec2430e7901160dd80450e9e1d143dd80a50f8a005c08f8202808b039c22f801709b2011407a882b0f021d143d9812900ba38ac0978aa880bb04bc555404589b220ac3c082db01ce1d1406880a5175604bc3d9812915560e74022805c81cf1d14068882b0f0202943e280170406032c5fc87bb0376047c3a782db09b2381c5d581a30f66017419e40d181a2061c4158781002e080c07386330c7a0d8c2e881bb145a0ab455f8b1d05ce1d140ad850a81cf1eec0c380a50d961f12068c1bb0e9e1eec05287c510561e0400b820301a203ea06dc33f0f19034616e80b3812606ea052c65d0fb21ecc415878100561f242678547002e080c3b6853704aa00c43ca87bb10561e0400b8e1b04de0f941f487a10af6117413b40998132030a044c8a10faa01c4409408780561cc203ac469031900961f983f1004e01d40124083802e15ac10c407f8aca01b4004801301fd01b603f8087014201b461686fb0106288a036c06d0e11021e0368ca30aca01fc0f68087055a002410586d501fd021e511807f0106082461340838dea0624360856b04ae2a2a03fc0170aca01f400486f503122c8433387a700bd01b62b58565026a031c00480170e0606245458257065d017e0048545184213ec36c405b8026099202ac5270f0a2daa029c2f30145013e26a8b0e8093309c00682ee807f040405940398072119400a8149179e395400683ef0d92144c5d481271cce083c7928431043619d42ed40398832036c73140278046134c2518026806f01ac055402783be02aa006c2a1001a070c024800d07de11946bc85270a7a00dc01c803f02f2009c111868103c20292024c039001a00dc013853d07de149c1508049030a088c00b812c809314f40e1803f8012013c2c34039806e114425d83cd0a4e32fc714854b1971003601f8039001a395408280370a7a00541f7852715ce103407385550a96160c06882a90302282a01fc039001a12ec08285990c3e01341928a0b004a00fc08d403980fe003600a8037001a009c26b8245041a085432880390012161c16081270f12017a01cc53d07de149c3408181094a0044194883f061602240548ee6801b135c006803700721a0419580370072003429e8527055100e6006803907de015201cc53d07de10cc6d585d2801b00542c180370a7a00241f78527020e00e4024805d00a6) (ReplayFast.packedGroup 6 0x37dc514802b042e28ca014c0290072001c51487ff13f2029c42781890083036401fc34100ad00ee1a18bbd06fd00e600380291452029c6fb884f0312242c12a80970a6e00c44a78497175a28ec4294029802e001c459402395a228ca003c565012d00160318007000a153c27c8059001200fc02b803b0082149c29480ad008602f41e08023044202ec01c8183089200a40268ab115fe044c1838ac7017e028c475828b044a2cc2021c05900ae0014021805d0d9e00e2021c041038a026c29383490076001c00285530a9e0854036804f008501b602b803b000e01040028527164e2c6c0dc804f161a03d4036405d80b2001c02080050aa614a45bd831b03722cc40d584af1711016602b803b008200142938b5100b22da402e8b6506da2d8c0e28349162a0e6c03b812c80bb010402c8b69015a00fc02b80bd07822d8c0e28163000a2d4458a80410372001c28685110aa6149c2a78ee1019a2b0c0af86cf16be257c264820d167e03840f788590682211202cc05700760dc41bb8b65017a2d8a01fc03b0082154429381030f0a3b2c20b869500b900ee00380050a9e010427c805700b2072c293803b038a14342948b5916d62c8c55a800904d62c1c3678307007200fc4488b83037a097c1a440bb800a2d5401c8b50800f001c031c1cb0081001e002855301760c6c08880bb020601042948553000a001c18d806300c2149c0c18057007200242a885090a1e013407681130926123433a80bf0c9610cc06a80c30876089c180828c8137149c04d40ed8176040c07685510aa61302076c0bb0aa6001418d80ed0fb2001a076c0410a4e015c01c834906722a8457f800516aa0104081852900c2149c18387990fd62ac409c871b15c501362a985270a9e03b46da804d083502fe004800516aa2bfc5638b6f060e041a003c0bb000a149c29480070d9e0882003c0bb001214a4003807d004600fa003c0bb001214a40798023007e001c05f80fb1646062434b40078082040c03080570a4e14a401c8b8306920d3c394808507622e441678ab5000e0d5c01840f3800a01042a9854f154a03cc0e2821481e700145ac80bb001202fc59181f50d9e03ea05fc1c5008102f602085270d7902ee2758b6916d602ec02a8b64817708745b1837700ad01561b8805680830154020814d017d010602080bd00ae02ec1ba837d01e60f745c640bf817a015c05d837b0a4e010405f83dd069203f205fc0050a9e0412020c0bd00ae02ec1ba8055000a1424293854f0a1e10e405f84330082041627c821d047d010605e80570176142429384390a1e01541ba80bf08660f0c08d837b0082385c5584041817a015c05d852700aa0dd405f878506f6010415681208083142429384390a1e10cc08d81a90a521a4c65b835f008219c407ecac702a62bfa05fc11b0a4e1e1421c852908522acc08b811504422d9205dc0bd0a4e14a405f80fd14be02ec08283dd0236296c08b8115044229d2082c0fd14be02f402b80550a4e0d2453d836d029a29fa07ec15314c9010600285530a9e01045cf40bf817a015c002854f09f22a0c1b8837714fe087453d40bd950a015405e80bf0852016205fcb0500a902f602b8527017a02fa079c0570a4e02fe1a480fc817b2e4402b837300aa2e841ee8e1480db12bc01840558a12149c287811d01e601541568057017e02f421680fd066e0d241d383b107360f7421c8b9117322a94191810502e611bc036805f1716199c2c786350bd22bdc1c540fd833e0dec1ba8b7a817b154424680f3017a015407e8135017d03f602b85090a4e143c1bd87850872046c2188115156102f605f80050aa6149c19288411aba02f407e8043026903f6591811b155902fe5d2800516b6015c079811d0a4e0dec1ba8b8717260d241d880bf07362a9c5ab8b2480ab015c09980f30aa2149c5b5848d06f60dd402a8b6316ca03f409141338046149c099814306920512014c43b005105162a885270a5212341108b828287149c294811d07ba08845d2813582ae2c1a099c02300ae00e62938529007102ee0028a710aa6149c2a785290266105c0148a5b017638ec5ae8a57042a104c53441338a4e3b2a08ec11d150a04745d08057000a153c27c8135023a1424287837902662e0a09ac11d150a00142a784f9172e1d2c02b411d823a2a0c2a8848b000a153c27c85090a4e143c02b8439047e04ce10e842c823b02cc079c0f31511046e2938029082e10e208bc005022a1b3a079c15714c902ce1be80568087015c29380f50e7d008e367800589da06d40e48043000a14342a7811b022e131c1b080f3004602ca08bc043022e071c53a411b808600142a8854f0062046c0d380f28237010c2938349021629ea021c11b000a153c1b08551023a010c39484f7076d0476002811b06c21434293854f0a520d240e38b9709ee131c08e8b7d16c60024680818a823b149c1a4805709ee08fc1bc8ba0823713dc08d811d00ad046e08d8056825b2d8c1d88a9c823b2e341be8b9082370dcc1ba84f71741045e004824d01c104462b280fe820f0a24475410588de01f40b941038a5204060f5802081f714a440980f79afa20b2002c1c90009033620b852700760172002c005049a06cc059c1c714ea13dc5b4805706fa2daa002c24d045a06d427b8057038e06fc27684170a4e03340188005162a))) (q (q (ReplayFast.packedGroup 6 0x235a01ac001129100a600088c6804f00043f2402580022042011c0011025008600087dc80270004053800112c2218c00b8731010a06240098a2d0b9a18e459b8030802700044b08863002e1cc40428013103e203452a872d055a002448e824d0632399c02b80db13da0cfc00381291536177c3188d568027207c000801305ba005c3988863010a06244b0872d08c200e4516857301620494116814b15e601444ad802101160b04733402192b6391c06d401380020b741738e9b00ed000e0108001806e00d403e8f2707ba008c16089c900be199c2e480170006061c035802300fa117400083bd007a1d5a000c02305b6090c02f86670bba01140008187004e004c0018369039e18ac17386690051004e000818700fe01f2000c05f0cce17240098001005228b40124029800200a2022c0010bde011403ec0010e82008c03e8109006d01f603e80270002004c149859a80fb112402b406b802606ec5168202806f0004391403580022152009c0130562009e00080258aca026a009c0090426000600980010012020c04381bc8003004c01a807d0002147c29183f1004a017c33386350b9200dc0018187095a12a419b85030102024c2698027015601ac05288d1008e09b45ed86968127009402f86670c6a00d401b8003030e12a428185c9002e024a040c017004a017c3338635006a00dc00181870952140c2e4807d0026020422080c08103009402f86670c6a00d401b8003030e0202049c26d048100de00984d70026000428d833100f9009603e800107e2147c01a8013037a031c26980370049000603e80350026024c001802300fe01f401a80930006004c1228bcf024e1e240004093830e024c009807d013e061c03e80c700be199c31a84ad066e2c2c063805f0cce18d425485030b92005c0604093802e06f402f86670c6a02062e480a280ff090c05a8081008901f6009807f037a01f4043c005018d01fe03f805f0cce183c02b8093000d01fe1508012806b1f64616801305420282009c565015a02a4009805f0cce002400b803500fe2c840434035802e02a400982c1015a017c33586430cce17742e486650012205441188650ea21adc5168f3d10c21f4429684971e4200d402b821f108e067425d84b506ae212a056c565015a01fc3f740ad8152093400982c100be199c31a86cb030e06940288002806b00d4004828501ca1acc56280b702de126c13983ed000d02a61ad80170152008c0048b21184902a6333805f0045028e1ff82408137005c45e4093821e200a03dc02f0c9a3bdc067892300f501761568039163a0172048c43b00ad017601c800910e6017201cc26702020024042803905ba08d40488189012624b447582570a6e026c127409d8f363c1204dc0c905ba060c04bc85307d2001a049c2670ad208d2048c00901ed00e613382ad001227242308493012221cc01c4091855a040423088d515b202a41da80df01150216042870f012502160488957149a201404d8a03019e001c09483e9012e02142b086ec812f2934003809b1406201442a89570e1e26540048097122615641788bb70409026e0108957100a001c094809b10b221543878995025e1c9c3ec89e507f6027419b8c151e9102760388f2707a611742cf8c470196166413880c481371c3c5068994812f34ac3dd4093932a3cf43dd4091802e22ea042c0cf125101de48e896105e22952002c0051dad01b6002816c809700140254063800a05ea02ec0050139016e0028ad480b30014330404d800a05e201cc0050ab5008e2b680570072008c003804d1006112408786150cda159407f88ed0a621512026c039018e008c02680e302f9013601c807d018e032400b800500ae008c01c807d018e038476b807d05a214bc0d9877d0a8a199c2e48635014201341298b84809b236c4418e6f104900e639180238026008c14d40298aca2562011c0230fb2016a011cf3d0072008c02b805b009a110c2b282c70072000c1aa81870046004c02b80291276286a026c0031a12004c166804d05621594403885b0492279a026c013042500e600988550aca00e400980051da6292c3538247013a350c38f800701221b8c06d838913ce0e1c0e585ae8073008c00980570072159448a8a4b0562091c26b8007009a000c4f388f1030e0e1c014823716ce07042d7404d800a0b6c003880715aa25640978129061e113201cc00505b6008c009805708823b6422f817f030e1594014c915100e28144f382b108920582011c2c70026339a003c0070052005c0118039046202040104039809a015c51a80050052008c17181871452091426b820d039e0854037803913b60cfc0188201144a3b4c04e895b1466113c000404d800a008c00b88b30072276c514802900ae0cfc0f3894f04ae12dc5198ed31bed008e6fb884f129e001404b802908c2005c4598a29009a28d410b82dd0045013600b8029055a1b941184043867e015a01cca29146a001404b894f0072242c178802908ce0b745688a330086213c0c780308087001426a846705ba156c0428bdd048e3a1c0e283988073001426a802908ce28d416e855b0072213c04282471d0e0c0a01cc0050052119c51a82dd15a228cc26a855b0012253c0e98093116605d415d8b40805328d4003802900720b6c1238705004100e64278017116600a40048097129e) (ReplayFast.packedGroup 6 0x1ec042824d003200fc006801f000234ac54987d90aae15641de8493091a03741a483e108d2001c4af8eff0c1a39345308385002a01940688675070e132c009401598ba0054044401f810a00fc00b800b00f61a4c1af822b19450066005807b1e7a005c042873500fa1c4401a81890e1a09340008a9317020b9c2e3800706c601e2006c00b0006021401f800d000234ac20385590fb21234306834908d2001c7268d8507d2054422b400d8016000c042803f1e7a005c46980170016326c00d8ca3199e1612005c0190016005c5ff88030ad2003411a860d0c2e0d8c2e88b71184e021479086b7145a33440658187031202a459e807301a5006600580171006017c3488b2d00ba029c1f38535010a00343068273092e00c2006c05d014e024471f400b900600fc0424005810a001403d8085000a0064042800b003e003400c8003049a0b341aa8e31005d00360428005003200841e980851e4e006c00182cd001a000c72a807b14b200841e98f2700320214011824d00c2326c4c088e11946010c038835118ca07e41a68055039e0c94027400d80420f4c0018f2700f6395400c800b049a07342da802301ba00344704023810a002c00fc43d003e0ea200cc0190109008604280190046000c72a8085000a002c024802505a2305449d8dcb066e001c010883b00ee07fc009803109ba1bf2010c001010a0084068818919da167c09480be804312b431d863d0c0e1744014862d093a02244f780208053020c4f78d20804b23844c0801b1946010c176402388c60214002800b087a2b9400fc337019601ec3ec88e11936006c6ab803719a5006e64d818900f6238200cc2c70009003e009807f004600a404080ad028d0036637820701661632005c0170016007c00783ef0032152c006846308ca023c29e804d000e1174098801a80170064006800b0a9614f41f7802506aa012c1dc8002804b009400c8465025d009600c8463001a021423280250c3a00141608e30803702144708ca30072006a012c01908ca1174651801908ba00cc04280250073062464d4033801a2382012c01908c60034003845d0037006c004802518b6000c1618c268037021400481291a760014161800280170064231800708ca0034034801b0016019c0cd806b0d0a026c0328767045d006600c8e55000500665728a63197e0062017c3ef0622164a013c0031e7a009c00182cd01dd009e0138003059a092c07c809505fa00ac0b44027804e3d2400b802f003606c2017c0031e4e117453182cd002e19d448f8f3b0c9e018c0864027802e011c00182cd038a039a012c03900e200f2000c059012600cc00b813d141a00940138081005e004c000824d010a2a4c24c82e7007611a40458e7b05a6191427f867b0ac5022e00b80ad006100be019801719da024c01580b705e200ec2348205000d009e019801700b20094049813d141a00bc067802704ae09340428a93007e0624173809d002600ac05b80310a6e025a012c029019e009202cc24d002e024c019813d059a03e454980591cce152401584e680b300cc00b8093027a28340178735010a06245498d270e22022c06580db017602341a480a5017231740ac8ace8067118416e824d0636256c01980591d51024e0658087831a0b4416f404980f60122037c0c1010d014e166800280a324cc022846b00a100ee037849100760f4c0118ced07ba021469080890086127430485a30282001c094808080771244042806f118a0224690809f0d2200a40118ced01260f4c1ed842107c2010c24e86030c0218c430883630c82063439a834918fe321c029855d010201fc64486c31536076c277813718e215fc01d409f85fe2ffa02bc35700ad01d679e800280df01ec5ff404f809e01bc63581ef18e501be03a80e880bb0014042405b810a047c0108085031214ec12b849f000e016c12886310c4a2e040d080cb0675016e2ef812b0b5100de12b8255006d013e6c98c5f03e23662002c005184e016c027801316ea18ec30380070666028c05e83a107a60174793880280bb016c0028b750c76181c1d083d30932346c30a86331c9a309c5308eff018e11a409d8a66809f013c02dcc2700ae0cdc1a0816a809f013c4018c270fb2309c024845d182a075c0ff893a809f001c0028c27002e2ffc00a80cf19a20174256863d0ba228b45b88b2c802b333c77f84ab0c2e140c6714005984e015c0278547019a02a400a8049000a016c4018cd1000e027c05780cf1dfe184c3548030809f004c0c38c2700ae033405484d7002a001c122820d042a073c03780c50146016c3c4804e81a334840c4883a819b062405740c987aa015a063c3e90359031624c83870d4a0cfc1a940c38ace021a03dca0d0005004e00985908003000403d405d80020172042c001010903060008bf4817f000407540898002022205ec00103f902ee00081e2816f00040f440b580020342058c001027d02b600081fa805f00040174031800200c2055c00101ad02a60008eb0814f000408c40a58002042a051c00119690286000867e813f000417440658002019204dc0010dfd024e00086c481170004385408780022852041c00111f90206000887c80ff000443b407d8002211203bc00110cd01ae00086b880bf00044d0405180022882022c001148900f600089428073000441040378002)) (q (ReplayFast.packedGroup 4 0xc2001c011008a000c0088981010a01ec00b80c90049000e0008011000a01bc0018f3d000201ec0068005002e0214008803103ee004c24f8057000e002400788e10312016c05084b0800f00c402b8003059a0004002846309aa069c008824d05c2374c0288006802300040028f48801b133c00887d90002001400683650062001c0288477003a002416080151ba5007600b8c9b0002001c00c83eb0062015c002847700a2021424b81f7001a0d9401b8003059a374c2fd86590c86186c25a8423084a0a2c05a401980020014037401180060934000801100563c9c0c6808715261f9c1f084b90131004604280010a8e15ec00c80111a01006603d8018802300042a3857b049a01ec16680dd11de005c42e8011000d006600b83d300490046342806b01e208bc363809a801b003403d81fe801b000400e8547002e0014006802d0031003603d832700020fc465282cd161600141c7800708ee01441b080110a8e00c400b808f001a002400cc53f00d9005605580570185003600080051ba631f402b80b08017015c25840018002014c0054001801601ec000824d0006003418d8a930ab2009c246400d810a00040c3800d002a1c340208ca2802b1b94005400d802e0004005807b049a000c64d8f3d15260b9c013803a8003002c0018f3d002e) (ReplayFast.packedGroup 1 0x40088c26800301d400b8031001a00440008019010a00140fb80130036000c26e80850016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24092 : (runProg 6 (evenMask 217) (s24092,get4 s24092 0) p24092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h80 h84 h93 h108 h109 h116 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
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
  have good : Claims4 f s24092 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5040 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,(R Z5773 u127 127),Z1107,Z1107⟩,⟨(R (R Z2157 u46 46) u58 58),Z6841,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3671⟩,⟨⟨Z291,(R Z5340 u100 100),Z291,Z291⟩,⟨Z1339,Z6008,Z1339,Z1339⟩,⟨Z2461,(R Z7005 u108 108),Z2461,Z2461⟩,(R Z3982 u12 12)⟩,⟨⟨Z522,Z5466,Z522,Z522⟩,⟨Z1611,(R Z6324 u80 80),Z1611,Z1611⟩,⟨(R u57 Z2945 57),(R Z7195 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4552 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5611 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u52 52),Z6610,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3341,(R Z7461 u80 80),Z3341,Z3341⟩,(R (R Z4836 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5233 u93 93) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),(R (R Z5816 u124 124) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z6886 u80 80),Z2207,Z2207⟩,Z3729⟩,⟨⟨(R u71 Z332 71),(R Z5371 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,Z6070,Z1388,Z1388⟩,⟨(R u121 Z2550 121),Z7056,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4060⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5508 u124 124) u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u1 Z1666 1),Z6382,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2962 121),(R Z7283 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4668 u124 124)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5652 u124 124) u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6674 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3456,Z7531,Z3456,Z3456⟩,(R (R Z4866 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5271 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1217 120),(R Z5848 u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2248,Z6921,Z2248,Z2248⟩,Z3786⟩,⟨⟨(R u65 Z422 65),(R (R Z5411 u115 115) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1425 84),Z6192,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7078 u80 80) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4276⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5538 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1726,Z6456,Z1726,Z1726⟩,⟨(R u64 Z3078 64),Z7322,(R u64 Z3078 64),(R u64 Z3078 64)⟩,(R (R Z4739 u12 12) u100 100)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5692 u100 100) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2010 71),Z6750,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3546,(R Z7693 u108 108),Z3546,Z3546⟩,(R (R (R Z4896 u12 12) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5306 u115 115) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1276 121),Z5964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),Z6953,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3841⟩,⟨⟨Z478,(R Z5435 u109 109),Z478,Z478⟩,⟨(R u126 Z1545 126),Z6260,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2849 u23 23) u39 39) u56 56),Z7145,(R (R (R Z2849 u23 23) u39 39) u56 56),(R (R (R Z2849 u23 23) u39 39) u56 56)⟩,Z4428⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R Z5582 u93 93) u124 124),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R Z1813 u100 100),Z6536,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u64 Z3221 64),(R Z7373 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R (R Z4797 u12 12) u124 124)⟩,⟨⟨Z1062,(R Z5736 u124 124),Z1062,Z1062⟩,⟨(R u120 Z2076 120),(R Z6785 u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3594,Z7775,Z3594,Z3594⟩,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5049 u115 115) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R Z5784 u124 124),Z1119,Z1119⟩,⟨Z2171,Z6849,Z2171,Z2171⟩,Z3679⟩,⟨⟨Z295,(R Z5344 u109 109),Z295,Z295⟩,⟨Z1347,Z6018,Z1347,Z1347⟩,⟨Z2482,Z7015,Z2482,Z2482⟩,(R (R Z3996 u12 12) u93 93)⟩,⟨⟨(R Z540 u79 79),(R Z5479 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u64 Z1624 64),(R Z6340 u80 80),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2949 121),(R Z7211 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4582 u124 124)⟩,⟨⟨Z882,(R Z5623 u124 124),Z882,Z882⟩,⟨(R (R Z1893 u5 5) u39 39),Z6626,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z3355,(R (R Z7470 u80 80) u108 108),Z3355,Z3355⟩,(R (R Z4842 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5238,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,Z6892,Z2233,Z2233⟩,Z3738⟩,⟨⟨(R u71 Z364 71),(R Z5377 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1392,Z6106,Z1392,Z1392⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7060,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4084⟩,⟨⟨Z609,(R (R Z5516 u93 93) u115 115),Z609,Z609⟩,⟨(R u65 Z1694 65),Z6404,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7295 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4692 u114 114) u127 127)⟩,⟨⟨(R Z969 u115 115),(R Z5665 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1952,Z6717,Z1952,Z1952⟩,⟨Z3471,(R Z7561 u108 108),Z3471,Z3471⟩,(R (R Z4870 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5283 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2256,Z6925,Z2256,Z2256⟩,Z3805⟩,⟨⟨(R u65 Z431 65),(R Z5418 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1432,Z6212,Z1432,Z1432⟩,⟨Z2767,Z7095,Z2767,Z2767⟩,Z4320⟩,⟨⟨(R Z701 u80 80),(R (R Z5549 u93 93) u124 124),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6472,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z3197 126),(R Z7339 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4772 u12 12) u100 100)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2018 71),Z6757,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3564,(R Z7737 u108 108),Z3564,Z3564⟩,(R (R (R Z4903 u12 12) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5316,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1290,Z5974,Z1290,Z1290⟩,⟨Z2401,Z6972,Z2401,Z2401⟩,Z3861⟩,⟨⟨Z482,Z5439,Z482,Z482⟩,⟨Z1554,Z6272,Z1554,Z1554⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7153,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4448 u114 114)⟩,⟨⟨Z774,(R Z5588 u100 100),Z774,Z774⟩,⟨(R Z1817 u115 115),Z6550,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7407 u80 80) u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R Z4804 u12 12)⟩,⟨⟨(R Z1074 u93 93),(R (R Z5745 u115 115) u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2089 57),Z6793,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3620,(R Z7791 u108 108),Z3620,Z3620⟩,(R Z4985 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5056 u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,(R (R Z5795 u109 109) u127 127),Z1126,Z1126⟩,⟨(R Z2186 u108 108),Z6858,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3710⟩,⟨⟨(R u71 Z318 71),(R Z5350 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,Z6040,Z1370,Z1370⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z7037,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,(R Z4014 u12 12)⟩,⟨⟨(R Z545 u79 79),(R Z5493 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1643,Z6356,Z1643,Z1643⟩,⟨(R u121 Z2953 121),Z7241,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4594⟩,⟨⟨(R u84 Z892 84),(R Z5636 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1909,(R Z6638 u108 108),Z1909,Z1909⟩,⟨Z3373,Z7502,Z3373,Z3373⟩,(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5248 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z5831 u109 109) u115 115) u127 127),(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R Z2238 u108 108),Z6901,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3763⟩,⟨⟨(R Z386 u80 80),(R Z5389 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1398,Z6138,Z1398,Z1398⟩,⟨(R Z2634 u52 52),Z7067,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4120 u127 127)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5521 u93 93) u100 100),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1701 65),Z6418,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3022 57),(R Z7299 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4720 u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5673 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1963,Z6731,Z1963,Z1963⟩,⟨Z3500,Z7636,Z3500,Z3500⟩,(R (R Z4876 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5291 u109 109) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z5865 u115 115) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2268 u12 12),(R Z6936 u80 80),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3823⟩,⟨⟨Z460,(R (R Z5425 u93 93) u114 114),Z460,Z460⟩,⟨Z1461,Z6232,Z1461,Z1461⟩,⟨(R u126 Z2806 126),Z7106,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4364 u124 124)⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R Z1763 u114 114),Z6494,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z3205 126),Z7353,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4783 u12 12) u127 127)⟩,⟨⟨Z1028,Z5710,Z1028,Z1028⟩,⟨(R u71 Z2023 71),Z6767,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3570,(R Z7750 u108 108),Z3570,Z3570⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z267,Z5320,Z267,Z267⟩,⟨(R (R Z1313 u30 30) u58 58),Z5986,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2413,Z6984,Z2413,Z2413⟩,Z3866⟩,⟨⟨Z487,(R Z5447 u100 100),Z487,Z487⟩,⟨Z1566,Z6292,Z1566,Z1566⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7167 u108 108),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4468 u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5596 u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6576,Z1823,Z1823⟩,⟨Z3317,(R (R Z7430 u80 80) u108 108),Z3317,Z3317⟩,(R (R Z4813 u12 12) u93 93)⟩,⟨⟨Z1079,Z5754,Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6800,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3649,(R Z7808 u108 108),Z3649,Z3649⟩,(R (R Z5000 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5220 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1161 71),(R (R Z5805 u114 114) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z6874 u108 108),Z2194,Z2194⟩,Z3716⟩,⟨⟨(R u71 Z325 71),(R Z5356 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,Z6052,Z1379,Z1379⟩,⟨(R u57 Z2512 57),Z7047,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4028 u12 12) u114 114)⟩,⟨⟨(R Z593 u80 80),(R (R Z5501 u115 115) u124 124),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6372,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2957 121),Z7265,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨Z907,(R (R Z5645 u115 115) u124 124),Z907,Z907⟩,⟨(R Z1923 u109 109),(R Z6658 u108 108),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3415,Z7515,Z3415,Z3415⟩,(R Z4859 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5258,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,(R (R Z5841 u114 114) u124 124),Z1210,Z1210⟩,⟨Z2243,(R Z6913 u108 108),Z2243,Z2243⟩,Z3780⟩,⟨⟨(R u1 Z398 1),(R Z5402 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z6176 u80 80),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2735,(R Z7073 u80 80),Z2735,Z2735⟩,(R Z4248 u124 124)⟩,⟨⟨Z654,(R (R (R Z5530 u93 93) u100 100) u124 124),Z654,Z654⟩,⟨Z1714,(R Z6434 u108 108),Z1714,Z1714⟩,⟨(R u57 Z3032 57),Z7309,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4735 u12 12)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5685 u100 100) u109 109) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1974,Z6743,Z1974,Z1974⟩,⟨Z3519,Z7652,Z3519,Z3519⟩,(R (R Z4888 u12 12) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5301 u114 114) u124 124),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u57 Z1248 57),Z5956,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6942 u80 80) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3835⟩,⟨⟨Z470,(R (R Z5430 u93 93) u127 127),Z470,Z470⟩,⟨(R u126 Z1539 126),Z6244,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2818 126),Z7122,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4396 u93 93)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6518 u108 108),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u126 Z3209 126),(R Z7358 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4787 u12 12) u100 100)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5724 u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u120 Z2059 120),Z6772,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3585,Z7769,Z3585,Z3585⟩,Z4953⟩⟩,⟨⟨⟨Z286,(R Z5326 u127 127),Z286,Z286⟩,⟨Z1331,Z5996,Z1331,Z1331⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6992,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3882⟩,⟨⟨Z491,Z5457,Z491,Z491⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z6304 u80 80),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7179,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z5606 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z6592,Z1831,Z1831⟩,⟨Z3322,(R Z7446 u80 80),Z3322,Z3322⟩,(R (R Z4826 u12 12) u100 100)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5766 u109 109) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2131 u109 109),Z6818,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3661,(R Z7827 u108 108),Z3661,Z3661⟩,(R Z5020 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5041 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R (R Z5777 u114 114) u124 124),Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),Z6843,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3674⟩,⟨⟨Z292,Z5341,Z292,Z292⟩,⟨Z1340,Z6010,Z1340,Z1340⟩,⟨Z2463,Z7009,Z2463,Z2463⟩,(R Z3984 u12 12)⟩,⟨⟨Z523,(R Z5468 u115 115),Z523,Z523⟩,⟨Z1612,(R Z6328 u80 80),Z1612,Z1612⟩,⟨(R u57 Z2946 57),(R (R Z7198 u80 80) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4554⟩,⟨⟨(R u65 Z856 65),(R Z5615 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),(R Z6614 u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3351,(R Z7463 u80 80),Z3351,Z3351⟩,(R (R Z4837 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5234 u93 93) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),(R (R Z5817 u109 109) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z6887,Z2210,Z2210⟩,Z3730⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5372 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1389,Z6076,Z1389,Z1389⟩,⟨(R u121 Z2551 121),Z7057,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4064⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5511 u93 93),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u1 Z1672 1),(R Z6386 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2963 121),(R Z7287 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4670 u127 127)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5661 u100 100) u124 124),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6688,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3458,(R Z7535 u108 108),Z3458,Z3458⟩,(R (R Z4867 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5272 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1219 84),(R Z5849 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2250,Z6922,Z2250,Z2250⟩,Z3789⟩,⟨⟨(R u65 Z424 65),(R Z5413 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1426,Z6194,Z1426,Z1426⟩,⟨Z2757,(R Z7081 u80 80),Z2757,Z2757⟩,Z4288⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5540 u93 93) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,Z6460,Z1729,Z1729⟩,⟨(R u64 Z3090 64),(R Z7328 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩,(R (R Z4745 u12 12) u114 114)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2012 71),Z6753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3547,Z7697,Z3547,Z3547⟩,(R (R (R Z4897 u12 12) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5308 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u121 Z1277 121),Z5968,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),Z6954,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3854⟩,⟨⟨Z479,Z5436,Z479,Z479⟩,⟨(R u126 Z1546 126),Z6262,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u120 Z2854 120),Z7146,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4432⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R (R Z5583 u93 93) u127 127),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6538,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R Z3237 u61 61),(R Z7379 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩,(R (R Z4798 u12 12) u127 127)⟩,⟨⟨(R Z1070 u93 93),(R Z5737 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2078 u100 100),(R Z6786 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3595,Z7777,Z3595,Z3595⟩,(R Z4975 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5050 u115 115) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1123,(R (R Z5788 u124 124) u127 127),Z1123,Z1123⟩,⟨Z2180,Z6851,Z2180,Z2180⟩,Z3689⟩,⟨⟨Z296,Z5345,Z296,Z296⟩,⟨Z1349,Z6020,Z1349,Z1349⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7018 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,(R Z4000 u12 12)⟩,⟨⟨(R Z541 u79 79),(R (R Z5486 u109 109) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1633,(R Z6348 u80 80),Z1633,Z1633⟩,⟨(R u121 Z2950 121),Z7217,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4584 u124 124)⟩,⟨⟨(R Z885 u20 20),(R Z5624 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6632,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z3357,(R (R Z7475 u80 80) u108 108),Z3357,Z3357⟩,(R (R (R Z4843 u12 12) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5243,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1177,(R (R (R Z5827 u109 109) u114 114) u127 127),Z1177,Z1177⟩,⟨Z2234,Z6893,Z2234,Z2234⟩,Z3739⟩,⟨⟨(R u71 Z366 71),(R Z5380 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z6108,Z1393,Z1393⟩,⟨(R (R Z2585 u54 54) u58 58),Z7061,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u15 Z615 15),(R Z5517 u93 93),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1695 65),Z6410,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3019 57),(R Z7296 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u84 Z997 84),(R (R Z5666 u100 100) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1954,Z6719,Z1954,Z1954⟩,⟨Z3488,(R Z7593 u108 108),Z3488,Z3488⟩,(R (R Z4871 u12 12) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5284 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1225 84),(R (R Z5859 u114 114) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2259,(R Z6928 u108 108),Z2259,Z2259⟩,Z3806⟩,⟨⟨Z440,(R Z5420 u93 93),Z440,Z440⟩,⟨(R u84 Z1434 84),Z6216,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2769,Z7096,Z2769,Z2769⟩,Z4332⟩,⟨⟨(R Z702 u80 80),(R (R Z5550 u93 93) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1760 u100 100),Z6476,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z3198 126),Z7340,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4774 u12 12)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5703 u100 100) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2019 71),Z6759,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3566,Z7741,Z3566,Z3566⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5317,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1302,Z5976,Z1302,Z1302⟩,⟨Z2402,Z6975,Z2402,Z2402⟩,Z3862⟩,⟨⟨Z484,(R Z5441 u124 124),Z484,Z484⟩,⟨Z1557,Z6276,Z1557,Z1557⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7154 u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4462 u124 124)⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5589 u100 100),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1819,(R Z6554 u108 108),Z1819,Z1819⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7413 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R (R Z4807 u12 12) u114 114)⟩,⟨⟨(R Z1075 u93 93),(R (R Z5746 u115 115) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2095 57),Z6794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3642,Z7798,Z3642,Z3642⟩,(R Z4989 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5206 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R Z5796 u114 114),Z1127,Z1127⟩,⟨Z2187,(R Z6859 u108 108),Z2187,Z2187⟩,Z3712⟩,⟨⟨(R u71 Z319 71),(R Z5351 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,(R Z6042 u80 80),Z1372,Z1372⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z7038 u80 80),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,(R (R Z4018 u12 12) u109 109)⟩,⟨⟨Z574,(R (R Z5497 u114 114) u124 124),Z574,Z574⟩,⟨(R Z1654 u128 128),Z6358,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2954 121),(R Z7244 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4614 u124 124)⟩,⟨⟨(R u84 Z901 84),(R Z5637 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1919 u109 109),Z6642,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3375,Z7505,Z3375,Z3375⟩,(R (R Z4853 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5251 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R Z5833 u109 109) u124 124),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R Z2239 u108 108),Z6903,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3775⟩,⟨⟨Z387,(R (R Z5395 u109 109) u124 124),Z387,Z387⟩,⟨Z1401,Z6142,Z1401,Z1401⟩,⟨(R Z2635 u52 52),(R Z7068 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4236 u115 115)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z5524 u93 93) u100 100) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1703 65),Z6420,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3029 57),(R Z7300 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5674 u100 100) u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1965,Z6732,Z1965,Z1965⟩,⟨Z3501,(R Z7639 u108 108),Z3501,Z3501⟩,(R (R (R Z4881 u12 12) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5293 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1235,Z1235⟩,⟨Z2310,(R Z6937 u80 80),Z2310,Z2310⟩,Z3824⟩,⟨⟨(R Z461 u12 12),(R (R Z5426 u93 93) u115 115),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6234 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2807 126),Z7110,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4368 u127 127)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R Z5570 u93 93) u124 124),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6500,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z3206 126),Z7354,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4784 u12 12)⟩,⟨⟨Z1032,(R Z5715 u124 124),Z1032,Z1032⟩,⟨Z2030,Z6768,Z2030,Z2030⟩,⟨Z3572,Z7751,Z3572,Z3572⟩,Z4943⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5322 u115 115),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5988,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2432,Z6985,Z2432,Z2432⟩,Z3868⟩,⟨⟨Z488,(R (R Z5452 u100 100) u124 124),Z488,Z488⟩,⟨Z1584,(R Z6294 u80 80),Z1584,Z1584⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7173 u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5597 u100 100) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z6580,Z1825,Z1825⟩,⟨Z3318,(R Z7437 u80 80),Z3318,Z3318⟩,(R (R Z4816 u12 12) u93 93)⟩,⟨⟨Z1082,(R Z5755 u114 114),Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z6802 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3651,(R Z7812 u108 108),Z3651,Z3651⟩,(R (R Z5001 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5221 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),(R (R Z5806 u114 114) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z6875,Z2196,Z2196⟩,Z3718⟩,⟨⟨(R u71 Z326 71),(R (R Z5361 u100 100) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,Z6056,Z1384,Z1384⟩,⟨(R u57 Z2515 57),Z7052,(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4030 u12 12) u115 115)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5502 u115 115) u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6374,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2959 121),(R Z7268 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4650 u114 114)⟩,⟨⟨(R Z915 u114 114),(R (R Z5646 u115 115) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1924,(R Z6660 u108 108),Z1924,Z1924⟩,⟨Z3451,Z7517,Z3451,Z3451⟩,(R (R Z4860 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5266 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1212 120),(R (R Z5842 u114 114) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2244,Z6918,Z2244,Z2244⟩,Z3782⟩,⟨⟨(R u65 Z415 65),(R (R Z5406 u114 114) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1421,Z6180,Z1421,Z1421⟩,⟨Z2738,(R Z7074 u80 80),Z2738,Z2738⟩,(R Z4252 u127 127)⟩,⟨⟨Z657,(R (R (R Z5531 u93 93) u100 100) u127 127),Z657,Z657⟩,⟨Z1720,(R Z6436 u108 108),Z1720,Z1720⟩,⟨(R u57 Z3033 57),Z7310,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4736 u12 12)⟩,⟨⟨(R u84 Z1007 84),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1975,(R Z6744 u108 108),Z1975,Z1975⟩,⟨Z3531,(R Z7656 u108 108),Z3531,Z3531⟩,(R (R (R Z4892 u12 12) u114 114) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z5302 u114 114) u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1265 121),Z5958,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6949,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3837⟩,⟨⟨Z473,Z5432,Z473,Z473⟩,⟨(R u126 Z1541 126),Z6248,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2825,Z7129,Z2825,Z2825⟩,(R Z4408 u93 93)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5577 u93 93) u115 115),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6522,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7362,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R Z4790 u12 12)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z5730 u109 109) u124 124),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u120 Z2064 120),Z6773,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3589,Z7770,Z3589,Z3589⟩,Z4955⟩⟩,⟨⟨⟨Z287,(R Z5327 u93 93),Z287,Z287⟩,⟨Z1336,Z5998,Z1336,Z1336⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6997 u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3884⟩,⟨⟨Z492,(R Z5459 u115 115),Z492,Z492⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6308 u80 80),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2939 57),Z7181,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5607 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,Z6602,Z1833,Z1833⟩,⟨Z3325,(R (R Z7449 u80 80) u108 108),Z3325,Z3325⟩,(R Z4828 u12 12)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5767 u109 109) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,⟨Z3663,(R Z7843 u108 108),Z3663,Z3663⟩,(R Z5027 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5045 u114 114) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,(R (R Z5778 u114 114) u127 127),Z1110,Z1110⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6844 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3675⟩,⟨⟨Z293,Z5342,Z293,Z293⟩,⟨Z1341,(R Z6014 u108 108),Z1341,Z1341⟩,⟨Z2472,Z7010,Z2472,Z2472⟩,(R Z3988 u12 12)⟩,⟨⟨Z529,(R Z5471 u124 124),Z529,Z529⟩,⟨Z1614,(R Z6332 u80 80),Z1614,Z1614⟩,⟨(R u57 Z2947 57),Z7203,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4562⟩,⟨⟨Z859,(R Z5616 u127 127),Z859,Z859⟩,⟨Z1871,(R Z6616 u108 108),Z1871,Z1871⟩,⟨Z3352,(R (R Z7464 u80 80) u108 108),Z3352,Z3352⟩,(R (R Z4839 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5236,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1172 71),(R (R Z5821 u109 109) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2215,Z6888,Z2215,Z2215⟩,Z3733⟩,⟨⟨(R u71 Z361 71),Z5373,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R Z6086 u108 108),Z1390,Z1390⟩,⟨(R (R Z2556 u114 114) u115 115),Z7058,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,(R Z4068 u93 93)⟩,⟨⟨Z599,(R Z5514 u93 93),Z599,Z599⟩,⟨(R u65 Z1689 65),Z6390,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2964 121),(R Z7293 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4672 u127 127)⟩,⟨⟨(R u84 Z945 84),(R (R Z5662 u100 100) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6690 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3469,(R Z7548 u108 108),Z3469,Z3469⟩,(R (R Z4868 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5275 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5852 u124 124) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2253,Z6923,Z2253,Z2253⟩,Z3801⟩,⟨⟨(R u65 Z428 65),(R Z5414 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1428 84),Z6200,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2761,Z7085,Z2761,Z2761⟩,(R Z4308 u124 124)⟩,⟨⟨(R Z699 u80 80),(R (R Z5541 u93 93) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1743,Z6464,Z1743,Z1743⟩,⟨(R (R Z3095 u52 52) u58 58),Z7334,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,(R (R Z4749 u12 12) u124 124)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2013 71),Z6754,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3550,(R Z7701 u108 108),Z3550,Z3550⟩,(R (R Z4899 u12 12) u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5309 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1282 u93 93),(R Z5970 u80 80),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2393 126),(R Z6955 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3858⟩,⟨⟨Z480,(R Z5437 u114 114),Z480,Z480⟩,⟨(R Z1547 u93 93),Z6264,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u120 Z2855 120),(R Z7148 u108 108),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4440 u109 109)⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6542,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7392 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R (R Z4799 u12 12) u93 93)⟩,⟨⟨Z1072,(R (R Z5741 u114 114) u124 124),Z1072,Z1072⟩,⟨Z2083,(R Z6788 u80 80),Z2083,Z2083⟩,⟨Z3596,(R Z7778 u108 108),Z3596,Z3596⟩,(R (R Z4977 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5052 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R (R Z5790 u109 109) u114 114),Z1124,Z1124⟩,⟨(R Z2183 u108 108),(R Z6852 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3707⟩,⟨⟨Z297,(R Z5346 u114 114),Z297,Z297⟩,⟨Z1358,Z6026,Z1358,Z1358⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z7024,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,(R (R Z4002 u12 12) u100 100)⟩,⟨⟨Z543,(R (R Z5487 u109 109) u127 127),Z543,Z543⟩,⟨Z1634,Z6350,Z1634,Z1634⟩,⟨(R u121 Z2951 121),(R Z7223 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4586 u127 127)⟩,⟨⟨(R Z887 u20 20),(R (R Z5630 u109 109) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6634,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z3359,(R (R Z7479 u80 80) u108 108),Z3359,Z3359⟩,(R (R (R Z4847 u12 12) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5245 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R (R Z5828 u109 109) u115 115),Z1182,Z1182⟩,⟨(R Z2236 u108 108),Z6894,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3741⟩,⟨⟨(R u71 Z367 71),(R Z5381 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1394,Z6114,Z1394,Z1394⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7062,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4096⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5519 u93 93) u124 124),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u65 Z1698 65),Z6412,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3020 57),(R Z7297 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4716 u124 124)⟩,⟨⟨(R u84 Z998 84),(R (R Z5670 u100 100) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨Z3491,(R Z7601 u108 108),Z3491,Z3491⟩,(R (R Z4874 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5287 u109 109) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2264 u12 12),(R Z6932 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3818⟩,⟨⟨Z450,(R Z5421 u93 93),Z450,Z450⟩,⟨(R u84 Z1437 84),(R Z6218 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2770,Z7099,Z2770,Z2770⟩,(R Z4340 u109 109)⟩,⟨⟨Z703,(R (R Z5557 u93 93) u124 124),Z703,Z703⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6480 u108 108),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z3199 126),Z7346,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4775 u12 12)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5704 u100 100) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2021 71),(R Z6760 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3568,(R Z7744 u108 108),Z3568,Z3568⟩,(R Z4932 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5318,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5978,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2404,Z6976,Z2404,Z2404⟩,Z3863⟩,⟨⟨Z485,(R Z5442 u127 127),Z485,Z485⟩,⟨Z1560,(R Z6280 u108 108),Z1560,Z1560⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7155,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4464 u124 124)⟩,⟨⟨Z811,(R Z5591 u100 100),Z811,Z811⟩,⟨Z1820,Z6566,Z1820,Z1820⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7416 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R Z4811 u12 12) u124 124)⟩,⟨⟨Z1076,(R Z5748 u124 124),Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z6795,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3644,(R Z7799 u108 108),Z3644,Z3644⟩,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5207 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R Z5800 u124 124),Z1128,Z1128⟩,⟨(R Z2188 u108 108),Z6864,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3713⟩,⟨⟨(R u71 Z321 71),(R Z5353 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,(R Z6044 u80 80),Z1373,Z1373⟩,⟨Z2507,Z7040,Z2507,Z2507⟩,(R (R Z4020 u12 12) u109 109)⟩,⟨⟨Z575,(R (R Z5498 u114 114) u127 127),Z575,Z575⟩,⟨(R (R Z1655 u80 80) u128 128),Z6362,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2955 121),(R Z7253 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4616 u124 124)⟩,⟨⟨(R u84 Z902 84),(R (R Z5641 u114 114) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1921 u109 109),Z6644,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z3378,Z7507,Z3378,Z3378⟩,(R (R Z4857 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5256 u100 100) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R Z5834 u109 109) u127 127),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R Z2240 u108 108),Z6905,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3776⟩,⟨⟨(R u1 Z389 1),(R (R Z5396 u109 109) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1407,(R Z6154 u108 108),Z1407,Z1407⟩,⟨(R Z2637 u52 52),(R Z7070 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4238⟩,⟨⟨Z652,(R (R (R Z5527 u93 93) u100 100) u115 115),Z652,Z652⟩,⟨(R u65 Z1704 65),Z6428,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3030 57),(R (R Z7303 u80 80) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5678 u100 100) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1966,Z6740,Z1966,Z1966⟩,⟨Z3505,Z7643,Z3505,Z3505⟩,(R (R (R Z4882 u12 12) u109 109) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5296 u124 124),Z141,Z141⟩,⟨(R u57 Z1239 57),(R (R Z5871 u124 124) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6938 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3830⟩,⟨⟨(R Z462 u12 12),(R Z5427 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6236 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7112,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4370 u93 93)⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z5571 u93 93) u127 127),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1765,Z6502,Z1765,Z1765⟩,⟨(R u126 Z3207 126),Z7355,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4785 u12 12) u93 93)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5716 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2041,Z6769,Z2041,Z2041⟩,⟨Z3575,(R Z7759 u108 108),Z3575,Z3575⟩,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5323,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1320,Z5990,Z1320,Z1320⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6988 u108 108),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3875⟩,⟨⟨Z489,(R (R Z5453 u100 100) u127 127),Z489,Z489⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z6296 u80 80),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u120 Z2920 120),Z7177,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u65 Z843 65),Z5598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z6584,Z1827,Z1827⟩,⟨Z3319,(R (R Z7440 u80 80) u108 108),Z3319,Z3319⟩,(R (R (R Z4824 u12 12) u93 93) u124 124)⟩,⟨⟨Z1088,(R Z5759 u124 124),Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6805,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3656,(R Z7823 u108 108),Z3656,Z3656⟩,(R Z5006 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5230 u93 93) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),(R (R Z5809 u115 115) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,Z3722⟩,⟨⟨(R u71 Z328 71),(R (R Z5362 u100 100) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1385,Z6062,Z1385,Z1385⟩,⟨(R u57 Z2516 57),Z7054,(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R (R Z4042 u12 12) u124 124)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5504 u124 124),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1659,Z6376,Z1659,Z1659⟩,⟨(R u121 Z2960 121),Z7273,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4654 u115 115)⟩,⟨⟨Z917,(R Z5648 u124 124),Z917,Z917⟩,⟨Z1928,Z6664,Z1928,Z1928⟩,⟨Z3454,(R Z7518 u108 108),Z3454,Z3454⟩,(R Z4861 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5267 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1213 84),(R (R Z5845 u115 115) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2245,Z6919,Z2245,Z2245⟩,Z3783⟩,⟨⟨(R u65 Z418 65),(R (R Z5407 u114 114) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1422 84),Z6184,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7075 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4256⟩,⟨⟨Z663,(R Z5532 u93 93),Z663,Z663⟩,⟨Z1723,Z6440,Z1723,Z1723⟩,⟨(R u121 Z3060 121),Z7313,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4737 u12 12) u93 93)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5687 u100 100) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1976,Z6748,Z1976,Z1976⟩,⟨Z3534,Z7659,Z3534,Z3534⟩,(R (R (R Z4893 u12 12) u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z5303 u115 115),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u121 Z1270 121),Z5960,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2386 126),Z6951,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3839⟩,⟨⟨Z476,Z5433,Z476,Z476⟩,⟨(R u126 Z1542 126),Z6252,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2836,(R Z7133 u108 108),Z2836,Z2836⟩,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R (R Z1790 u3 3) u39 39),Z6524,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u64 Z3219 64),Z7364,(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R Z4791 u12 12) u109 109)⟩,⟨⟨Z1053,(R Z5732 u114 114),Z1053,Z1053⟩,⟨(R u120 Z2070 120),(R Z6775 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3591,Z7771,Z3591,Z3591⟩,(R Z4964 u124 124)⟩⟩,⟨⟨⟨Z288,(R (R Z5338 u93 93) u124 124),Z288,Z288⟩,⟨Z1337,Z6000,Z1337,Z1337⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6998,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,(R Z3974 u12 12)⟩,⟨⟨Z493,(R Z5462 u124 124),Z493,Z493⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z6316 u80 80),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2940 57),(R Z7184 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4512 u100 100) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5608,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z6606,Z1836,Z1836⟩,⟨Z3326,(R Z7453 u80 80),Z3326,Z3326⟩,(R Z4829 u12 12)⟩,⟨⟨Z1103,(R Z5768 u114 114),Z1103,Z1103⟩,⟨Z2138,Z6833,Z2138,Z2138⟩,Z3668,(R Z5028 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5046 u114 114) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1114,(R (R Z5781 u115 115) u124 124),Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z6848,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3677⟩,⟨⟨Z294,Z5343,Z294,Z294⟩,⟨Z1346,(R Z6016 u108 108),Z1346,Z1346⟩,⟨(R u64 Z2474 64),Z7013,(R u64 Z2474 64),(R u64 Z2474 64)⟩,(R Z3992 u12 12)⟩,⟨⟨Z535,(R Z5472 u127 127),Z535,Z535⟩,⟨Z1623,(R (R Z6334 u80 80) u108 108),Z1623,Z1623⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7204,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4564⟩,⟨⟨Z864,(R Z5619 u114 114),Z864,Z864⟩,⟨Z1879,Z6618,Z1879,Z1879⟩,⟨Z3353,(R Z7469 u80 80),Z3353,Z3353⟩,(R (R Z4840 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5237,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1174 71),(R (R Z5822 u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2228,Z6889,Z2228,Z2228⟩,Z3737⟩,⟨⟨(R u71 Z363 71),Z5375,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,Z6090,Z1391,Z1391⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7059,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4072⟩,⟨⟨(R u15 Z603 15),(R (R Z5515 u93 93) u114 114),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u65 Z1692 65),Z6398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7294 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u84 Z948 84),(R Z5663 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1951,Z6714,Z1951,Z1951⟩,⟨Z3470,(R Z7557 u108 108),Z3470,Z3470⟩,(R Z4869 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5276 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1223 120),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2254,Z6924,Z2254,Z2254⟩,Z3803⟩,⟨⟨(R u65 Z430 65),(R (R Z5417 u124 124) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1431 84),Z6202,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2766,Z7089,Z2766,Z2766⟩,(R Z4316 u93 93)⟩,⟨⟨(R Z700 u80 80),(R (R Z5545 u93 93) u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1756,Z6468,Z1756,Z1756⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7336,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4750 u12 12) u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2016 71),Z6756,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3563,Z7733,Z3563,Z3563⟩,(R (R Z4900 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5312 u124 124) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1288,(R Z5972 u80 80),Z1288,Z1288⟩,⟨(R u126 Z2394 126),Z6956,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3859⟩,⟨⟨Z481,(R Z5438 u115 115),Z481,Z481⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,⟨(R (R Z2877 u115 115) u127 127),Z7151,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4444⟩,⟨⟨(R u15 Z762 15),(R Z5587 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6548,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7404 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4800 u12 12)⟩,⟨⟨(R Z1073 u93 93),(R (R Z5742 u114 114) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2086 57),(R (R Z6789 u80 80) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3613,(R Z7787 u108 108),Z3613,Z3613⟩,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5053 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z5794 u109 109) u124 124),Z1125,Z1125⟩,⟨(R Z2185 u108 108),Z6856,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3708⟩,⟨⟨Z298,(R Z5347 u115 115),Z298,Z298⟩,⟨Z1364,Z6038,Z1364,Z1364⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7031 u108 108),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,(R Z4010 u12 12)⟩,⟨⟨(R Z544 u79 79),(R Z5492 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1637,Z6352,Z1637,Z1637⟩,⟨(R u121 Z2952 121),Z7227,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4588 u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R Z5631 u109 109) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1903,Z6636,Z1903,Z1903⟩,⟨Z3372,(R (R Z7483 u80 80) u108 108),Z3372,Z3372⟩,(R (R (R Z4848 u12 12) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5246 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z5830 u109 109) u115 115) u124 124),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2237 u108 108),(R Z6897 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3756⟩,⟨⟨(R u71 Z370 71),(R Z5388 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1395,Z6130,Z1395,Z1395⟩,⟨Z2632,(R Z7064 u108 108),Z2632,Z2632⟩,(R Z4116 u124 124)⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z5520 u93 93) u127 127),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1700 65),Z6416,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3021 57),(R Z7298 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4718 u127 127)⟩,⟨⟨(R u84 Z999 84),(R (R Z5671 u100 100) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1961,Z6728,Z1961,Z1961⟩,⟨Z3498,Z7633,Z3498,Z3498⟩,(R (R Z4875 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5290 u109 109) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5864 u115 115) u124 124),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2265 u12 12),(R Z6934 u80 80),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3821⟩,⟨⟨Z459,(R Z5424 u93 93),Z459,Z459⟩,⟨(R Z1443 u124 124),Z6224,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7101,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4344⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5564 u93 93) u109 109) u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6484,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z3204 126),(R Z7349 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4782 u12 12) u124 124)⟩,⟨⟨Z1023,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6765,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3569,Z7749,Z3569,Z3569⟩,(R Z4935 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5319 u109 109),Z247,Z247⟩,⟨(R (R Z1311 u30 30) u58 58),Z5984,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2407,(R Z6978 u108 108),Z2407,Z2407⟩,Z3864⟩,⟨⟨Z486,(R Z5444 u100 100),Z486,Z486⟩,⟨(R u15 Z1565 15),Z6284,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u120 Z2914 120),(R Z7163 u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4466 u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5592 u100 100) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z6570,Z1822,Z1822⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7419 u80 80) u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R (R Z4812 u12 12) u127 127)⟩,⟨⟨Z1077,(R (R Z5752 u124 124) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2112 121),Z6799,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3645,Z7800,Z3645,Z3645⟩,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5218,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1158 71),(R Z5801 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R Z6865 u108 108),Z2189,Z2189⟩,Z3715⟩,⟨⟨(R u71 Z322 71),(R Z5354 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,Z6048,Z1375,Z1375⟩,⟨(R u57 Z2509 57),Z7041,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4022 u12 12)⟩,⟨⟨Z580,(R Z5499 u115 115),Z580,Z580⟩,⟨(R (R Z1656 u80 80) u128 128),Z6370,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2956 121),(R Z7261 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨(R u84 Z904 84),(R (R Z5642 u114 114) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1922 u109 109),Z6656,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3413,(R Z7508 u108 108),Z3413,Z3413⟩,(R (R Z4858 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5257 u100 100) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1209 84),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2241,Z6906,Z2241,Z2241⟩,Z3778⟩,⟨⟨(R u1 Z392 1),(R Z5401 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1419 u12 12) u20 20),Z6172,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2719,(R Z7071 u80 80),Z2719,Z2719⟩,Z4240⟩,⟨⟨Z653,(R (R Z5528 u93 93) u100 100),Z653,Z653⟩,⟨Z1712,Z6432,Z1712,Z1712⟩,⟨(R u57 Z3031 57),Z7308,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4734 u12 12)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5679 u100 100) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1971,Z6741,Z1971,Z1971⟩,⟨Z3517,(R Z7648 u108 108),Z3517,Z3517⟩,(R (R Z4887 u12 12) u124 124)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z5297 u127 127),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u57 Z1242 57),Z5954,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6939 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3833⟩,⟨⟨Z469,(R (R Z5429 u93 93) u124 124),Z469,Z469⟩,⟨(R (R Z1472 u30 30) u61 61),Z6240,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7120,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4372 u93 93)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1773,Z6516,Z1773,Z1773⟩,⟨(R u126 Z3208 126),Z7356,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4786 u12 12)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5723 u124 124),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6770,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3583,(R Z7763 u108 108),Z3583,Z3583⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5325 u124 124),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1322,Z5992,Z1322,Z1322⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6989,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3881⟩,⟨⟨Z490,Z5454,Z490,Z490⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6300 u80 80),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7178,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5602 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R Z6586 u108 108),Z1829,Z1829⟩,⟨Z3320,(R Z7444 u80 80),Z3320,Z3320⟩,(R (R (R Z4825 u12 12) u93 93) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5760 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6807,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3658,Z7824,Z3658,Z3658⟩,(R Z5019 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5231 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),(R (R Z5810 u115 115) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2206,Z6885,Z2206,Z2206⟩,Z3727⟩,⟨⟨(R u71 Z329 71),Z5363,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1386,Z6068,Z1386,Z1386⟩,⟨(R u57 Z2518 57),Z7055,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4044 u12 12) u124 124)⟩,⟨⟨(R Z596 u108 108),(R Z5505 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1663 1),Z6380,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2961 121),(R Z7274 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4666 u124 124)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5649 u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1931,Z6672,Z1931,Z1931⟩,⟨Z3455,Z7522,Z3455,Z3455⟩,(R (R Z4862 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5270,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5846 u115 115) u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2247,Z6920,Z2247,Z2247⟩,Z3784⟩,⟨⟨(R u65 Z421 65),(R (R Z5410 u115 115) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1423,Z6188,Z1423,Z1423⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7076 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4264⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5537 u93 93) u115 115),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1724,Z6454,Z1724,Z1724⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z7316 u108 108),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,(R Z4738 u12 12)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5691 u100 100) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2007 71),(R Z6749 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3545,Z7661,Z3545,Z3545⟩,(R (R Z4894 u12 12) u115 115)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5305 u115 115) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u121 Z1271 121),Z5962,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2388 126),Z6952,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3840⟩,⟨⟨Z477,Z5434,Z477,Z477⟩,⟨(R u126 Z1544 126),Z6256,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z7137,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R (R (R Z5580 u93 93) u115 115) u127 127),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6534,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u64 Z3220 64),(R Z7366 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R (R Z4793 u12 12) u114 114)⟩,⟨⟨Z1056,(R Z5733 u115 115),Z1056,Z1056⟩,⟨(R u120 Z2072 120),(R Z6783 u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3593,(R Z7772 u108 108),Z3593,Z3593⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5339 u93 93) u127 127),Z290,Z290⟩,⟨Z1338,Z6002,Z1338,Z1338⟩,⟨Z2454,Z7001,Z2454,Z2454⟩,(R Z3976 u12 12)⟩,⟨⟨(R u15 Z512 15),(R Z5463 u127 127),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1606,(R Z6318 u80 80),Z1606,Z1606⟩,⟨(R u57 Z2941 57),(R Z7193 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4548 u124 124)⟩,⟨⟨(R u65 Z853 65),Z5610,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u52 52),Z6608,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z3328,(R (R Z7457 u80 80) u108 108),Z3328,Z3328⟩,(R (R Z4832 u12 12) u114 114)⟩,⟨⟨Z1105,(R Z5772 u124 124),Z1105,Z1105⟩,⟨Z2151,Z6840,Z2151,Z2151⟩,Z3670,(R (R Z5034 u109 109) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24092 ok24092)
